import AsyncBO.GP.Model
import AsyncBO.GP.Causal
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Topology.Instances.Matrix

/-!
# The law of adaptively observed data (rung 5b, part 1)

The prior is represented as `f x ω = F x (ξ ω)` with `F` jointly measurable and `ξ` a random
element independent of the noise (`IsRepr`).  For a *causal* design map `D` (location `i` is a
function of the observations at earlier indices) the observations `Y` of the adaptive design
solve `Y = ε + F(D Y)`, i.e. `Y = T_ξ ε` for the causal shear `T`, and therefore

  `𝔼 Φ(ξ, Y) = 𝔼 ∫ Φ(ξ, y) · ∏ᵢ φ_η(yᵢ − F(D(y)ᵢ, ξ)) dy`      (`lintegral_comp_obs`).

For a *fixed* design `a` and a *fixed* observation vector `y`, the weighted residual integral
factorises (`lintegral_resid_mul_lik`):

  `∫ Ψ(F(t, ξ) − μ_a(y)(t)) · L_a(ξ, y) dP = (∫ Ψ d𝒩(0, σ²_a(t))) · ∫ L_a(ξ, y) dP`

for *every* `y` (not just almost every `y`): both sides are continuous in `y` and agree a.e. by
the independence of the residual and the observations.  This pointwise identity is what makes
conditioning on adaptively chosen, continuum-valued designs possible.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

noncomputable section

namespace GP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {X : Type} [MeasurableSpace X] {Γ : Type*} [MeasurableSpace Γ]

/-! ### Measurable representation of the prior -/

/-- The process `f` is represented as `f x ω = F x (ξ ω)` for a random element `ξ` and a jointly
measurable `F`. -/
structure IsRepr (f : X → Ω → ℝ) (ξ : Ω → Γ) (F : X → Γ → ℝ) : Prop where
  meas_ξ : Measurable ξ
  meas_F : Measurable fun p : X × Γ => F p.1 p.2
  eq : ∀ x ω, f x ω = F x (ξ ω)

namespace IsRepr

variable {f : X → Ω → ℝ} {ξ : Ω → Γ} {F : X → Γ → ℝ}

theorem measurable_F_left (hr : IsRepr f ξ F) (x : X) : Measurable (F x) :=
  Measurable.of_uncurry_left (f := F) hr.meas_F

theorem measurable_F_right (hr : IsRepr f ξ F) (γ : Γ) : Measurable fun x => F x γ :=
  Measurable.of_uncurry_right (f := F) hr.meas_F

theorem eval_eq (hr : IsRepr f ξ F) (x : X) : f x = fun ω => F x (ξ ω) :=
  funext fun ω => hr.eq x ω

theorem measurable_eval (hr : IsRepr f ξ F) (x : X) : Measurable (f x) := by
  rw [hr.eval_eq]
  exact (hr.measurable_F_left x).comp hr.meas_ξ

theorem measurable_comp (hr : IsRepr f ξ F) {g : Ω → X} (hg : Measurable g) :
    Measurable fun ω => f (g ω) ω := by
  have : (fun ω => f (g ω) ω) = fun ω => F (g ω) (ξ ω) := funext fun ω => hr.eq _ ω
  rw [this]
  exact hr.meas_F.comp (hg.prodMk hr.meas_ξ)

theorem path_eq (hr : IsRepr f ξ F) : path f = (fun γ x => F x γ) ∘ ξ :=
  funext fun ω => funext fun x => hr.eq x ω

theorem indepFun_path (hr : IsRepr f ξ F) {ι : Type} {ε : ι → Ω → ℝ}
    (hind : IndepFun ξ (obsVec ε) P) : IndepFun (path f) (obsVec ε) P := by
  rw [hr.path_eq]
  exact hind.comp (measurable_pi_iff.2 fun x => hr.measurable_F_left x) measurable_id

end IsRepr

/-! ### The likelihood of the observations -/

section Lik

variable {ι : Type} [Fintype ι]

/-- The noise variance `η²` as a nonnegative real. -/
abbrev noiseVar (η : ℝ) : ℝ≥0 := (η ^ 2).toNNReal

theorem noiseVar_ne_zero {η : ℝ} (hη : 0 < η) : noiseVar η ≠ 0 :=
  (Real.toNNReal_pos.2 (pow_pos hη 2)).ne'

/-- The likelihood `∏ᵢ φ_η(yᵢ − F(D(y)ᵢ, γ))` of the observations `y` for the design map `D`
and the sample path `γ`. -/
def lik (F : X → Γ → ℝ) (η : ℝ) (D : (ι → ℝ) → ι → X) (γ : Γ) (yv : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, gaussianPDFReal 0 (noiseVar η) (yv i - F (D yv i) γ))

/-- Measurability of the likelihood composed with measurable maps.  (Stated in composed form:
unifying `lik` against a `Function.comp` is very slow for the elaborator.) -/
theorem measurable_lik_comp {α : Type*} [MeasurableSpace α] {F : X → Γ → ℝ}
    (hF : Measurable fun p : X × Γ => F p.1 p.2) {D : (ι → ℝ) → ι → X} (hD : Measurable D)
    (η : ℝ) {g : α → Γ} {h : α → ι → ℝ} (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => lik F η D (g x) (h x) := by
  refine Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ => ?_)
  exact (measurable_gaussianPDFReal 0 _).comp (((measurable_pi_apply i).comp hh).sub
    (hF.comp (((measurable_pi_apply i).comp (hD.comp hh)).prodMk hg)))

theorem measurable_lik {F : X → Γ → ℝ} (hF : Measurable fun p : X × Γ => F p.1 p.2)
    {D : (ι → ℝ) → ι → X} (hD : Measurable D) (η : ℝ) :
    Measurable fun p : Γ × (ι → ℝ) => lik F η D p.1 p.2 :=
  measurable_lik_comp hF hD η measurable_fst measurable_snd

omit [MeasurableSpace X] [MeasurableSpace Γ] in
theorem lik_eq_prod (F : X → Γ → ℝ) (η : ℝ) (D : (ι → ℝ) → ι → X) (γ : Γ) (yv : ι → ℝ) :
    lik F η D γ yv = ∏ i, gaussianPDF 0 (noiseVar η) (yv i - F (D yv i) γ) := by
  rw [lik, ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
  rfl

theorem gaussianPDFReal_le_inv_sqrt (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (√(2 * Real.pi * v))⁻¹ := by
  unfold gaussianPDFReal
  refine mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_le_one_iff.2 ?_)
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

theorem continuous_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) : Continuous (gaussianPDFReal μ v) := by
  unfold gaussianPDFReal
  fun_prop

/-- The law of the white-noise vector is Lebesgue measure with the product Gaussian density. -/
theorem IsWhiteNoise.map_obsVec [DecidableEq ι] {ε : ι → Ω → ℝ} {η : ℝ}
    (hε : IsWhiteNoise ε η P) (hη : 0 < η) :
    P.map (obsVec ε) =
      (volume : Measure (ι → ℝ)).withDensity fun e => ∏ i, gaussianPDF 0 (noiseVar η) (e i) := by
  have hP : IsProbabilityMeasure P := hε.hasGaussianLaw.isProbabilityMeasure
  rw [← pi_gaussianReal_eq_withDensity (noiseVar_ne_zero hη)]
  have hii : iIndepFun ε P :=
    hε.hasGaussianLaw.iIndepFun_of_covariance_eq_zero fun i j hij => by
      rw [hε.cov]
      simp [hij]
  have h := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hε.meas i).aemeasurable).1 hii
  rw [show obsVec ε = fun ω i => ε i ω from rfl, h]
  congr 1
  funext i
  rw [(hε.hasGaussianLaw_eval i).map_eq_gaussianReal, hε.mean,
    ← covariance_self (hε.meas i).aemeasurable, hε.cov]
  simp [noiseVar]

end Lik

/-! ### The law of adaptively observed data -/

section ObsLaw

variable {ι : Type} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {ε : ι → Ω → ℝ} {η : ℝ}
  {ξ : Ω → Γ} {F : X → Γ → ℝ}

/-- **Law of the observations of a causal design.**  If `Y = ε + F(D Y, ξ)` with `D` causal, then
`𝔼 Φ(ξ, Y) = 𝔼 ∫ Φ(ξ, y) · lik(ξ, y) dy`. -/
theorem lintegral_comp_obs (hξ : Measurable ξ) (hF : Measurable fun p : X × Γ => F p.1 p.2)
    (hε : IsWhiteNoise ε η P) (hη : 0 < η) (hind : IndepFun ξ (obsVec ε) P)
    {D : (ι → ℝ) → ι → X} (hDc : IsCausal D) (hDm : Measurable D)
    {Y : Ω → ι → ℝ} (hY : ∀ ω, obsVec ε ω + (fun i => F (D (Y ω) i) (ξ ω)) = Y ω)
    {Φ : Γ × (ι → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (ξ ω, Y ω) ∂P = ∫⁻ ω, (∫⁻ yv, Φ (ξ ω, yv) * lik F η D (ξ ω) yv) ∂P := by
  have hP : IsProbabilityMeasure P := hε.hasGaussianLaw.isProbabilityMeasure
  have hc : ∀ γ : Γ, IsCausal fun yv : ι → ℝ => fun i => F (D yv i) γ := fun γ i yv yv' h => by
    change F (D yv i) γ = F (D yv' i) γ
    rw [hDc i yv yv' h]
  have hcm : ∀ γ : Γ, Measurable fun yv : ι → ℝ => fun i => F (D yv i) γ := fun γ =>
    measurable_pi_iff.2 fun i =>
      (Measurable.of_uncurry_right (f := F) hF).comp ((measurable_pi_apply i).comp hDm)
  have hYT : ∀ ω, Y ω = shearEquiv _ (hc (ξ ω)) (hcm (ξ ω)) (obsVec ε ω) := fun ω =>
    eq_shearEquiv (hc _) (hcm _) (hY ω)
  have hTm : Measurable fun p : Γ × (ι → ℝ) => shearEquiv _ (hc p.1) (hcm p.1) p.2 := by
    simp only [shearEquiv_apply]
    refine measurable_causalFix
      (u := fun p : Γ × (ι → ℝ) => fun z : ι → ℝ => p.2 + fun i => F (D z i) p.1) ?_ 0
    refine (measurable_snd.comp measurable_fst).add (measurable_pi_iff.2 fun i => ?_)
    exact hF.comp (((measurable_pi_apply i).comp (hDm.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_fst))
  have hεm : Measurable (obsVec ε) := measurable_pi_iff.2 hε.meas
  have hΦT : Measurable fun p : Γ × (ι → ℝ) => Φ (p.1, shearEquiv _ (hc p.1) (hcm p.1) p.2) :=
    hΦ.comp (measurable_fst.prodMk hTm)
  calc ∫⁻ ω, Φ (ξ ω, Y ω) ∂P
      = ∫⁻ ω, (fun p : Γ × (ι → ℝ) => Φ (p.1, shearEquiv _ (hc p.1) (hcm p.1) p.2))
          (ξ ω, obsVec ε ω) ∂P := by
        congr 1
        funext ω
        change Φ (ξ ω, Y ω) = Φ (ξ ω, shearEquiv _ (hc (ξ ω)) (hcm (ξ ω)) (obsVec ε ω))
        rw [hYT ω]
    _ = ∫⁻ ω, ∫⁻ e, Φ (ξ ω, shearEquiv _ (hc (ξ ω)) (hcm (ξ ω)) e) ∂(P.map (obsVec ε)) ∂P :=
        lintegral_comp_indepFun hξ hεm hind hΦT
    _ = ∫⁻ ω, (∫⁻ yv, Φ (ξ ω, yv) * lik F η D (ξ ω) yv) ∂P := by
        congr 1
        funext ω
        have hg : Measurable fun e : ι → ℝ => Φ (ξ ω, shearEquiv _ (hc (ξ ω)) (hcm (ξ ω)) e) :=
          hΦT.comp measurable_prodMk_left
        have hdens : Measurable fun e : ι → ℝ => ∏ i, gaussianPDF 0 (noiseVar η) (e i) :=
          Finset.measurable_prod _ fun i _ =>
            (measurable_gaussianPDF 0 _).comp (measurable_pi_apply i)
        rw [hε.map_obsVec hη, lintegral_withDensity_eq_lintegral_mul _ hdens hg]
        have hG : Measurable fun yv : ι → ℝ => Φ (ξ ω, yv) * lik F η D (ξ ω) yv :=
          (hΦ.comp measurable_prodMk_left).mul
            (measurable_lik_comp hF hDm η measurable_const measurable_id)
        refine Eq.trans ?_ (lintegral_shearEquiv (hc (ξ ω)) (hcm (ξ ω)) hG)
        congr 1
        funext e
        simp only [Pi.mul_apply]
        rw [lik_eq_prod, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have h := congrFun (shearEquiv_sub (hc (ξ ω)) (hcm (ξ ω)) e) i
        simp only [Pi.sub_apply] at h
        rw [h]

end ObsLaw

/-! ### Continuity in the observation vector -/

section Continuity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : X → X → ℝ} {η : ℝ} {ξ : Ω → Γ}
  {F : X → Γ → ℝ}

omit [MeasurableSpace X] in
theorem continuous_postMean (k : X → X → ℝ) (a : ι → X) (η : ℝ) (t : X) :
    Continuous fun yv : ι → ℝ => postMean k a η yv t := by
  change Continuous fun yv : ι → ℝ => crossVec k a t ⬝ᵥ (gram k a η)⁻¹ *ᵥ yv
  exact Continuous.dotProduct continuous_const (continuous_const.matrix_mulVec continuous_id)

/-- The weighted residual integral is continuous in the observation vector `y`
(dominated convergence). -/
theorem continuous_lintegral_resid_lik [IsFiniteMeasure P] (hξ : Measurable ξ)
    (hF : Measurable fun p : X × Γ => F p.1 p.2) (a : ι → X) (t : X)
    (hint : Integrable (fun ω => F t (ξ ω)) P) {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨ0 : ∀ r, 0 ≤ Ψ r) {C : ℝ} (hΨC : ∀ r, Ψ r ≤ C * (1 + |r|)) :
    Continuous fun yv : ι → ℝ => ∫⁻ ω, ENNReal.ofReal (Ψ (F t (ξ ω) - postMean k a η yv t) *
      ∏ i, gaussianPDFReal 0 (noiseVar η) (yv i - F (a i) (ξ ω))) ∂P := by
  have hC : 0 ≤ C := by
    have := (hΨ0 0).trans (hΨC 0)
    simpa using this
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∏ _i : ι, (√(2 * Real.pi * (noiseVar η : ℝ)))⁻¹ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hprod_le : ∀ z : ι → ℝ, ∏ i, gaussianPDFReal 0 (noiseVar η) (z i) ≤ K := fun z =>
    hK ▸ Finset.prod_le_prod₀ (fun i _ => gaussianPDFReal_nonneg _ _ _)
      fun i _ => gaussianPDFReal_le_inv_sqrt _ _ _
  have hℓ := continuous_postMean k a η t
  have hFξ : Measurable fun ω => F t (ξ ω) := (Measurable.of_uncurry_left (f := F) hF).comp hξ
  have hFa : ∀ i, Measurable fun ω => F (a i) (ξ ω) := fun i =>
    (Measurable.of_uncurry_left (f := F) hF).comp hξ
  have hreal : ∀ ω, Continuous fun yv : ι → ℝ => Ψ (F t (ξ ω) - postMean k a η yv t) *
      ∏ i, gaussianPDFReal 0 (noiseVar η) (yv i - F (a i) (ξ ω)) := fun ω =>
    (hΨc.comp (continuous_const.sub hℓ)).mul (continuous_finsetProd _ fun i _ =>
      (continuous_gaussianPDFReal _ _).comp ((continuous_apply i).sub continuous_const))
  have hmeas : ∀ yv : ι → ℝ, Measurable fun ω => ENNReal.ofReal
      (Ψ (F t (ξ ω) - postMean k a η yv t) *
        ∏ i, gaussianPDFReal 0 (noiseVar η) (yv i - F (a i) (ξ ω))) := fun yv =>
    Measurable.ennreal_ofReal ((hΨc.measurable.comp (hFξ.sub measurable_const)).mul
      (Finset.measurable_prod _ fun i _ =>
        (measurable_gaussianPDFReal _ _).comp (measurable_const.sub (hFa i))))
  refine continuous_iff_continuousAt.2 fun yv₀ => ?_
  -- a bound on the posterior mean near `yv₀`
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, w = crossVec k a t ᵥ* (gram k a η)⁻¹ := ⟨_, rfl⟩
  have hℓeq : ∀ yv, postMean k a η yv t = w ⬝ᵥ yv := fun yv => by
    rw [hw, postMean, Matrix.dotProduct_mulVec]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |postMean k a η yv₀ t| + ∑ i, |w i| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hℓbound : ∀ yv ∈ Metric.ball yv₀ 1, |postMean k a η yv t| ≤ M := by
    intro yv hyv
    have h1 : postMean k a η yv t = postMean k a η yv₀ t + w ⬝ᵥ (yv - yv₀) := by
      rw [hℓeq, hℓeq, dotProduct_sub]
      ring
    rw [h1, hM]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have h2 := dist_le_pi_dist yv yv₀ i
    rw [Metric.mem_ball] at hyv
    rw [Real.dist_eq] at h2
    simp only [Pi.sub_apply]
    linarith
  have hbound_int : Integrable (fun ω => C * (1 + |F t (ξ ω)| + M) * K) P := by
    refine Integrable.mul_const ?_ K
    refine Integrable.const_mul ?_ C
    exact ((integrable_const _).add hint.abs).add (integrable_const _)
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun ω => ENNReal.ofReal (C * (1 + |F t (ξ ω)| + M) * K))
    (Filter.Eventually.of_forall hmeas) ?_ ?_
    (Filter.Eventually.of_forall fun ω => (ENNReal.continuous_ofReal.comp (hreal ω)).tendsto yv₀)
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds yv₀ one_pos) fun yv hyv =>
      Filter.Eventually.of_forall fun ω => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul ?_ (hprod_le _)
      (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)
      (mul_nonneg hC (add_nonneg (add_nonneg zero_le_one (abs_nonneg _)) hM0))
    refine (hΨC _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := abs_sub (F t (ξ ω)) (postMean k a η yv t)
    linarith [hℓbound yv hyv]
  · exact ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hbound_int.hasFiniteIntegral).ne

end Continuity

/-! ### The fixed-design residual identity, for every observation vector -/

section Pointwise

variable {ι : Type} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {k : X → X → ℝ} {η : ℝ}
  {ξ : Ω → Γ} {F : X → Γ → ℝ} {f : X → Ω → ℝ} {ε : ι → Ω → ℝ}

/-- **Pointwise posterior identity for a fixed design.**  For every observation vector `y`,
`∫ Ψ(F(t, ξ) − μ_a(y)(t)) L_a(ξ, y) dP = (∫ Ψ d𝒩(0, σ²_a(t))) ∫ L_a(ξ, y) dP`, where
`L_a(γ, y) = ∏ᵢ φ_η(yᵢ − F(aᵢ, γ))`. -/
theorem lintegral_resid_mul_lik (hk : IsPSDKernel k) (hη : 0 < η) (hr : IsRepr f ξ F)
    (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P) (hind : IndepFun ξ (obsVec ε) P)
    (a : ι → X) (t : X) {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨ0 : ∀ r, 0 ≤ Ψ r) {C : ℝ}
    (hΨC : ∀ r, Ψ r ≤ C * (1 + |r|)) (yv : ι → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Ψ (F t (ξ ω) - postMean k a η yv t)) *
        lik F η (fun _ => a) (ξ ω) yv ∂P =
      (∫⁻ r, ENNReal.ofReal (Ψ r) ∂gaussianReal 0 (postVar k a η t).toNNReal) *
        ∫⁻ ω, lik F η (fun _ => a) (ξ ω) yv ∂P := by
  have hP : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hξ := hr.meas_ξ
  have hF := hr.meas_F
  have hind' : IndepFun (path f) (obsVec ε) P := hr.indepFun_path hind
  have hFint : Integrable (fun ω => F t (ξ ω)) P := by
    have := hf.integrable t
    rwa [hr.eval_eq t] at this
  have hpair := hf.isCenteredGaussianPair hε hind' a t
  -- notation
  obtain ⟨h, hh_def⟩ : ∃ h : (ι → ℝ) → ℝ≥0∞, h = fun yv => ∫⁻ ω,
      ENNReal.ofReal (Ψ (F t (ξ ω) - postMean k a η yv t)) * lik F η (fun _ => a) (ξ ω) yv ∂P :=
    ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p : (ι → ℝ) → ℝ≥0∞, p = fun yv => ∫⁻ ω,
      lik F η (fun _ => a) (ξ ω) yv ∂P := ⟨_, rfl⟩
  obtain ⟨cΨ, hc_def⟩ : ∃ cΨ : ℝ≥0∞, cΨ = ∫⁻ r, ENNReal.ofReal (Ψ r)
      ∂gaussianReal 0 (postVar k a η t).toNNReal := ⟨_, rfl⟩
  suffices hsuff : h = fun yv => cΨ * p yv by
    have := congrFun hsuff yv
    rw [hh_def, hp_def, hc_def] at this
    exact this
  -- measurability
  have hpostm : Measurable fun yv : ι → ℝ => postMean k a η yv t :=
    (continuous_postMean k a η t).measurable
  have hlikm : Measurable fun q : Ω × (ι → ℝ) => lik F η (fun _ => a) (ξ q.1) q.2 :=
    measurable_lik_comp hF measurable_const η (hξ.comp measurable_fst) measurable_snd
  have hlik1 : ∀ yv : ι → ℝ, Measurable fun ω => lik F η (fun _ => a) (ξ ω) yv := fun yv =>
    measurable_lik_comp hF measurable_const η hξ measurable_const
  have hFξ : Measurable fun ω => F t (ξ ω) := (Measurable.of_uncurry_left (f := F) hF).comp hξ
  have hΨm : Measurable fun q : Ω × (ι → ℝ) =>
      ENNReal.ofReal (Ψ (F t (ξ q.1) - postMean k a η q.2 t)) :=
    Measurable.ennreal_ofReal (hΨc.measurable.comp
      (((Measurable.of_uncurry_left (f := F) hF).comp (hξ.comp measurable_fst)).sub
        (hpostm.comp measurable_snd)))
  have hint_meas : ∀ yv : ι → ℝ, Measurable fun ω =>
      ENNReal.ofReal (Ψ (F t (ξ ω) - postMean k a η yv t)) * lik F η (fun _ => a) (ξ ω) yv :=
    fun yv => (Measurable.ennreal_ofReal (hΨc.measurable.comp (hFξ.sub measurable_const))).mul
      (hlik1 yv)
  have hh_meas : Measurable h := by
    rw [hh_def]
    exact Measurable.lintegral_prod_left' (hΨm.mul hlikm)
  have hp_meas : Measurable p := by
    rw [hp_def]
    exact Measurable.lintegral_prod_left' hlikm
  -- continuity
  have hh_cont : Continuous h := by
    have : h = fun yv => ∫⁻ ω, ENNReal.ofReal (Ψ (F t (ξ ω) - postMean k a η yv t) *
        ∏ i, gaussianPDFReal 0 (noiseVar η) (yv i - F (a i) (ξ ω))) ∂P := by
      rw [hh_def]
      funext yv
      congr 1
      funext ω
      rw [lik, ← ENNReal.ofReal_mul (hΨ0 _)]
    rw [this]
    exact continuous_lintegral_resid_lik hξ hF a t hFint hΨc hΨ0 hΨC
  have hp_cont : Continuous p := by
    have : p = fun yv => ∫⁻ ω, ENNReal.ofReal ((fun _ : ℝ => (1 : ℝ))
        (F t (ξ ω) - postMean k a η yv t) *
        ∏ i, gaussianPDFReal 0 (noiseVar η) (yv i - F (a i) (ξ ω))) ∂P := by
      rw [hp_def]
      funext yv
      congr 1
      funext ω
      simp only [lik, one_mul]
    rw [this]
    exact continuous_lintegral_resid_lik (k := k) (Ψ := fun _ => (1 : ℝ)) (C := 1) hξ hF a t hFint
      continuous_const (fun _ => zero_le_one) fun r => by simp [abs_nonneg]
  have hc_ne_top : cΨ ≠ ∞ := by
    have hint1 : Integrable (fun r : ℝ => C * (1 + |r|))
        (gaussianReal 0 (postVar k a η t).toNNReal) :=
      ((integrable_const _).add
        ((memLp_id_gaussianReal (μ := 0) (v := (postVar k a η t).toNNReal) 1).integrable
          (by norm_num)).abs).const_mul C
    rw [hc_def]
    exact ((lintegral_mono fun r => ENNReal.ofReal_le_ofReal (hΨC r)).trans_lt
      ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hint1.hasFiniteIntegral)).ne
  -- the law of the fixed-design observations
  have hY : Measurable (obsVec (noisyObs f a ε)) :=
    measurable_pi_iff.2 fun i => (hr.measurable_eval (a i)).add (hε.meas i)
  have hlaw : ∀ (Φ : Γ × (ι → ℝ) → ℝ≥0∞), Measurable Φ →
      ∫⁻ ω, Φ (ξ ω, obsVec (noisyObs f a ε) ω) ∂P =
        ∫⁻ ω, (∫⁻ yv, Φ (ξ ω, yv) * lik F η (fun _ => a) (ξ ω) yv) ∂P := fun Φ hΦ =>
    lintegral_comp_obs (D := fun _ => a) hξ hF hε hη hind (fun _ _ _ _ => rfl) measurable_const
      (Y := obsVec (noisyObs f a ε)) (fun ω => funext fun i => by
        change ε i ω + F (a i) (ξ ω) = f (a i) ω + ε i ω
        rw [hr.eq]
        ring) hΦ
  have hswap : ∀ (Φ : Γ × (ι → ℝ) → ℝ≥0∞), Measurable Φ →
      ∫⁻ ω, (∫⁻ yv, Φ (ξ ω, yv) * lik F η (fun _ => a) (ξ ω) yv) ∂P =
        ∫⁻ yv, ∫⁻ ω, Φ (ξ ω, yv) * lik F η (fun _ => a) (ξ ω) yv ∂P := fun Φ hΦ =>
    lintegral_lintegral_swap (f := fun ω yv => Φ (ξ ω, yv) * lik F η (fun _ => a) (ξ ω) yv)
      ((hΦ.comp ((hξ.comp measurable_fst).prodMk measurable_snd)).mul hlikm).aemeasurable
  have hres : ∀ ω, F t (ξ ω) - postMean k a η (obsVec (noisyObs f a ε) ω) t =
      resid (f t) (gram k a η) (crossVec k a t) (noisyObs f a ε) ω := fun ω => by
    unfold resid linPred postMean
    rw [hr.eq]
  have hresm : Measurable (resid (f t) (gram k a η) (crossVec k a t) (noisyObs f a ε)) :=
    (hr.measurable_eval t).sub
      (measurable_linPred fun i => (hr.measurable_eval (a i)).add (hε.meas i))
  have hindep := gp_indepFun_resid hk hη t hpair
  have hcΨ : ∫⁻ ω, ENNReal.ofReal
      (Ψ (resid (f t) (gram k a η) (crossVec k a t) (noisyObs f a ε) ω)) ∂P = cΨ := by
    rw [hc_def, ← gp_map_resid hk hη t hpair,
      lintegral_map (Measurable.ennreal_ofReal hΨc.measurable) hresm]
  -- almost-everywhere equality
  have hae : h =ᵐ[volume] fun yv => cΨ * p yv := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hh_meas (hp_meas.const_mul cΨ)
      fun s hs _ => ?_
    obtain ⟨χ, hχ⟩ : ∃ χ : (ι → ℝ) → ℝ≥0∞, χ = s.indicator fun _ => 1 := ⟨_, rfl⟩
    have hχm : Measurable χ := hχ ▸ measurable_const.indicator hs
    have hχ_mul : ∀ (g : (ι → ℝ) → ℝ≥0∞) (yv), s.indicator g yv = χ yv * g yv := by
      intro g yv
      by_cases hyv : yv ∈ s
      · simp [Set.indicator_of_mem hyv, hχ]
      · simp [Set.indicator_of_notMem hyv, hχ]
    have hΦ₁ : Measurable fun q : Γ × (ι → ℝ) =>
        χ q.2 * ENNReal.ofReal (Ψ (F t q.1 - postMean k a η q.2 t)) :=
      (hχm.comp measurable_snd).mul (Measurable.ennreal_ofReal (hΨc.measurable.comp
        (((Measurable.of_uncurry_left (f := F) hF).comp measurable_fst).sub
          (hpostm.comp measurable_snd))))
    have hPs : ∫⁻ yv in s, p yv = ∫⁻ ω, χ (obsVec (noisyObs f a ε) ω) ∂P := by
      rw [hlaw (fun q => χ q.2) (hχm.comp measurable_snd),
        hswap (fun q => χ q.2) (hχm.comp measurable_snd),
        ← lintegral_indicator hs]
      congr 1
      funext yv
      rw [hχ_mul]
      simp only [hp_def]
      exact (lintegral_const_mul _ (hlik1 yv)).symm
    calc ∫⁻ yv in s, h yv
        = ∫⁻ yv, ∫⁻ ω, χ yv * ENNReal.ofReal (Ψ (F t (ξ ω) - postMean k a η yv t)) *
            lik F η (fun _ => a) (ξ ω) yv ∂P := by
          rw [← lintegral_indicator hs]
          congr 1
          funext yv
          rw [hχ_mul]
          simp only [hh_def]
          rw [← lintegral_const_mul _ (hint_meas yv)]
          congr 1
          funext ω
          rw [mul_assoc]
      _ = ∫⁻ ω, (∫⁻ yv, χ yv * ENNReal.ofReal (Ψ (F t (ξ ω) - postMean k a η yv t)) *
            lik F η (fun _ => a) (ξ ω) yv) ∂P := (hswap _ hΦ₁).symm
      _ = ∫⁻ ω, χ (obsVec (noisyObs f a ε) ω) * ENNReal.ofReal
            (Ψ (F t (ξ ω) - postMean k a η (obsVec (noisyObs f a ε) ω) t)) ∂P :=
          (hlaw _ hΦ₁).symm
      _ = (∫⁻ ω, χ (obsVec (noisyObs f a ε) ω) ∂P) * ∫⁻ ω, ENNReal.ofReal
            (Ψ (resid (f t) (gram k a η) (crossVec k a t) (noisyObs f a ε) ω)) ∂P := by
          simp_rw [hres]
          exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hχm.comp hY).aemeasurable
            (Measurable.ennreal_ofReal (hΨc.measurable.comp hresm)).aemeasurable
            (hindep.symm.comp hχm (Measurable.ennreal_ofReal hΨc.measurable))
      _ = (∫⁻ yv in s, p yv) * cΨ := by rw [hPs, hcΨ]
      _ = ∫⁻ yv in s, cΨ * p yv := by rw [lintegral_const_mul cΨ hp_meas, mul_comm]
  exact (Continuous.ae_eq_iff_eq volume hh_cont
    ((ENNReal.continuous_const_mul hc_ne_top).comp hp_cont)).1 hae

end Pointwise

end GP
