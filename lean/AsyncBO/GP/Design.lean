import AsyncBO.GP.ObsLaw
import AsyncBO.GP.PostMeas
import AsyncBO.GP.Regret

/-!
# Conditioning on adaptive designs over a general search space (rung 5b, part 2)

For a completion schedule `S` and decision rules `ρ`, the locations of the steps `S j` are a
function `designOf ρ hS j` of the observations `y_{S j}` alone: the unique fixed point of the
causal recursion `x_i = ρ_i(x_{S i}, y_{S i})` (`designOf_apply`, `eq_designOf`).  This map is
causal and measurable, so the law of the data `(ξ, y_{S j})` has the density
`∏ᵢ φ_η(yᵢ − F(designOf(y)ᵢ, ξ))` (`IsAdaptiveDesign.lintegral_comp_data`), and combining it
with the fixed-design pointwise identity gives the **master lemma**
`IsAdaptiveDesign.lintegral_comp_resid`: for a measurable selector `θ` of a point from the data,

  `𝔼 Ψ(y_{S j}, f(θ(y)) − μ_{D_j}(θ(y))) = ∫ (∫ Ψ(v, r) d𝒩(0, σ²_{D(v)}(θ v))) · p(v) dv`,

where `p(v) = 𝔼 lik(ξ, v)` is the marginal density of the data.  Consequences:
* `integral_posPart_ucb_le'`: Lemma 13 at a fixed point (the `A₂` terms);
* `integrable_adaptResid'`: `f(x_j) − μ_{D_j}(x_j)` is integrable with mean zero;
* `integral_ucb_eval_sub_eval'`: the tower identity (47)–(48).
No finiteness of `X` is used anywhere; the kernel is assumed jointly measurable.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

namespace GP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {X : Type} [MeasurableSpace X] {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

/-! ### Auxiliary facts -/

section Aux

theorem ofReal_max_zero (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_eq_zero.2 h, ENNReal.ofReal_zero]
  · rw [max_eq_left h]

theorem abs_le_posPart_add_negPart (r : ℝ) : |r| ≤ max r 0 + max (-r) 0 := by
  rcases le_total r 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.2 h)]
    simp
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
    simp

/-- From a Lebesgue-integral bound on a nonnegative measurable function to integrability and a
Bochner-integral bound. -/
theorem integrable_and_integral_le_of_lintegral_le {g : Ω → ℝ} (hg : Measurable g)
    (hg0 : ∀ ω, 0 ≤ g ω) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ ENNReal.ofReal c) :
    Integrable g P ∧ ∫ ω, g ω ∂P ≤ c := by
  have hfin : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P < ∞ := hc.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg0)).2 hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0) hg.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hc0 hc

/-- `𝔼[Z₊] ≤ 1` for `Z ~ 𝒩(0, v)` with `v ≤ 1`. -/
theorem lintegral_ofReal_posPart_gaussianReal_le (v : ℝ≥0) (hv : (v : ℝ) ≤ 1) :
    ∫⁻ r, ENNReal.ofReal (max r 0) ∂gaussianReal 0 v ≤ 1 := by
  have hint : Integrable (fun r : ℝ => max r 0) (gaussianReal 0 v) :=
    ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable (by norm_num)).pos_part
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun r => le_max_right _ _)]
  have h := integral_posPart_sub_gaussianReal_le v (a := 0) le_rfl
  have h0 : -(0 : ℝ) ^ 2 / (2 * (v : ℝ)) = 0 := by simp
  rw [h0, Real.exp_zero, mul_one] at h
  simp only [sub_zero] at h
  refine (ENNReal.ofReal_le_ofReal (h.trans ?_)).trans_eq ENNReal.ofReal_one
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  calc √(v : ℝ) ≤ 1 := Real.sqrt_le_one.2 hv
    _ = √1 := Real.sqrt_one.symm
    _ ≤ √(2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])

/-- Symmetry of the centred Gaussian: `𝔼[Z₋] = 𝔼[Z₊]`. -/
theorem lintegral_ofReal_negPart_gaussianReal (v : ℝ≥0) :
    ∫⁻ r, ENNReal.ofReal (max (-r) 0) ∂gaussianReal 0 v =
      ∫⁻ r, ENNReal.ofReal (max r 0) ∂gaussianReal 0 v := by
  have h := lintegral_map (μ := gaussianReal 0 v) (f := fun r : ℝ => ENNReal.ofReal (max r 0))
    (g := fun r : ℝ => -r) (measurable_id.max measurable_const).ennreal_ofReal measurable_neg
  rw [gaussianReal_map_neg, neg_zero] at h
  exact h.symm

end Aux

/-! ### The design as a function of the data -/

section Schedule

variable {S : Fin n → Finset (Fin n)}

/-- A completion schedule: `S j` lies strictly below `j` and `S` is monotone. -/
structure IsSchedule (S : Fin n → Finset (Fin n)) : Prop where
  lt_of_mem : ∀ j, ∀ i ∈ S j, i < j
  mono : ∀ i j, i ≤ j → S i ⊆ S j

theorem IsSchedule.subset_of_mem (hS : IsSchedule S) {i j : Fin n} (hi : i ∈ S j) : S i ⊆ S j :=
  hS.mono i j (hS.lt_of_mem j i hi).le

/-- Restriction of a vector indexed by `S j` to `S i`, for `i ∈ S j`. -/
def restr (hS : IsSchedule S) {j : Fin n} (i : ↥(S j)) {β : Type*} (w : ↥(S j) → β) :
    ↥(S i) → β :=
  fun l => w ⟨l.val, hS.subset_of_mem i.property l.property⟩

theorem measurable_restr {β : Type*} [MeasurableSpace β] (hS : IsSchedule S) {j : Fin n}
    (i : ↥(S j)) : Measurable (restr hS i (β := β)) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

variable (ρ : (j : Fin n) → (↥(S j) → X) → (↥(S j) → ℝ) → X)

/-- One step of the design recursion at fixed observations `v`. -/
def designUpd (hS : IsSchedule S) (j : Fin n) (v : ↥(S j) → ℝ) (xv : ↥(S j) → X) :
    ↥(S j) → X :=
  fun i => ρ i (restr hS i xv) (restr hS i v)

omit [MeasurableSpace X] in
theorem isCausal_designUpd (hS : IsSchedule S) (j : Fin n) (v : ↥(S j) → ℝ) :
    IsCausal (designUpd ρ hS j v) := by
  intro i xv xv' h
  simp only [designUpd]
  congr 1
  funext l
  exact h _ (Subtype.coe_lt_coe.1 (hS.lt_of_mem i l l.property))

variable [Nonempty X]

/-- The design determined by the observations `v` of the steps `S j`: the unique fixed point of
the design recursion. -/
def designOf (hS : IsSchedule S) (j : Fin n) (v : ↥(S j) → ℝ) : ↥(S j) → X :=
  causalFix (designUpd ρ hS j v) fun _ => Classical.arbitrary X

omit [MeasurableSpace X] in
theorem designOf_apply (hS : IsSchedule S) (j : Fin n) (v : ↥(S j) → ℝ) (i : ↥(S j)) :
    designOf ρ hS j v i = ρ i (restr hS i (designOf ρ hS j v)) (restr hS i v) :=
  (congrFun ((isCausal_designUpd ρ hS j v).causalFix_fixed _) i).symm

omit [MeasurableSpace X] in
theorem eq_designOf (hS : IsSchedule S) (j : Fin n) {v : ↥(S j) → ℝ} {xv : ↥(S j) → X}
    (hxv : ∀ i, xv i = ρ i (restr hS i xv) (restr hS i v)) : xv = designOf ρ hS j v :=
  (isCausal_designUpd ρ hS j v).eq_causalFix (funext fun i => (hxv i).symm) _

omit [MeasurableSpace X] in
theorem isCausal_designOf (hS : IsSchedule S) (j : Fin n) : IsCausal (designOf ρ hS j) := by
  intro i
  refine (wellFounded_lt (α := ↥(S j))).induction
    (C := fun i => ∀ v v' : ↥(S j) → ℝ, (∀ l < i, v l = v' l) →
      designOf ρ hS j v i = designOf ρ hS j v' i) i fun i ih v v' h => ?_
  rw [designOf_apply, designOf_apply]
  congr 1
  · funext l
    have hlt : (⟨l.val, hS.subset_of_mem i.property l.property⟩ : ↥(S j)) < i :=
      Subtype.coe_lt_coe.1 (hS.lt_of_mem i l l.property)
    exact ih _ hlt v v' fun m hm => h m (hm.trans hlt)
  · funext l
    exact h _ (Subtype.coe_lt_coe.1 (hS.lt_of_mem i l l.property))

theorem measurable_designOf (hS : IsSchedule S)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2) (j : Fin n) :
    Measurable (designOf ρ hS j) := by
  refine measurable_causalFix (u := designUpd ρ hS j) ?_ _
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun p : (↥(S j) → ℝ) × (↥(S j) → X) => restr hS i p.2 :=
    (measurable_restr hS i).comp measurable_snd
  have h2 : Measurable fun p : (↥(S j) → ℝ) × (↥(S j) → X) => restr hS i p.1 :=
    (measurable_restr hS i).comp measurable_fst
  exact (hρ i).comp (h1.prodMk h2)

end Schedule

/-! ### Adaptive designs -/

section Adaptive

variable {f : X → Ω → ℝ} {ε : Fin n → Ω → ℝ} {S : Fin n → Finset (Fin n)}
  {ρ : (j : Fin n) → (↥(S j) → X) → (↥(S j) → ℝ) → X} {x : Fin n → Ω → X} {y : Fin n → Ω → ℝ}
  {ξ : Ω → Γ} {F : X → Γ → ℝ} {k : X → X → ℝ} {η : ℝ}

namespace IsAdaptiveDesign

omit mΩ in
theorem isSchedule (hd : IsAdaptiveDesign f ε S ρ x y) : IsSchedule S :=
  ⟨hd.lt_of_mem, hd.mono⟩

variable [Nonempty X]

omit mΩ in
/-- The realised design of step `j` is the fixed point determined by the realised data. -/
theorem design_eq (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n) (ω : Ω) :
    (fun i : ↥(S j) => x i ω) = designOf ρ hd.isSchedule j (fun i : ↥(S j) => y i ω) :=
  eq_designOf ρ hd.isSchedule j fun i => hd.x_eq i ω

/-- Measurability of the design and the observations, on a general search space. -/
theorem measurable_xy' (hd : IsAdaptiveDesign f ε S ρ x y) (hr : IsRepr f ξ F)
    (hε : ∀ i, Measurable (ε i))
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2) :
    ∀ j, Measurable (x j) ∧ Measurable (y j) := by
  intro j
  refine (wellFounded_lt (α := Fin n)).induction
    (C := fun j => Measurable (x j) ∧ Measurable (y j)) j fun j ih => ?_
  have hY : Measurable fun ω => fun i : ↥(S j) => y i ω :=
    measurable_pi_iff.2 fun i => (ih i (hd.lt_of_mem j i i.property)).2
  have hx : Measurable (x j) := by
    have : x j = fun ω =>
        ρ j (designOf ρ hd.isSchedule j fun i : ↥(S j) => y i ω) fun i : ↥(S j) => y i ω := by
      funext ω
      rw [hd.x_eq j ω, hd.design_eq j ω]
    rw [this]
    exact (hρ j).comp (((measurable_designOf ρ hd.isSchedule hρ j).comp hY).prodMk hY)
  refine ⟨hx, ?_⟩
  have : y j = fun ω => f (x j ω) ω + ε j ω := funext fun ω => hd.y_eq j ω
  rw [this]
  exact (hr.measurable_comp hx).add (hε j)

/-- **Law of the data of step `j`.** -/
theorem lintegral_comp_data (hr : IsRepr f ξ F) (hε : IsWhiteNoise ε η P) (hη : 0 < η)
    (hind : IndepFun ξ (obsVec ε) P) (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2) (j : Fin n)
    {Φ : Γ × (↥(S j) → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (ξ ω, fun i : ↥(S j) => y i ω) ∂P =
      ∫⁻ ω, (∫⁻ v, Φ (ξ ω, v) * lik F η (designOf ρ hd.isSchedule j) (ξ ω) v) ∂P := by
  have hind' : IndepFun ξ (obsVec fun i : ↥(S j) => ε i) P :=
    hind.comp (φ := id) (ψ := fun e : Fin n → ℝ => fun i : ↥(S j) => e i) measurable_id
      (measurable_pi_iff.2 fun i => measurable_pi_apply (i : Fin n))
  refine lintegral_comp_obs (D := designOf ρ hd.isSchedule j) hr.meas_ξ hr.meas_F
    (hε.restrict (S j)) hη hind' (isCausal_designOf ρ hd.isSchedule j)
    (measurable_designOf ρ hd.isSchedule hρ j) (Y := fun ω => fun i : ↥(S j) => y i ω) ?_ hΦ
  intro ω
  funext i
  change ε i ω + F (designOf ρ hd.isSchedule j (fun i : ↥(S j) => y i ω) i) (ξ ω) = y i ω
  rw [← hd.design_eq j ω]
  change ε i ω + F (x i ω) (ξ ω) = y i ω
  rw [hd.y_eq i ω, hr.eq]
  ring

/-- The marginal density of the data integrates to one. -/
theorem lintegral_lik_eq_one (hr : IsRepr f ξ F) (hε : IsWhiteNoise ε η P) (hη : 0 < η)
    (hind : IndepFun ξ (obsVec ε) P) (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2) (j : Fin n) :
    ∫⁻ v, ∫⁻ ω, lik F η (designOf ρ hd.isSchedule j) (ξ ω) v ∂P = 1 := by
  have hP : IsProbabilityMeasure P := hε.hasGaussianLaw.isProbabilityMeasure
  have hDm := measurable_designOf ρ hd.isSchedule hρ j
  have hlikm : Measurable fun q : Ω × (↥(S j) → ℝ) =>
      lik F η (designOf ρ hd.isSchedule j) (ξ q.1) q.2 :=
    measurable_lik_comp hr.meas_F hDm η (hr.meas_ξ.comp measurable_fst) measurable_snd
  have h := hd.lintegral_comp_data hr hε hη hind hρ j (Φ := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at h
  rw [lintegral_lintegral_swap
    (f := fun ω v => lik F η (designOf ρ hd.isSchedule j) (ξ ω) v) hlikm.aemeasurable] at h
  exact h.symm

/-- **Master lemma: conditioning on the adaptive data.**  For a measurable selector `θ` of a
point from the data of step `j`, and `Ψ` continuous, nonnegative and of linear growth in its
second argument,

  `𝔼 Ψ(y_{S j}, f(θ(y_{S j})) − μ_{D_j}(θ(y_{S j})))
      = ∫ (∫ Ψ(v, r) d𝒩(0, σ²_{D(v)}(θ v))) · 𝔼[lik(ξ, v)] dv`. -/
theorem lintegral_comp_resid (hk : IsPSDKernel k) (hη : 0 < η)
    (hkm : Measurable fun p : X × X => k p.1 p.2) (hr : IsRepr f ξ F) (hf : IsCenteredGP f k P)
    (hε : IsWhiteNoise ε η P) (hind : IndepFun ξ (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2) (j : Fin n)
    {θ : (↥(S j) → ℝ) → X} (hθ : Measurable θ) {Ψ : (↥(S j) → ℝ) → ℝ → ℝ}
    (hΨm : Measurable fun p : (↥(S j) → ℝ) × ℝ => Ψ p.1 p.2) (hΨc : ∀ v, Continuous (Ψ v))
    (hΨ0 : ∀ v r, 0 ≤ Ψ v r) {C : ℝ} (hΨC : ∀ v r, Ψ v r ≤ C * (1 + |r|)) :
    ∫⁻ ω, ENNReal.ofReal (Ψ (fun i : ↥(S j) => y i ω)
        (f (θ fun i : ↥(S j) => y i ω) ω - postMean k (fun i : ↥(S j) => x i ω) η
          (fun i : ↥(S j) => y i ω) (θ fun i : ↥(S j) => y i ω))) ∂P =
      ∫⁻ v, (∫⁻ r, ENNReal.ofReal (Ψ v r)
          ∂gaussianReal 0 (postVar k (designOf ρ hd.isSchedule j v) η (θ v)).toNNReal) *
        ∫⁻ ω, lik F η (designOf ρ hd.isSchedule j) (ξ ω) v ∂P := by
  have hP := hf.isProbabilityMeasure
  have hξ := hr.meas_ξ
  have hF := hr.meas_F
  have hDm := measurable_designOf ρ hd.isSchedule hρ j
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : Γ × (↥(S j) → ℝ) → ℝ≥0∞, Φ = fun p => ENNReal.ofReal
      (Ψ p.2 (F (θ p.2) p.1 - postMean k (designOf ρ hd.isSchedule j p.2) η p.2 (θ p.2))) :=
    ⟨_, rfl⟩
  have hΦ : Measurable Φ := by
    rw [hΦ_def]
    refine Measurable.ennreal_ofReal (hΨm.comp (measurable_snd.prodMk ?_))
    exact (hF.comp ((hθ.comp measurable_snd).prodMk measurable_fst)).sub
      (measurable_postMean hkm (hDm.comp measurable_snd) η measurable_snd (hθ.comp measurable_snd))
  have hlikm : Measurable fun q : Ω × (↥(S j) → ℝ) =>
      lik F η (designOf ρ hd.isSchedule j) (ξ q.1) q.2 :=
    measurable_lik_comp hF hDm η (hξ.comp measurable_fst) measurable_snd
  have hε' := hε.restrict (S j)
  have hind' : IndepFun ξ (obsVec fun i : ↥(S j) => ε i) P :=
    hind.comp (φ := id) (ψ := fun e : Fin n → ℝ => fun i : ↥(S j) => e i) measurable_id
      (measurable_pi_iff.2 fun i => measurable_pi_apply (i : Fin n))
  calc ∫⁻ ω, ENNReal.ofReal (Ψ (fun i : ↥(S j) => y i ω)
        (f (θ fun i : ↥(S j) => y i ω) ω - postMean k (fun i : ↥(S j) => x i ω) η
          (fun i : ↥(S j) => y i ω) (θ fun i : ↥(S j) => y i ω))) ∂P
      = ∫⁻ ω, Φ (ξ ω, fun i : ↥(S j) => y i ω) ∂P := by
        congr 1
        funext ω
        rw [hΦ_def]
        simp only
        rw [hr.eq, hd.design_eq j ω]
    _ = ∫⁻ ω, (∫⁻ v, Φ (ξ ω, v) * lik F η (designOf ρ hd.isSchedule j) (ξ ω) v) ∂P :=
        hd.lintegral_comp_data hr hε hη hind hρ j hΦ
    _ = ∫⁻ v, ∫⁻ ω, Φ (ξ ω, v) * lik F η (designOf ρ hd.isSchedule j) (ξ ω) v ∂P :=
        lintegral_lintegral_swap
          (f := fun ω v => Φ (ξ ω, v) * lik F η (designOf ρ hd.isSchedule j) (ξ ω) v)
          ((hΦ.comp ((hξ.comp measurable_fst).prodMk measurable_snd)).mul hlikm).aemeasurable
    _ = ∫⁻ v, (∫⁻ r, ENNReal.ofReal (Ψ v r)
          ∂gaussianReal 0 (postVar k (designOf ρ hd.isSchedule j v) η (θ v)).toNNReal) *
        ∫⁻ ω, lik F η (designOf ρ hd.isSchedule j) (ξ ω) v ∂P := by
        congr 1
        funext v
        have h := lintegral_resid_mul_lik hk hη hr hf hε' hind' (designOf ρ hd.isSchedule j v)
          (θ v) (hΨc v) (hΨ0 v) (hΨC v) v
        have hl : ∀ ω, lik F η (fun _ => designOf ρ hd.isSchedule j v) (ξ ω) v =
            lik F η (designOf ρ hd.isSchedule j) (ξ ω) v := fun ω => rfl
        simp only [hl] at h
        rw [hΦ_def]
        exact h

/-! ### The `A₂` terms: Gaussian tail bound at a fixed point -/

/-- **Lemma 13 at a fixed point under adaptive data**, on a general search space.  For
`k(x, x) ≤ 1` and `β ≥ 0`, `𝔼[(f(x₀) − U_j(x₀))₊] ≤ e^{−β/2} / √(2π)`. -/
theorem integral_posPart_ucb_le' (hk : IsPSDKernel k) (hη : 0 < η) (hk1 : ∀ x, k x x ≤ 1)
    (hkm : Measurable fun p : X × X => k p.1 p.2) (hr : IsRepr f ξ F) (hf : IsCenteredGP f k P)
    (hε : IsWhiteNoise ε η P) (hind : IndepFun ξ (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2) (j : Fin n)
    (x₀ : X) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun ω => max (f x₀ ω -
      ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β x₀) 0) P ∧
    ∫ ω, max (f x₀ ω - ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β x₀) 0 ∂P
      ≤ Real.exp (-β / 2) / √(2 * Real.pi) := by
  have hP := hf.isProbabilityMeasure
  have hDm := measurable_designOf ρ hd.isSchedule hρ j
  have hmeas := hd.measurable_xy' hr hε.meas hρ
  have hY : Measurable fun ω => fun i : ↥(S j) => y i ω :=
    measurable_pi_iff.2 fun i => (hmeas i).2
  have hxS : Measurable fun ω => fun i : ↥(S j) => x i ω :=
    measurable_pi_iff.2 fun i => (hmeas i).1
  have hlikm : Measurable fun q : Ω × (↥(S j) → ℝ) =>
      lik F η (designOf ρ hd.isSchedule j) (ξ q.1) q.2 :=
    measurable_lik_comp hr.meas_F hDm η (hr.meas_ξ.comp measurable_fst) measurable_snd
  obtain ⟨Ψ, hΨ_def⟩ : ∃ Ψ : (↥(S j) → ℝ) → ℝ → ℝ,
      Ψ = fun v r => max (r - √β * √(postVar k (designOf ρ hd.isSchedule j v) η x₀)) 0 :=
    ⟨_, rfl⟩
  have hΨm : Measurable fun p : (↥(S j) → ℝ) × ℝ => Ψ p.1 p.2 := by
    rw [hΨ_def]
    exact (measurable_snd.sub ((measurable_postVar hkm (hDm.comp measurable_fst) η
      measurable_const).sqrt.const_mul _)).max measurable_const
  have hΨc : ∀ v, Continuous (Ψ v) := fun v => by
    rw [hΨ_def]
    exact (continuous_id.sub continuous_const).max continuous_const
  have hΨ0 : ∀ v r, 0 ≤ Ψ v r := fun v r => by
    rw [hΨ_def]
    exact le_max_right _ _
  have hΨC : ∀ v r, Ψ v r ≤ 1 * (1 + |r|) := fun v r => by
    rw [hΨ_def, one_mul]
    refine max_le ?_ (by positivity)
    have : 0 ≤ √β * √(postVar k (designOf ρ hd.isSchedule j v) η x₀) := by positivity
    linarith [le_abs_self r]
  have hfun : (fun ω => max (f x₀ ω -
      ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β x₀) 0) =
      fun ω => Ψ (fun i : ↥(S j) => y i ω)
        (f x₀ ω - postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) x₀) := by
    funext ω
    rw [hΨ_def]
    simp only [ucb, sub_add_eq_sub_sub]
    rw [← hd.design_eq j ω]
  have hmas := hd.lintegral_comp_resid hk hη hkm hr hf hε hind hρ j (θ := fun _ => x₀)
    measurable_const hΨm hΨc hΨ0 hΨC
  have hinner : ∀ v, ∫⁻ r, ENNReal.ofReal (Ψ v r)
      ∂gaussianReal 0 (postVar k (designOf ρ hd.isSchedule j v) η x₀).toNNReal ≤
      ENNReal.ofReal (Real.exp (-β / 2) / √(2 * Real.pi)) := by
    intro v
    have hv0 : 0 ≤ postVar k (designOf ρ hd.isSchedule j v) η x₀ := postVar_nonneg hk hη x₀
    have hv1 : postVar k (designOf ρ hd.isSchedule j v) η x₀ ≤ 1 :=
      (postVar_le_diag hk hη x₀).trans (hk1 x₀)
    have hint : Integrable (fun r => Ψ v r)
        (gaussianReal 0 (postVar k (designOf ρ hd.isSchedule j v) η x₀).toNNReal) := by
      rw [hΨ_def]
      exact (((memLp_id_gaussianReal 1).integrable (by norm_num)).sub
        (integrable_const _)).pos_part
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hΨ0 v))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := integral_posPart_sub_sqrt_mul_gaussianReal_le
      (postVar k (designOf ρ hd.isSchedule j v) η x₀).toNNReal hβ
    rw [Real.coe_toNNReal _ hv0] at h
    rw [hΨ_def]
    refine h.trans ?_
    have hs : √(postVar k (designOf ρ hd.isSchedule j v) η x₀) ≤ 1 := Real.sqrt_le_one.2 hv1
    calc √(postVar k (designOf ρ hd.isSchedule j v) η x₀) * Real.exp (-β / 2) / √(2 * Real.pi)
        ≤ 1 * Real.exp (-β / 2) / √(2 * Real.pi) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
            (Real.sqrt_nonneg _)
      _ = Real.exp (-β / 2) / √(2 * Real.pi) := by rw [one_mul]
  have hle : ∫⁻ ω, ENNReal.ofReal (Ψ (fun i : ↥(S j) => y i ω)
      (f x₀ ω - postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) x₀)) ∂P ≤
      ENNReal.ofReal (Real.exp (-β / 2) / √(2 * Real.pi)) := by
    calc _ = _ := hmas
      _ ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (-β / 2) / √(2 * Real.pi)) *
            ∫⁻ ω, lik F η (designOf ρ hd.isSchedule j) (ξ ω) v ∂P :=
          lintegral_mono fun v => mul_le_mul' (hinner v) le_rfl
      _ = ENNReal.ofReal (Real.exp (-β / 2) / √(2 * Real.pi)) *
            ∫⁻ v, ∫⁻ ω, lik F η (designOf ρ hd.isSchedule j) (ξ ω) v ∂P :=
          lintegral_const_mul _ (Measurable.lintegral_prod_left' hlikm)
      _ = ENNReal.ofReal (Real.exp (-β / 2) / √(2 * Real.pi)) := by
          rw [hd.lintegral_lik_eq_one hr hε hη hind hρ j, mul_one]
  rw [hfun]
  exact integrable_and_integral_le_of_lintegral_le
    (hΨm.comp (hY.prodMk ((hr.measurable_eval x₀).sub
      (measurable_postMean hkm hxS η hY measurable_const))))
    (fun ω => hΨ0 _ _) (by positivity) hle

/-! ### The `A₃` terms: the residual at `x_j` has mean zero -/

/-- The residual `f(x_j) − μ_{D_j}(x_j)` is integrable with mean zero, on a general search
space. -/
theorem integrable_adaptResid' (hk : IsPSDKernel k) (hη : 0 < η) (hk1 : ∀ x, k x x ≤ 1)
    (hkm : Measurable fun p : X × X => k p.1 p.2) (hr : IsRepr f ξ F) (hf : IsCenteredGP f k P)
    (hε : IsWhiteNoise ε η P) (hind : IndepFun ξ (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2) (j : Fin n) :
    Integrable (adaptResid k η f S x y j) P ∧ ∫ ω, adaptResid k η f S x y j ω ∂P = 0 := by
  have hP := hf.isProbabilityMeasure
  have hDm := measurable_designOf ρ hd.isSchedule hρ j
  have hmeas := hd.measurable_xy' hr hε.meas hρ
  have hY : Measurable fun ω => fun i : ↥(S j) => y i ω :=
    measurable_pi_iff.2 fun i => (hmeas i).2
  have hxS : Measurable fun ω => fun i : ↥(S j) => x i ω :=
    measurable_pi_iff.2 fun i => (hmeas i).1
  have hlikm : Measurable fun q : Ω × (↥(S j) → ℝ) =>
      lik F η (designOf ρ hd.isSchedule j) (ξ q.1) q.2 :=
    measurable_lik_comp hr.meas_F hDm η (hr.meas_ξ.comp measurable_fst) measurable_snd
  have hpm : Measurable fun v => ∫⁻ ω, lik F η (designOf ρ hd.isSchedule j) (ξ ω) v ∂P :=
    Measurable.lintegral_prod_left' hlikm
  have hone := hd.lintegral_lik_eq_one hr hε hη hind hρ j
  -- the selector of `x_j`
  obtain ⟨θ, hθ_def⟩ : ∃ θ : (↥(S j) → ℝ) → X,
      θ = fun v => ρ j (designOf ρ hd.isSchedule j v) v := ⟨_, rfl⟩
  have hθ : Measurable θ := by
    rw [hθ_def]
    exact (hρ j).comp (hDm.prodMk measurable_id)
  have hθY : ∀ ω, θ (fun i : ↥(S j) => y i ω) = x j ω := fun ω => by
    rw [hθ_def]
    simp only
    rw [← hd.design_eq j ω, ← hd.x_eq j ω]
  -- the residual
  have hRω : ∀ ω, f (θ fun i : ↥(S j) => y i ω) ω - postMean k (fun i : ↥(S j) => x i ω) η
      (fun i : ↥(S j) => y i ω) (θ fun i : ↥(S j) => y i ω) = adaptResid k η f S x y j ω :=
    fun ω => by rw [hθY ω]; rfl
  have hRm : Measurable (adaptResid k η f S x y j) :=
    (hr.measurable_comp (hmeas j).1).sub (measurable_postMean hkm hxS η hY (hmeas j).1)
  -- the variance is at most one
  have hv1 : ∀ v, ((postVar k (designOf ρ hd.isSchedule j v) η (θ v)).toNNReal : ℝ) ≤ 1 :=
    fun v => by
      rw [Real.coe_toNNReal _ (postVar_nonneg hk hη _)]
      exact (postVar_le_diag hk hη _).trans (hk1 _)
  -- positive and negative parts
  have hpos := hd.lintegral_comp_resid hk hη hkm hr hf hε hind hρ j hθ
    (Ψ := fun _ r => max r 0) (measurable_snd.max measurable_const)
    (fun _ => continuous_id.max continuous_const) (fun _ r => le_max_right _ _) (C := 1)
    (fun _ r => by
      rw [one_mul]
      exact max_le (by linarith [le_abs_self r]) (by positivity))
  have hneg := hd.lintegral_comp_resid hk hη hkm hr hf hε hind hρ j hθ
    (Ψ := fun _ r => max (-r) 0) (measurable_snd.neg.max measurable_const)
    (fun _ => continuous_neg.max continuous_const) (fun _ r => le_max_right _ _) (C := 1)
    (fun _ r => by
      rw [one_mul]
      exact max_le (by linarith [neg_abs_le r]) (by positivity))
  simp only [hRω] at hpos hneg
  have hneg' : ∫⁻ ω, ENNReal.ofReal (max (-adaptResid k η f S x y j ω) 0) ∂P =
      ∫⁻ ω, ENNReal.ofReal (max (adaptResid k η f S x y j ω) 0) ∂P := by
    rw [hpos, hneg]
    congr 1
    funext v
    rw [lintegral_ofReal_negPart_gaussianReal]
  have hpos_le : ∫⁻ ω, ENNReal.ofReal (max (adaptResid k η f S x y j ω) 0) ∂P ≤ 1 := by
    rw [hpos]
    calc ∫⁻ v, (∫⁻ r, ENNReal.ofReal (max r 0)
          ∂gaussianReal 0 (postVar k (designOf ρ hd.isSchedule j v) η (θ v)).toNNReal) *
          ∫⁻ ω, lik F η (designOf ρ hd.isSchedule j) (ξ ω) v ∂P
        ≤ ∫⁻ v, 1 * ∫⁻ ω, lik F η (designOf ρ hd.isSchedule j) (ξ ω) v ∂P :=
          lintegral_mono fun v =>
            mul_le_mul' (lintegral_ofReal_posPart_gaussianReal_le _ (hv1 v)) le_rfl
      _ = 1 := by rw [lintegral_const_mul _ hpm, hone, mul_one]
  -- integrability
  have hint : Integrable (adaptResid k η f S x y j) P := by
    refine ⟨hRm.aestronglyMeasurable, ?_⟩
    have hbound : ∀ ω, ‖adaptResid k η f S x y j ω‖ₑ ≤
        ENNReal.ofReal (max (adaptResid k η f S x y j ω) 0) +
          ENNReal.ofReal (max (-adaptResid k η f S x y j ω) 0) := fun ω => by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
      exact ENNReal.ofReal_le_ofReal (abs_le_posPart_add_negPart _)
    calc ∫⁻ ω, ‖adaptResid k η f S x y j ω‖ₑ ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (max (adaptResid k η f S x y j ω) 0) +
            ENNReal.ofReal (max (-adaptResid k η f S x y j ω) 0)) ∂P := lintegral_mono hbound
      _ = ∫⁻ ω, ENNReal.ofReal (max (adaptResid k η f S x y j ω) 0) ∂P +
            ∫⁻ ω, ENNReal.ofReal (max (-adaptResid k η f S x y j ω) 0) ∂P :=
          lintegral_add_left ((hRm.max measurable_const).ennreal_ofReal) _
      _ ≤ 1 + 1 := by rw [hneg']; exact add_le_add hpos_le hpos_le
      _ < ∞ := by norm_num
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  have e1 : ∫⁻ ω, ENNReal.ofReal (adaptResid k η f S x y j ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (max (adaptResid k η f S x y j ω) 0) ∂P :=
    lintegral_congr fun ω => (ofReal_max_zero _).symm
  have e2 : ∫⁻ ω, ENNReal.ofReal (-adaptResid k η f S x y j ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (max (-adaptResid k η f S x y j ω) 0) ∂P :=
    lintegral_congr fun ω => (ofReal_max_zero _).symm
  rw [e1, e2, hneg', sub_self]

omit [Nonempty X] in
/-- `√β σ_{D_j}(x_j)` is bounded, hence integrable, when `k(x, x) ≤ 1` (general search space). -/
theorem integrable_sqrt_postVar_eval' [IsFiniteMeasure P] (hk : IsPSDKernel k) (hη : 0 < η)
    (hk1 : ∀ x, k x x ≤ 1) (hkm : Measurable fun p : X × X => k p.1 p.2)
    (hx : ∀ i, Measurable (x i)) (j : Fin n) (β : ℝ) :
    Integrable (fun ω => √β * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω))) P := by
  have hxS : Measurable fun ω => fun i : ↥(S j) => x i ω := measurable_pi_iff.2 fun i => hx i
  refine Integrable.of_bound
    ((measurable_postVar hkm hxS η (hx j)).sqrt.const_mul (√β)).aestronglyMeasurable (√β)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ≤ 1 :=
    Real.sqrt_le_one.2 ((postVar_le_diag hk hη _).trans (hk1 _))
  calc √β * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ≤ √β * 1 :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = √β := mul_one _

omit mΩ [MeasurableSpace X] [Nonempty X] in
/-- `U_j(x_j) − f(x_j) = √β σ_{D_j}(x_j) − (f(x_j) − μ_{D_j}(x_j))`. -/
theorem ucb_eval_sub_eval_eq (j : Fin n) (β : ℝ) :
    (fun ω => ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β (x j ω) -
      f (x j ω) ω) =
      fun ω => √β * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) -
        adaptResid k η f S x y j ω := by
  funext ω
  simp only [ucb, adaptResid]
  ring

/-- `U_j(x_j) − f(x_j)` is integrable, on a general search space. -/
theorem integrable_ucb_eval_sub_eval' (hk : IsPSDKernel k) (hη : 0 < η) (hk1 : ∀ x, k x x ≤ 1)
    (hkm : Measurable fun p : X × X => k p.1 p.2) (hr : IsRepr f ξ F) (hf : IsCenteredGP f k P)
    (hε : IsWhiteNoise ε η P) (hind : IndepFun ξ (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2) (j : Fin n)
    (β : ℝ) :
    Integrable (fun ω => ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β (x j ω) -
      f (x j ω) ω) P := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy' hr hε.meas hρ
  rw [ucb_eval_sub_eval_eq (k := k) (η := η) j β]
  exact (integrable_sqrt_postVar_eval' (P := P) (S := S) hk hη hk1 hkm (fun i => (hmeas i).1)
    j β).sub (hd.integrable_adaptResid' hk hη hk1 hkm hr hf hε hind hρ j).1

/-- **Tower property (47)–(48)** on a general search space:
`𝔼[U_j(x_j) − f(x_j)] = 𝔼[√β σ_{D_j}(x_j)]`. -/
theorem integral_ucb_eval_sub_eval' (hk : IsPSDKernel k) (hη : 0 < η) (hk1 : ∀ x, k x x ≤ 1)
    (hkm : Measurable fun p : X × X => k p.1 p.2) (hr : IsRepr f ξ F) (hf : IsCenteredGP f k P)
    (hε : IsWhiteNoise ε η P) (hind : IndepFun ξ (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2) (j : Fin n)
    (β : ℝ) :
    ∫ ω, (ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β (x j ω) -
        f (x j ω) ω) ∂P
      = ∫ ω, √β * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ∂P := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy' hr hε.meas hρ
  obtain ⟨hRint, hR0⟩ := hd.integrable_adaptResid' hk hη hk1 hkm hr hf hε hind hρ j
  have hσ := integrable_sqrt_postVar_eval' (P := P) (S := S) hk hη hk1 hkm (fun i => (hmeas i).1)
    j β
  rw [ucb_eval_sub_eval_eq (k := k) (η := η) j β, integral_sub hσ hRint, hR0, sub_zero]

end IsAdaptiveDesign

end Adaptive

end GP
