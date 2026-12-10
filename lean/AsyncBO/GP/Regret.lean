import AsyncBO.GP.Adaptive
import AsyncBO.GP.Posterior
import AsyncBO.GP.Tail
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Algebra.Order.Chebyshev

/-!
# Theorem 2 on a finite search space: Bayes simple regret of asynchronous UCB

Rung 4 of the formalisation.  We assemble the regret bound (Theorem 2 of the paper) for the
asynchronous UCB policy on a *finite* search space `X`.

* `ucb k η A v β x = μ_A(x) + √β σ_A(x)` is the acquisition function (33);
* `IsUCBDesign k η β S x y` says that at every step `x j` maximises `U_j` over `X` (32), where
  `U_j` is built from the data `D_j = (x_i, y_i)_{i ∈ S j}` completed when step `j` is
  dispatched;
* `maxInfoGain k η n = Ψ_n` is the maximum information gain of `n` evaluations (35);
* `bayesSimpleRegret f x P = 𝔼[f(x*) − max_j f(x_j)]` (38) and
  `bayesCumRegret f x P = Σ_j 𝔼[f(x*) − f(x_j)]` (39).

On a finite search space the grids `ν_j` of the paper can be taken to be `X` itself, so the
rounding `[x*]_j = x*` is the identity, the term `A₁` of (41) vanishes and Lemma 12 of
Kandasamy et al. (2018) (which needs Assumption 8 on a compact domain) is not needed.  The
per-step decomposition then reads, pointwise in `ω`,

  `f(x*) − f(x_j) ≤ Σ_{x ∈ X} (f(x) − U_j(x))₊ + (U_j(x_j) − f(x_j))`

(`ciSup_sub_le_sum_posPart_add`), where the first sum is the `A₂` term and the second the
`A₃` term.  The `A₂` terms are bounded by the Gaussian tail bound (Lemma 13,
`integral_posPart_ucb_le`), via the conditional law of `f(x) − μ_{D_j}(x)` at a *fixed* `x`
given the adaptive data (`condExp_comp_adaptResidAt`).  The `A₃` terms are handled by the
chain (47)–(52): the tower property (`integral_ucb_eval_sub_eval`), `β_j ≤ β_n`, Lemma 10,
Cauchy–Schwarz and Lemma 7 (`sum_sqrt_mul_sqrt_postVar_le`).  Finally
`BSR(n) ≤ BCR(n)/n` (`bayesSimpleRegret_le_bayesCumRegret_div`).

The main result is `IsAdaptiveDesign.bayesSimpleRegret_le_ucb`: for `β_j ≥ 2 log(j² |X|)`,
`β_j ≤ B`, at most `q − 1` pending evaluations and `ξ_q` as in (34),

  `BSR(n) ≤ π² / (6 √(2π) n) + √(2 ξ_q B Ψ_n / (n log(1 + η⁻²)))`.

The constant `π² / (6 √(2π))` is `Σ_j 1/(j² √(2π))`; the paper (following Kandasamy et al.)
writes it as `√(2π)/12`, which is off by a factor `π`.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory

noncomputable section

namespace GP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Elementary facts about finite suprema -/

section FiniteSup

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `max_i g i − g i₀ ≤ Σ_i (g i − U i)₊ + (U i₀ − g i₀)` whenever `U` is maximised at `i₀`. -/
theorem ciSup_sub_le_sum_posPart_add (g U : ι → ℝ) {i₀ : ι} (hU : ∀ i, U i ≤ U i₀) :
    (⨆ i, g i) - g i₀ ≤ ∑ i, max (g i - U i) 0 + (U i₀ - g i₀) := by
  have h : (⨆ i, g i) ≤ ∑ i, max (g i - U i) 0 + U i₀ := by
    refine ciSup_le fun i => ?_
    have h1 : g i - U i ≤ max (g i - U i) 0 := le_max_left _ _
    have h2 : max (g i - U i) 0 ≤ ∑ i, max (g i - U i) 0 :=
      Finset.single_le_sum (f := fun i => max (g i - U i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_univ i)
    linarith [hU i]
  linarith

/-- `(Σ_i g i) / card ι ≤ max_i g i`. -/
theorem sum_div_card_le_ciSup (g : ι → ℝ) : (∑ i, g i) / Fintype.card ι ≤ ⨆ i, g i := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hcard]
  calc ∑ i, g i ≤ ∑ _i : ι, ⨆ i, g i :=
        Finset.sum_le_sum fun i _ => le_ciSup (Finite.bddAbove_range g) i
    _ = (⨆ i, g i) * Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- A finite supremum of integrable functions is integrable. -/
theorem integrable_ciSup_fin {g : ι → Ω → ℝ} (hg : ∀ i, Measurable (g i))
    (hint : ∀ i, Integrable (g i) P) : Integrable (fun ω => ⨆ i, g i ω) P := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (hint i).abs)
    (Measurable.iSup hg).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i => g i ω)
  rw [Real.norm_eq_abs, ← hi₀]
  exact Finset.single_le_sum (f := fun i => |g i ω|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ i₀)

end FiniteSup

/-! ### Partial sums of `1/j²` -/

/-- `Σ_{j=1}^n 1/j² ≤ π²/6`. -/
theorem sum_one_div_succ_sq_le (n : ℕ) :
    ∑ j : Fin n, (1 : ℝ) / (((j : ℕ) : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  have h : ∑ j : Fin n, (1 : ℝ) / (((j : ℕ) : ℝ) + 1) ^ 2 =
      ∑ m ∈ Finset.range (n + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ',
      Fin.sum_univ_eq_sum_range (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 2) n]
    simp
  rw [h]
  exact sum_le_hasSum _ (fun m _ => by positivity) hasSum_zeta_two

/-! ### The UCB acquisition function, information gain and regret -/

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] {n : ℕ}

/-- The upper confidence bound `U(x) = μ_A(x) + √β σ_A(x)` built from observations `v` at the
locations `A` (equation (33)). -/
def ucb (k : X → X → ℝ) (η : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → X) (v : ι → ℝ)
    (β : ℝ) (x : X) : ℝ :=
  postMean k A η v x + √β * √(postVar k A η x)

/-- The design follows the UCB rule (32): at every step `x j` maximises `U_j` over `X`, where
`U_j` is built from the data of the completed steps `S j`. -/
def IsUCBDesign (k : X → X → ℝ) (η : ℝ) (β : Fin n → ℝ) (S : Fin n → Finset (Fin n))
    (x : Fin n → Ω → X) (y : Fin n → Ω → ℝ) : Prop :=
  ∀ j ω x', ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) x' ≤
    ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) (x j ω)

/-- The maximum information gain `Ψ_n` of `n` evaluations (35), over all sequences of `n`
locations. -/
def maxInfoGain (k : X → X → ℝ) (η : ℝ) (n : ℕ) : ℝ := ⨆ a : Fin n → X, infoGain k a η

/-- `f(x*) = max_x f(x)`. -/
def fmax (f : X → Ω → ℝ) : Ω → ℝ := fun ω => ⨆ x, f x ω

/-- Bayes simple regret `BSR(n) = 𝔼[f(x*) − max_j f(x_j)]` (38). -/
def bayesSimpleRegret (f : X → Ω → ℝ) (x : Fin n → Ω → X) (P : Measure Ω) : ℝ :=
  ∫ ω, (fmax f ω - ⨆ j, f (x j ω) ω) ∂P

/-- Bayes cumulative regret `BCR(n) = Σ_j 𝔼[f(x*) − f(x_j)]` (39). -/
def bayesCumRegret (f : X → Ω → ℝ) (x : Fin n → Ω → X) (P : Measure Ω) : ℝ :=
  ∑ j, ∫ ω, (fmax f ω - f (x j ω) ω) ∂P

/-- The residual at a fixed point `x₀` given the data of step `j`: `f(x₀) − μ_{D_j}(x₀)`. -/
def adaptResidAt (k : X → X → ℝ) (η : ℝ) (f : X → Ω → ℝ) (S : Fin n → Finset (Fin n))
    (x : Fin n → Ω → X) (y : Fin n → Ω → ℝ) (j : Fin n) (x₀ : X) : Ω → ℝ :=
  fun ω => f x₀ ω - postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) x₀

omit mΩ [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem infoGain_le_maxInfoGain (k : X → X → ℝ) (η : ℝ) (a : Fin n → X) :
    infoGain k a η ≤ maxInfoGain k η n :=
  le_ciSup (f := fun a : Fin n → X => infoGain k a η) (Finite.bddAbove_range _) a

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- `BSR(n) ≤ BCR(n) / n`. -/
theorem bayesSimpleRegret_le_bayesCumRegret_div {f : X → Ω → ℝ} {x : Fin n → Ω → X}
    (hn : 0 < n) (hfm : Integrable (fmax f) P) (hfx : ∀ j, Integrable (fun ω => f (x j ω) ω) P)
    (hfxm : ∀ j, Measurable (fun ω => f (x j ω) ω)) :
    bayesSimpleRegret f x P ≤ bayesCumRegret f x P / n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ ω, fmax f ω - ⨆ j, f (x j ω) ω ≤ (∑ j, (fmax f ω - f (x j ω) ω)) / n := by
    intro ω
    have h := sum_div_card_le_ciSup fun j => f (x j ω) ω
    rw [Fintype.card_fin] at h
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hn'.ne']
    linarith
  calc bayesSimpleRegret f x P
      ≤ ∫ ω, (∑ j, (fmax f ω - f (x j ω) ω)) / n ∂P :=
        integral_mono (hfm.sub (integrable_ciSup_fin hfxm hfx))
          ((integrable_finsetSum _ fun j _ => hfm.sub (hfx j)).div_const _) hpt
    _ = bayesCumRegret f x P / n := by
        rw [integral_div, integral_finsetSum (f := fun j ω => fmax f ω - f (x j ω) ω) _
          fun j _ => hfm.sub (hfx j)]
        rfl

/-! ### Measurability and integrability of the adaptive posterior quantities -/

section Measurability

variable {k : X → X → ℝ} {η : ℝ} {x : Fin n → Ω → X} {y : Fin n → Ω → ℝ}
  (S : Fin n → Finset (Fin n))

theorem measurable_postMeanAt (hmeas : ∀ i, Measurable (x i) ∧ Measurable (y i)) (j : Fin n)
    (x₀ : X) :
    Measurable fun ω => postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) x₀ :=
  measurable_comp_fin (measurable_pi_iff.2 fun i : ↥(S j) => (hmeas i).1)
    (h := fun b => linPred (gram k b η) (crossVec k b x₀) fun i : ↥(S j) => y i)
    fun _ => measurable_linPred fun i => (hmeas i).2

theorem measurable_postVarAt (hx : ∀ i, Measurable (x i)) (j : Fin n) (x₀ : X) :
    Measurable fun ω => postVar k (fun i : ↥(S j) => x i ω) η x₀ :=
  measurable_comp_fin (measurable_pi_iff.2 fun i : ↥(S j) => hx i)
    (h := fun b _ => postVar k b η x₀) fun _ => measurable_const

theorem measurable_postVarAt_eval (hx : ∀ i, Measurable (x i)) (j : Fin n) :
    Measurable fun ω => postVar k (fun i : ↥(S j) => x i ω) η (x j ω) :=
  measurable_comp_fin ((measurable_pi_iff.2 fun i : ↥(S j) => hx i).prodMk (hx j))
    (h := fun p _ => postVar k p.1 η p.2) fun _ => measurable_const

theorem measurable_adaptResidAt {f : X → Ω → ℝ} (hf : ∀ v, Measurable (f v))
    (hmeas : ∀ i, Measurable (x i) ∧ Measurable (y i)) (j : Fin n) (x₀ : X) :
    Measurable (adaptResidAt k η f S x y j x₀) :=
  (hf x₀).sub (measurable_postMeanAt S hmeas j x₀)

/-- `√β σ_{D_j}(x_j)` is bounded, hence integrable, when `k(x, x) ≤ 1`. -/
theorem integrable_sqrt_postVar_eval [IsFiniteMeasure P] (hk : IsPSDKernel k) (hη : 0 < η)
    (hk1 : ∀ x, k x x ≤ 1) (hx : ∀ i, Measurable (x i)) (j : Fin n) (β : ℝ) :
    Integrable (fun ω => √β * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω))) P := by
  refine Integrable.of_bound
    ((measurable_postVarAt_eval S hx j).sqrt.const_mul (√β)).aestronglyMeasurable (√β)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ≤ 1 :=
    Real.sqrt_le_one.2 ((postVar_le_diag hk hη _).trans (hk1 _))
  calc √β * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ≤ √β * 1 :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = √β := mul_one _

end Measurability

/-! ### Conditional law of the residual at a fixed point given adaptive data -/

section FixedPoint

variable {f : X → Ω → ℝ} {ε : Fin n → Ω → ℝ} {S : Fin n → Finset (Fin n)}
  {ρ : (j : Fin n) → (↥(S j) → X) → (↥(S j) → ℝ) → X} {x : Fin n → Ω → X} {y : Fin n → Ω → ℝ}
  {k : X → X → ℝ} {η : ℝ}

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- Integrability of a design-dependent function of linear growth of the fixed-design
residual. -/
theorem integrable_comp_resid_fixed (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P)
    (hind : IndepFun (path f) (obsVec ε) P) (S : Fin n → Finset (Fin n)) (j : Fin n) (x₀ : X)
    {φ : (↥(S j) → X) → ℝ → ℝ} (hφ : ∀ b, Measurable (φ b)) (C : ℝ)
    (hC : ∀ b r, |φ b r| ≤ C * (1 + |r|)) (a : Fin n → X) :
    Integrable (fun ω => φ (fun i : ↥(S j) => a i)
      (resid (f x₀) (gram k (fun i : ↥(S j) => a i) η) (crossVec k (fun i : ↥(S j) => a i) x₀)
        (fun i : ↥(S j) => noisyObs f a ε i) ω)) P := by
  have hP := hf.isProbabilityMeasure
  have hpair := hf.isCenteredGaussianPair (hε.restrict (S j)) (indepFun_path_restrict hind (S j))
    (fun i : ↥(S j) => a i) x₀
  have hres : Integrable (resid (f x₀) (gram k (fun i : ↥(S j) => a i) η)
      (crossVec k (fun i : ↥(S j) => a i) x₀) (fun i : ↥(S j) => noisyObs f a ε i)) P :=
    hpair.hasGaussianLaw_resid.integrable
  refine Integrable.mono' (((integrable_const (1 : ℝ)).add hres.abs).const_mul C)
    ((hφ _).comp hpair.measurable_resid).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact hC _ _

namespace IsAdaptiveDesign

/-- Integrability of a design-dependent function of linear growth of the residual at a fixed
point given the adaptive data. -/
theorem integrable_comp_adaptResidAt (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P)
    (hind : IndepFun (path f) (obsVec ε) P) (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n)
    (x₀ : X) {φ : (↥(S j) → X) → ℝ → ℝ} (hφ : ∀ b, Measurable (φ b)) (C : ℝ)
    (hC : ∀ b r, |φ b r| ≤ C * (1 + |r|)) :
    Integrable (fun ω => φ (fun i : ↥(S j) => x i ω) (adaptResidAt k η f S x y j x₀ ω)) P := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy hf.meas hε.meas
  have hF := integrable_comp_resid_fixed hf hε hind S j x₀ hφ C hC
  have hFad_meas : Measurable fun ω =>
      φ (fun i : ↥(S j) => x i ω) (adaptResidAt k η f S x y j x₀ ω) :=
    measurable_comp_fin (measurable_pi_iff.2 fun i : ↥(S j) => (hmeas i).1)
      (h := fun b ω => φ b (adaptResidAt k η f S x y j x₀ ω))
      fun b => (hφ b).comp (measurable_adaptResidAt S hf.meas hmeas j x₀)
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun a _ => (hF a).abs)
    hFad_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have h2 : (fun i : ↥(S j) => y i ω) =
      fun i : ↥(S j) => noisyObs f (fun i => x i ω) ε i ω :=
    funext fun i => by rw [hd.y_eq]; rfl
  have heq : φ (fun i : ↥(S j) => x i ω) (adaptResidAt k η f S x y j x₀ ω) =
      φ (fun i : ↥(S j) => (fun i => x i ω) i)
        (resid (f x₀) (gram k (fun i : ↥(S j) => (fun i => x i ω) i) η)
          (crossVec k (fun i : ↥(S j) => (fun i => x i ω) i) x₀)
          (fun i : ↥(S j) => noisyObs f (fun i => x i ω) ε i) ω) := by
    simp only [adaptResidAt]
    rw [h2]
    rfl
  rw [Real.norm_eq_abs, heq]
  exact Finset.single_le_sum (f := fun a => |φ (fun i : ↥(S j) => a i)
    (resid (f x₀) (gram k (fun i : ↥(S j) => a i) η) (crossVec k (fun i : ↥(S j) => a i) x₀)
      (fun i : ↥(S j) => noisyObs f a ε i) ω)|)
    (fun a _ => abs_nonneg _) (Finset.mem_univ fun i => x i ω)

/-- **Conditional law of the residual at a fixed point.**  For a fixed `x₀` and a
design-dependent measurable `φ b : ℝ → ℝ` of linear growth,
`𝔼[φ(x_{S j})(f(x₀) − μ_{D_j}(x₀)) | σ(y_{S j})] = ∫ φ(x_{S j}) d𝒩(0, σ²_{D_j}(x₀))` a.s. -/
theorem condExp_comp_adaptResidAt (hk : IsPSDKernel k) (hη : 0 < η) (hf : IsCenteredGP f k P)
    (hε : IsWhiteNoise ε η P) (hind : IndepFun (path f) (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n) (x₀ : X) {φ : (↥(S j) → X) → ℝ → ℝ}
    (hφ : ∀ b, Measurable (φ b)) (C : ℝ) (hC : ∀ b r, |φ b r| ≤ C * (1 + |r|)) :
    P[fun ω => φ (fun i : ↥(S j) => x i ω) (adaptResidAt k η f S x y j x₀ ω) |
        obsSigma fun i : ↥(S j) => y i] =ᵐ[P]
      fun ω => ∫ r, φ (fun i : ↥(S j) => x i ω) r
        ∂(gaussianReal 0 (postVar k (fun i : ↥(S j) => x i ω) η x₀).toNNReal) := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy hf.meas hε.meas
  refine condExp_ae_eq_of_cover (α := Fin n → X) (E := designEvent x j)
    (m' := fun a => obsSigma fun i : ↥(S j) => noisyObs f a ε i)
    (F := fun a ω => φ (fun i : ↥(S j) => a i)
      (resid (f x₀) (gram k (fun i : ↥(S j) => a i) η) (crossVec k (fun i : ↥(S j) => a i) x₀)
        (fun i : ↥(S j) => noisyObs f a ε i) ω))
    (Ψ := fun a _ => ∫ r, φ (fun i : ↥(S j) => a i) r
      ∂(gaussianReal 0 (postVar k (fun i : ↥(S j) => a i) η x₀).toNNReal))
    (obsSigma_le fun i => (hmeas i).2)
    (fun a => obsSigma_le fun i => (hf.meas _).add (hε.meas _))
    (fun ω => ⟨fun i => x i ω, fun _ _ => rfl⟩)
    (fun a => hd.measurableSet_designEvent j a)
    (fun a t => measurableSet_inter_comap_iff (hd.measurableSet_designEvent j a)
      (hd.measurableSet_designEvent_fixed j a) (fun ω hω => hd.obsVec_eq_of_mem hω) t)
    (hd.integrable_comp_adaptResidAt hf hε hind j x₀ hφ C hC)
    (integrable_comp_resid_fixed hf hε hind S j x₀ hφ C hC)
    ?_ ?_ ?_
  · intro a ω hω
    have h1 : (fun i : ↥(S j) => x i ω) = fun i : ↥(S j) => a i :=
      funext fun i => hω i (hd.lt_of_mem j i i.property).le
    have h2 : (fun i : ↥(S j) => y i ω) = fun i : ↥(S j) => noisyObs f a ε i ω :=
      funext fun i => hd.y_eq_of_mem hω (hd.lt_of_mem j i i.property).le
    change φ (fun i : ↥(S j) => x i ω)
      (f x₀ ω - postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) x₀) = _
    rw [h1, h2]
    rfl
  · intro a ω hω
    have h1 : (fun i : ↥(S j) => x i ω) = fun i : ↥(S j) => a i :=
      funext fun i => hω i (hd.lt_of_mem j i i.property).le
    change (∫ r, φ (fun i : ↥(S j) => x i ω) r
      ∂(gaussianReal 0 (postVar k (fun i : ↥(S j) => x i ω) η x₀).toNNReal)) = _
    rw [h1]
  · intro a
    exact hf.condExp_comp_resid hk hη (hε.restrict (S j)) (indepFun_path_restrict hind (S j))
      (fun i : ↥(S j) => a i) x₀ (hφ _)

/-! ### The `A₂` terms: Gaussian tail bound at a fixed point -/

/-- **Lemma 13 at a fixed point under adaptive data.**  For `k(x, x) ≤ 1` and `β ≥ 0`,
`𝔼[(f(x₀) − U_j(x₀))₊] ≤ e^{−β/2} / √(2π)`, and the integrand is integrable. -/
theorem integral_posPart_ucb_le (hk : IsPSDKernel k) (hη : 0 < η) (hk1 : ∀ x, k x x ≤ 1)
    (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P) (hind : IndepFun (path f) (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n) (x₀ : X) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun ω => max (f x₀ ω -
      ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β x₀) 0) P ∧
    ∫ ω, max (f x₀ ω - ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β x₀) 0 ∂P
      ≤ Real.exp (-β / 2) / √(2 * Real.pi) := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy hf.meas hε.meas
  have hφ : ∀ b : ↥(S j) → X,
      Measurable fun r : ℝ => max (r - √β * √(postVar k b η x₀)) 0 :=
    fun b => (measurable_id.sub_const _).max measurable_const
  have hC : ∀ (b : ↥(S j) → X) (r : ℝ),
      |max (r - √β * √(postVar k b η x₀)) 0| ≤ 1 * (1 + |r|) := by
    intro b r
    have h0 : 0 ≤ √β * √(postVar k b η x₀) := by positivity
    rw [one_mul, abs_le]
    constructor
    · linarith [le_max_right (r - √β * √(postVar k b η x₀)) 0, abs_nonneg r]
    · refine max_le ?_ (by positivity)
      linarith [le_abs_self r]
  have hfun : (fun ω => max (f x₀ ω -
      ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β x₀) 0) =
      fun ω => (fun (b : ↥(S j) → X) (r : ℝ) => max (r - √β * √(postVar k b η x₀)) 0)
        (fun i : ↥(S j) => x i ω) (adaptResidAt k η f S x y j x₀ ω) := by
    funext ω
    simp only [ucb, adaptResidAt, sub_add_eq_sub_sub]
  have hm : obsSigma (fun i : ↥(S j) => y i) ≤ mΩ := obsSigma_le fun i => (hmeas i).2
  have hae := hd.condExp_comp_adaptResidAt hk hη hf hε hind j x₀ hφ 1 hC
  have hbound : ∀ ω, (∫ r, (fun (b : ↥(S j) → X) (r : ℝ) =>
      max (r - √β * √(postVar k b η x₀)) 0) (fun i : ↥(S j) => x i ω) r
        ∂(gaussianReal 0 (postVar k (fun i : ↥(S j) => x i ω) η x₀).toNNReal)) ≤
      Real.exp (-β / 2) / √(2 * Real.pi) := by
    intro ω
    have hv0 : 0 ≤ postVar k (fun i : ↥(S j) => x i ω) η x₀ := postVar_nonneg hk hη x₀
    have hv1 : postVar k (fun i : ↥(S j) => x i ω) η x₀ ≤ 1 :=
      (postVar_le_diag hk hη x₀).trans (hk1 x₀)
    have h := integral_posPart_sub_sqrt_mul_gaussianReal_le
      (postVar k (fun i : ↥(S j) => x i ω) η x₀).toNNReal hβ
    rw [Real.coe_toNNReal _ hv0] at h
    refine h.trans ?_
    have hs : √(postVar k (fun i : ↥(S j) => x i ω) η x₀) ≤ 1 := Real.sqrt_le_one.2 hv1
    calc √(postVar k (fun i : ↥(S j) => x i ω) η x₀) * Real.exp (-β / 2) / √(2 * Real.pi)
        ≤ 1 * Real.exp (-β / 2) / √(2 * Real.pi) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
            (Real.sqrt_nonneg _)
      _ = Real.exp (-β / 2) / √(2 * Real.pi) := by rw [one_mul]
  rw [hfun]
  refine ⟨hd.integrable_comp_adaptResidAt hf hε hind j x₀ hφ 1 hC, ?_⟩
  calc ∫ ω, (fun (b : ↥(S j) → X) (r : ℝ) => max (r - √β * √(postVar k b η x₀)) 0)
        (fun i : ↥(S j) => x i ω) (adaptResidAt k η f S x y j x₀ ω) ∂P
      = ∫ ω, (P[fun ω => (fun (b : ↥(S j) → X) (r : ℝ) => max (r - √β * √(postVar k b η x₀)) 0)
          (fun i : ↥(S j) => x i ω) (adaptResidAt k η f S x y j x₀ ω) |
            obsSigma fun i : ↥(S j) => y i]) ω ∂P := (integral_condExp hm).symm
    _ ≤ ∫ _, Real.exp (-β / 2) / √(2 * Real.pi) ∂P := by
        refine integral_mono_ae integrable_condExp (integrable_const _) ?_
        filter_upwards [hae] with ω hω
        rw [hω]
        exact hbound ω
    _ = Real.exp (-β / 2) / √(2 * Real.pi) := by simp

/-! ### The `A₃` terms: tower property -/

/-- `μ_{D_j}(x_j)` is integrable. -/
theorem integrable_postMean_eval (hk : IsPSDKernel k) (hη : 0 < η) (hf : IsCenteredGP f k P)
    (hε : IsWhiteNoise ε η P) (hind : IndepFun (path f) (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n) :
    Integrable (fun ω =>
      postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) (x j ω)) P :=
  integrable_condExp.congr (hd.condExp_eval_eq_postMean hk hη hf hε hind j)

/-- `U_j(x_j)` is integrable. -/
theorem integrable_ucb_eval (hk : IsPSDKernel k) (hη : 0 < η) (hk1 : ∀ x, k x x ≤ 1)
    (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P) (hind : IndepFun (path f) (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n) (β : ℝ) :
    Integrable (fun ω =>
      ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β (x j ω)) P := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy hf.meas hε.meas
  exact (hd.integrable_postMean_eval hk hη hf hε hind j).add
    (integrable_sqrt_postVar_eval (P := P) S hk hη hk1 (fun i => (hmeas i).1) j β)

/-- **Tower property (47)–(48)**: `𝔼[U_j(x_j) − f(x_j)] = 𝔼[√β σ_{D_j}(x_j)]`. -/
theorem integral_ucb_eval_sub_eval (hk : IsPSDKernel k) (hη : 0 < η) (hk1 : ∀ x, k x x ≤ 1)
    (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P) (hind : IndepFun (path f) (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n) (β : ℝ) :
    ∫ ω, (ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β (x j ω) -
        f (x j ω) ω) ∂P
      = ∫ ω, √β * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ∂P := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy hf.meas hε.meas
  have hm : obsSigma (fun i : ↥(S j) => y i) ≤ mΩ := obsSigma_le fun i => (hmeas i).2
  have hfx : Integrable (fun ω => f (x j ω) ω) P := integrable_comp_fin (hmeas j).1 hf.integrable
  have hpm_ae := hd.condExp_eval_eq_postMean hk hη hf hε hind j
  have hpm := hd.integrable_postMean_eval hk hη hf hε hind j
  have hσ := integrable_sqrt_postVar_eval (P := P) S hk hη hk1 (fun i => (hmeas i).1) j β
  have hint : ∫ ω, postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) (x j ω) ∂P
      = ∫ ω, f (x j ω) ω ∂P :=
    (integral_congr_ae hpm_ae).symm.trans (integral_condExp hm)
  have hfun : (fun ω => ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) β (x j ω) -
      f (x j ω) ω) =
      fun ω => √β * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) +
        (postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) (x j ω) -
          f (x j ω) ω) := by
    funext ω
    simp only [ucb]
    ring
  have hpf : Integrable (fun ω =>
      postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) (x j ω) -
        f (x j ω) ω) P :=
    hpm.sub hfx
  rw [hfun, integral_add hσ hpf, integral_sub hpm hfx, hint, sub_self, add_zero]

end IsAdaptiveDesign

end FixedPoint

/-! ### The `A₃` chain (49)–(52), pointwise in the realised design -/

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- **Steps (49)–(52)**: for a realised design `a` and a schedule with at most `q − 1` pending
evaluations, `Σ_j √β_j σ_{D_j}(a_j) ≤ √B √ξ_q √n √(2 Ψ_n / log(1 + η⁻²))`. -/
theorem sum_sqrt_mul_sqrt_postVar_le {k : X → X → ℝ} {η : ℝ} (hk : IsPSDKernel k) (hη : 0 < η)
    (hk1 : ∀ x, k x x ≤ 1) {q : ℕ} {ξ : ℝ} (hξ0 : 0 < ξ) (hξ : IsInfoGainBound k η q ξ)
    {S : Fin n → Finset (Fin n)} (hS : ∀ j, ∀ i ∈ S j, i < j)
    (hq : ∀ j, (Finset.Iio j \ S j).card < q) (a : Fin n → X) {β : Fin n → ℝ} {B : ℝ}
    (hB : ∀ j, β j ≤ B) :
    ∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => a i) η (a j)) ≤
      √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n) := by
  have hL : 0 < Real.log (1 + (η ^ 2)⁻¹) :=
    Real.log_pos (by have := inv_pos.2 (pow_pos hη 2); linarith)
  have hnn : ∀ j, 0 ≤ seqPostVar k η a j := fun j => postVar_nonneg hk hη _
  have h1 : ∀ j, √(β j) * √(postVar k (fun i : ↥(S j) => a i) η (a j)) ≤
      √B * √ξ * √(seqPostVar k η a j) := by
    intro j
    have hsub : postVar k (fun i : ↥(S j) => a i) η (a j) ≤
        ξ * postVar k (fun i : ↥(Finset.Iio j) => a i) η (a j) :=
      postVar_subset_le_mul hk hη hξ0 hξ (fun i hi => Finset.mem_Iio.2 (hS j i hi)) (hq j) a (a j)
    rw [← seqPostVar_eq_postVar_Iio] at hsub
    calc √(β j) * √(postVar k (fun i : ↥(S j) => a i) η (a j))
        ≤ √B * √(ξ * seqPostVar k η a j) :=
          mul_le_mul (Real.sqrt_le_sqrt (hB j)) (Real.sqrt_le_sqrt hsub) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = √B * √ξ * √(seqPostVar k η a j) := by rw [Real.sqrt_mul hξ0.le, mul_assoc]
  have h2 : ∑ j, √(seqPostVar k η a j) ≤ √n * √(∑ j, seqPostVar k η a j) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    refine (Real.le_sqrt (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
      (mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun j _ => hnn j))).2 ?_
    calc (∑ j, √(seqPostVar k η a j)) ^ 2
        ≤ (Finset.univ : Finset (Fin n)).card * ∑ j, √(seqPostVar k η a j) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = n * ∑ j, seqPostVar k η a j := by
          rw [Finset.card_univ, Fintype.card_fin]
          congr 1
          exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hnn j)
  have h3 : ∑ j, seqPostVar k η a j ≤ 2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n :=
    (sum_seqPostVar_le_infoGain hk hη hk1 a).trans
      (mul_le_mul_of_nonneg_left (infoGain_le_maxInfoGain k η a) (div_pos two_pos hL).le)
  calc ∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => a i) η (a j))
      ≤ ∑ j, √B * √ξ * √(seqPostVar k η a j) := Finset.sum_le_sum fun j _ => h1 j
    _ = √B * √ξ * ∑ j, √(seqPostVar k η a j) := by rw [Finset.mul_sum]
    _ ≤ √B * √ξ * (√n * √(∑ j, seqPostVar k η a j)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ √B * √ξ * (√n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _))
          (by positivity)
    _ = √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n) := by ring

/-! ### Theorem 2 on a finite search space -/

namespace IsAdaptiveDesign

variable {f : X → Ω → ℝ} {ε : Fin n → Ω → ℝ} {S : Fin n → Finset (Fin n)}
  {ρ : (j : Fin n) → (↥(S j) → X) → (↥(S j) → ℝ) → X} {x : Fin n → Ω → X} {y : Fin n → Ω → ℝ}
  {k : X → X → ℝ} {η : ℝ}

/-- **Bayes cumulative regret of asynchronous UCB (53)** on a finite search space. -/
theorem bayesCumRegret_le_ucb [Nonempty X] (hk : IsPSDKernel k) (hη : 0 < η)
    (hk1 : ∀ x, k x x ≤ 1) (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P)
    (hind : IndepFun (path f) (obsVec ε) P) (hd : IsAdaptiveDesign f ε S ρ x y)
    {β : Fin n → ℝ}
    (hβ : ∀ j : Fin n, 2 * Real.log ((((j : ℕ) : ℝ) + 1) ^ 2 * Fintype.card X) ≤ β j)
    {B : ℝ} (hB : ∀ j, β j ≤ B) (hucb : IsUCBDesign k η β S x y)
    {q : ℕ} (hq : ∀ j, (Finset.Iio j \ S j).card < q) {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ : IsInfoGainBound k η q ξ) :
    bayesCumRegret f x P ≤ Real.pi ^ 2 / (6 * √(2 * Real.pi)) +
      √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n) := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy hf.meas hε.meas
  have hcard : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hβ0 : ∀ j, 0 ≤ β j := by
    intro j
    refine le_trans (mul_nonneg two_pos.le (Real.log_nonneg ?_)) (hβ j)
    have h1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ j)]
    rw [pow_two]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h1) hcard
  have hfm : Integrable (fmax f) P := integrable_ciSup_fin hf.meas hf.integrable
  have hfx : ∀ j, Integrable (fun ω => f (x j ω) ω) P := fun j =>
    integrable_comp_fin (hmeas j).1 hf.integrable
  have hA2 := fun j x₀ => hd.integral_posPart_ucb_le hk hη hk1 hf hε hind j x₀ (hβ0 j)
  have hU : ∀ j, Integrable (fun ω =>
      ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) (x j ω)) P :=
    fun j => hd.integrable_ucb_eval hk hη hk1 hf hε hind j (β j)
  have hσ : ∀ j, Integrable
      (fun ω => √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω))) P :=
    fun j => integrable_sqrt_postVar_eval (P := P) S hk hη hk1 (fun i => (hmeas i).1) j (β j)
  -- per-step decomposition (40)–(46)
  have hstep : ∀ j, ∫ ω, (fmax f ω - f (x j ω) ω) ∂P ≤
      ∑ x₀, ∫ ω, max (f x₀ ω -
        ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) x₀) 0 ∂P +
      ∫ ω, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ∂P := by
    intro j
    have hsum : Integrable (fun ω => ∑ x₀, max (f x₀ ω -
        ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) x₀) 0) P :=
      integrable_finsetSum _ fun x₀ _ => (hA2 j x₀).1
    have hUf : Integrable (fun ω =>
        ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) (x j ω) -
          f (x j ω) ω) P :=
      (hU j).sub (hfx j)
    rw [← hd.integral_ucb_eval_sub_eval hk hη hk1 hf hε hind j (β j),
      ← integral_finsetSum (f := fun x₀ ω => max (f x₀ ω -
        ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) x₀) 0) _
        fun x₀ _ => (hA2 j x₀).1,
      ← integral_add hsum hUf]
    refine integral_mono (hfm.sub (hfx j)) (hsum.add hUf) fun ω => ?_
    exact ciSup_sub_le_sum_posPart_add (fun x' => f x' ω)
      (ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j)) (hucb j ω)
  -- the `A₂` terms (43)–(44)
  have hA2sum : ∀ j, ∑ _x₀ : X, Real.exp (-(β j) / 2) / √(2 * Real.pi) ≤
      1 / (((j : ℕ) : ℝ) + 1) ^ 2 / √(2 * Real.pi) := by
    intro j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (((j : ℕ) : ℝ) + 1) ^ 2 * Fintype.card X := by positivity
    have hexp : Real.exp (-(β j) / 2) ≤ 1 / ((((j : ℕ) : ℝ) + 1) ^ 2 * Fintype.card X) := by
      rw [one_div, ← Real.exp_log (inv_pos.2 hpos), Real.log_inv]
      exact Real.exp_le_exp.2 (by linarith [hβ j])
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc (Fintype.card X : ℝ) * Real.exp (-(β j) / 2)
        ≤ Fintype.card X * (1 / ((((j : ℕ) : ℝ) + 1) ^ 2 * Fintype.card X)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / (((j : ℕ) : ℝ) + 1) ^ 2 := by
          have : (Fintype.card X : ℝ) ≠ 0 := by positivity
          field_simp
  -- the `A₃` terms (47)–(52)
  have hA3 : ∫ ω, (∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω))) ∂P ≤
      √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n) := by
    have hpt : ∀ ω, ∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ≤
        √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n) := fun ω =>
      sum_sqrt_mul_sqrt_postVar_le hk hη hk1 hξ0 hξ hd.lt_of_mem hq (fun i => x i ω) hB
    calc ∫ ω, (∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω))) ∂P
        ≤ ∫ _, √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n) ∂P :=
          integral_mono (integrable_finsetSum _ fun j _ => hσ j) (integrable_const _) hpt
      _ = √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n) := by simp
  calc bayesCumRegret f x P
      = ∑ j, ∫ ω, (fmax f ω - f (x j ω) ω) ∂P := rfl
    _ ≤ ∑ j, (∑ x₀, ∫ ω, max (f x₀ ω -
          ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) x₀) 0 ∂P +
        ∫ ω, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ∂P) :=
        Finset.sum_le_sum fun j _ => hstep j
    _ = ∑ j, ∑ x₀, ∫ ω, max (f x₀ ω -
          ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) x₀) 0 ∂P +
        ∫ ω, (∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω))) ∂P := by
        rw [Finset.sum_add_distrib, integral_finsetSum _ fun j _ => hσ j]
    _ ≤ ∑ j : Fin n, 1 / (((j : ℕ) : ℝ) + 1) ^ 2 / √(2 * Real.pi) +
        √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n) :=
        add_le_add (Finset.sum_le_sum fun j _ =>
          (Finset.sum_le_sum fun x₀ _ => (hA2 j x₀).2).trans (hA2sum j)) hA3
    _ ≤ Real.pi ^ 2 / (6 * √(2 * Real.pi)) +
        √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n) := by
        refine add_le_add ?_ le_rfl
        rw [← Finset.sum_div, ← div_div]
        exact div_le_div_of_nonneg_right (sum_one_div_succ_sq_le n) (by positivity)

/-- **Theorem 2 (Bound on `BSR(n)` for asynchronous UCB) on a finite search space.**
Let `f ~ GP(0, k)` with `k(x, x) ≤ 1` be observed through independent `𝒩(0, η²)` noise, and let
`x` be an adaptive design with completion schedule `S` such that at every step at most `q − 1`
evaluations are pending and `x_j` maximises `U_j = μ_{D_j} + √β_j σ_{D_j}`.  If
`β_j ≥ 2 log(j² |X|)`, `β_j ≤ B` and `ξ_q` satisfies (34), then the Bayes simple regret after
`n` steps satisfies

  `BSR(n) ≤ π² / (6 √(2π) n) + √(2 ξ_q B Ψ_n / (n log(1 + η⁻²)))`. -/
theorem bayesSimpleRegret_le_ucb [Nonempty X] (hk : IsPSDKernel k) (hη : 0 < η)
    (hk1 : ∀ x, k x x ≤ 1) (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P)
    (hind : IndepFun (path f) (obsVec ε) P) (hd : IsAdaptiveDesign f ε S ρ x y) (hn : 0 < n)
    {β : Fin n → ℝ}
    (hβ : ∀ j : Fin n, 2 * Real.log ((((j : ℕ) : ℝ) + 1) ^ 2 * Fintype.card X) ≤ β j)
    {B : ℝ} (hB : ∀ j, β j ≤ B) (hucb : IsUCBDesign k η β S x y)
    {q : ℕ} (hq : ∀ j, (Finset.Iio j \ S j).card < q) {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ : IsInfoGainBound k η q ξ) :
    bayesSimpleRegret f x P ≤ Real.pi ^ 2 / (6 * √(2 * Real.pi) * n) +
      √(2 * ξ * B * maxInfoGain k η n / (n * Real.log (1 + (η ^ 2)⁻¹))) := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy hf.meas hε.meas
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log (1 + (η ^ 2)⁻¹) :=
    Real.log_pos (by have := inv_pos.2 (pow_pos hη 2); linarith)
  have hcard : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hB0 : 0 ≤ B := by
    refine le_trans (le_trans (mul_nonneg two_pos.le (Real.log_nonneg ?_)) (hβ ⟨0, hn⟩))
      (hB ⟨0, hn⟩)
    have h0 : ((((⟨0, hn⟩ : Fin n) : ℕ) : ℝ) + 1) ^ 2 * Fintype.card X = Fintype.card X := by
      simp
    rw [h0]
    exact hcard
  have hfm : Integrable (fmax f) P := integrable_ciSup_fin hf.meas hf.integrable
  have hfx : ∀ j, Integrable (fun ω => f (x j ω) ω) P := fun j =>
    integrable_comp_fin (hmeas j).1 hf.integrable
  have hfxm : ∀ j, Measurable (fun ω => f (x j ω) ω) := fun j =>
    measurable_comp_fin (hmeas j).1 hf.meas
  have hBCR := hd.bayesCumRegret_le_ucb hk hη hk1 hf hε hind hβ hB hucb hq hξ0 hξ
  refine (bayesSimpleRegret_le_bayesCumRegret_div hn hfm hfx hfxm).trans ?_
  calc bayesCumRegret f x P / n
      ≤ (Real.pi ^ 2 / (6 * √(2 * Real.pi)) +
          √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n)) / n :=
        div_le_div_of_nonneg_right hBCR hn'.le
    _ = Real.pi ^ 2 / (6 * √(2 * Real.pi) * n) +
        √(2 * ξ * B * maxInfoGain k η n / (n * Real.log (1 + (η ^ 2)⁻¹))) := by
        rw [add_div, div_div]
        congr 1
        have hQ : 2 * ξ * B * maxInfoGain k η n / (n * Real.log (1 + (η ^ 2)⁻¹)) =
            B * ξ * n * (2 / Real.log (1 + (η ^ 2)⁻¹) * maxInfoGain k η n) / (n : ℝ) ^ 2 := by
          field_simp
        rw [hQ, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn'.le, ← Real.sqrt_mul hB0,
          ← Real.sqrt_mul (mul_nonneg hB0 hξ0.le),
          ← Real.sqrt_mul (mul_nonneg (mul_nonneg hB0 hξ0.le) hn'.le)]

end IsAdaptiveDesign

end GP

end
