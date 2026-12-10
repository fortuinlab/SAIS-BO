import AsyncBO.GP.Design

/-!
# Theorem 2 on a general search space (rung 6)

The regret chain of `Regret.lean` without finiteness of the search space.  The finite maximum
over `X` is replaced by a sequence of finite grids `ν_j ⊆ X` (Kandasamy et al., Lemma 12):

* `A₁`: `𝔼[f(x*) − max_{v ∈ ν_j} f(v)] ≤ 1 / (2 j²)` is taken as a hypothesis on the grids
  (`hgrid`); it is discharged on the unit cube in `Cube.lean`;
* `A₂`: `Σ_{v ∈ ν_j} 𝔼[(f(v) − U_j(v))₊] ≤ |ν_j| e^{−β_j/2} / √(2π) ≤ 1 / (j² √(2π))` for
  `β_j ≥ 2 log(j² |ν_j|)`, from `integral_posPart_ucb_le'`;
* `A₃`: `𝔼[U_j(x_j) − f(x_j)] = 𝔼[√β_j σ_{D_j}(x_j)]`, summed by (49)–(52).

Integrability of the sample paths is provided by an integrable envelope `G` with
`|f(x, ω)| ≤ G(ω)`; the maximum `f(x*) = sup_x f(x)` is assumed measurable.  The maximum
information gain is any upper bound `Ψ` of the information gains of `n` evaluations.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

namespace GP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- `max_i g i − g₀ ≤ Σ_i (g i − U i)₊ + (U₀ − g₀)` whenever `U ≤ U₀` on the index set. -/
theorem ciSup_sub_le_sum_posPart_add' {ι : Type*} [Fintype ι] [Nonempty ι] (g U : ι → ℝ)
    {g₀ U₀ : ℝ} (hU : ∀ i, U i ≤ U₀) :
    (⨆ i, g i) - g₀ ≤ ∑ i, max (g i - U i) 0 + (U₀ - g₀) := by
  have h : (⨆ i, g i) ≤ ∑ i, max (g i - U i) 0 + U₀ := by
    refine ciSup_le fun i => ?_
    have h1 : g i - U i ≤ max (g i - U i) 0 := le_max_left _ _
    have h2 : max (g i - U i) 0 ≤ ∑ i, max (g i - U i) 0 :=
      Finset.single_le_sum (f := fun i => max (g i - U i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_univ i)
    linarith [hU i]
  linarith

/-- `Σ_{j=1}^n 1/(2 j²) ≤ π²/12`. -/
theorem sum_one_div_two_mul_succ_sq_le (n : ℕ) :
    ∑ j : Fin n, (1 : ℝ) / (2 * (((j : ℕ) : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 12 := by
  have h : ∑ j : Fin n, (1 : ℝ) / (2 * (((j : ℕ) : ℝ) + 1) ^ 2) =
      (∑ j : Fin n, (1 : ℝ) / (((j : ℕ) : ℝ) + 1) ^ 2) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [div_div, mul_comm]
  rw [h]
  calc (∑ j : Fin n, (1 : ℝ) / (((j : ℕ) : ℝ) + 1) ^ 2) / 2 ≤ Real.pi ^ 2 / 6 / 2 :=
        div_le_div_of_nonneg_right (sum_one_div_succ_sq_le n) two_pos.le
    _ = Real.pi ^ 2 / 12 := by ring

variable {X : Type} [MeasurableSpace X] {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

omit mΩ [MeasurableSpace X] in
/-- When the information gains of `n` evaluations are bounded, the maximum information gain
`Ψ_n` bounds each of them. -/
theorem infoGain_le_maxInfoGain_of_bddAbove {k : X → X → ℝ} {η : ℝ}
    (h : BddAbove (Set.range fun a : Fin n → X => infoGain k a η)) (a : Fin n → X) :
    infoGain k a η ≤ maxInfoGain k η n :=
  le_ciSup (f := fun a : Fin n → X => infoGain k a η) h a

omit mΩ [MeasurableSpace X] in
/-- **Steps (49)–(52)** on a general search space: for a realised design `a`, a schedule with at
most `q − 1` pending evaluations and any bound `Ψ` on the information gains,
`Σ_j √β_j σ_{D_j}(a_j) ≤ √B √ξ_q √n √(2 Ψ / log(1 + η⁻²))`. -/
theorem sum_sqrt_mul_sqrt_postVar_le' {k : X → X → ℝ} {η : ℝ} (hk : IsPSDKernel k) (hη : 0 < η)
    (hk1 : ∀ x, k x x ≤ 1) {q : ℕ} {ξ : ℝ} (hξ0 : 0 < ξ) (hξ : IsInfoGainBound k η q ξ)
    {S : Fin n → Finset (Fin n)} (hS : ∀ j, ∀ i ∈ S j, i < j)
    (hq : ∀ j, (Finset.Iio j \ S j).card < q) (a : Fin n → X) {β : Fin n → ℝ} {B : ℝ}
    (hB : ∀ j, β j ≤ B) {Ψ : ℝ} (hΨ : ∀ a : Fin n → X, infoGain k a η ≤ Ψ) :
    ∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => a i) η (a j)) ≤
      √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ) := by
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
  have h3 : ∑ j, seqPostVar k η a j ≤ 2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ :=
    (sum_seqPostVar_le_infoGain hk hη hk1 a).trans
      (mul_le_mul_of_nonneg_left (hΨ a) (div_pos two_pos hL).le)
  calc ∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => a i) η (a j))
      ≤ ∑ j, √B * √ξ * √(seqPostVar k η a j) := Finset.sum_le_sum fun j _ => h1 j
    _ = √B * √ξ * ∑ j, √(seqPostVar k η a j) := by rw [Finset.mul_sum]
    _ ≤ √B * √ξ * (√n * √(∑ j, seqPostVar k η a j)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ √B * √ξ * (√n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _))
          (by positivity)
    _ = √B * √ξ * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ) := by ring

/-! ### Theorem 2 on a general search space -/

namespace IsAdaptiveDesign

variable {f : X → Ω → ℝ} {ε : Fin n → Ω → ℝ} {S : Fin n → Finset (Fin n)}
  {ρ : (j : Fin n) → (↥(S j) → X) → (↥(S j) → ℝ) → X} {x : Fin n → Ω → X} {y : Fin n → Ω → ℝ}
  {ξ : Ω → Γ} {F : X → Γ → ℝ} {k : X → X → ℝ} {η : ℝ}

/-- **Bayes cumulative regret of asynchronous UCB (53)** on a general search space with grids
`ν_j`: if `𝔼[f(x*) − max_{ν_j} f] ≤ 1/(2 j²)`, `β_j ≥ 2 log(j² |ν_j|)`, `β_j ≤ B`, at most
`q − 1` evaluations are pending, and `Ψ` bounds the information gain of `n` evaluations, then

  `BCR(n) ≤ π²/12 + π²/(6 √(2π)) + √(B ξ_q n · 2 Ψ / log(1 + η⁻²))`. -/
theorem bayesCumRegret_le_ucb' [Nonempty X] (hk : IsPSDKernel k) (hη : 0 < η)
    (hk1 : ∀ x, k x x ≤ 1) (hkm : Measurable fun p : X × X => k p.1 p.2) (hr : IsRepr f ξ F)
    (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P) (hind : IndepFun ξ (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2)
    {G : Ω → ℝ} (hG : Integrable G P) (hGb : ∀ x ω, |f x ω| ≤ G ω)
    (hfmm : Measurable (fmax f)) {ν : Fin n → Finset X} (hν : ∀ j, (ν j).Nonempty)
    (hgrid : ∀ j : Fin n, ∫ ω, (fmax f ω - ⨆ v : ↥(ν j), f v ω) ∂P ≤
      1 / (2 * (((j : ℕ) : ℝ) + 1) ^ 2))
    {β : Fin n → ℝ} (hβ : ∀ j : Fin n, 2 * Real.log ((((j : ℕ) : ℝ) + 1) ^ 2 * (ν j).card) ≤ β j)
    {B : ℝ} (hB : ∀ j, β j ≤ B) (hucb : IsUCBDesign k η β S x y)
    {q : ℕ} (hq : ∀ j, (Finset.Iio j \ S j).card < q) {ξq : ℝ} (hξ0 : 0 < ξq)
    (hξ : IsInfoGainBound k η q ξq) {Ψ : ℝ} (hΨ : ∀ a : Fin n → X, infoGain k a η ≤ Ψ) :
    bayesCumRegret f x P ≤ Real.pi ^ 2 / 12 + Real.pi ^ 2 / (6 * √(2 * Real.pi)) +
      √B * √ξq * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ) := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy' hr hε.meas hρ
  have hβ0 : ∀ j, 0 ≤ β j := by
    intro j
    refine le_trans (mul_nonneg two_pos.le (Real.log_nonneg ?_)) (hβ j)
    have h1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ j)]
    have hc : (1 : ℝ) ≤ (ν j).card := by exact_mod_cast Finset.card_pos.2 (hν j)
    rw [pow_two]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h1) hc
  -- the envelope
  have hbdd : ∀ ω, BddAbove (Set.range fun x => f x ω) := fun ω =>
    ⟨G ω, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hGb x ω)⟩
  have hle_fmax : ∀ x ω, f x ω ≤ fmax f ω := fun x ω => le_ciSup (hbdd ω) x
  have hfm : Integrable (fmax f) P := by
    refine Integrable.mono' hG hfmm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨x₀⟩ := ‹Nonempty X›
    constructor
    · linarith [hle_fmax x₀ ω, (abs_le.1 (hGb x₀ ω)).1]
    · exact ciSup_le fun x => (le_abs_self _).trans (hGb x ω)
  have hfx : ∀ j, Integrable (fun ω => f (x j ω) ω) P := fun j =>
    Integrable.mono' hG (hr.measurable_comp (hmeas j).1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hGb _ ω)
  have hfv : ∀ j, Integrable (fun ω => ⨆ v : ↥(ν j), f v ω) P := fun j =>
    have := (hν j).to_subtype
    integrable_ciSup_fin (fun v : ↥(ν j) => hr.measurable_eval v) fun v => hf.integrable v
  -- the ingredients of the three terms
  have hA2 := fun j (v : X) =>
    hd.integral_posPart_ucb_le' hk hη hk1 hkm hr hf hε hind hρ j v (hβ0 j)
  have hUf : ∀ j, Integrable (fun ω =>
      ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) (x j ω) -
        f (x j ω) ω) P :=
    fun j => hd.integrable_ucb_eval_sub_eval' hk hη hk1 hkm hr hf hε hind hρ j (β j)
  have hσ : ∀ j, Integrable
      (fun ω => √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω))) P :=
    fun j => integrable_sqrt_postVar_eval' (P := P) (S := S) hk hη hk1 hkm
      (fun i => (hmeas i).1) j (β j)
  -- per-step decomposition (40)–(46)
  have hstep : ∀ j, ∫ ω, (fmax f ω - f (x j ω) ω) ∂P ≤
      1 / (2 * (((j : ℕ) : ℝ) + 1) ^ 2) +
      ∑ v : ↥(ν j), ∫ ω, max (f v ω -
        ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v) 0 ∂P +
      ∫ ω, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ∂P := by
    intro j
    have := (hν j).to_subtype
    have hsum : Integrable (fun ω => ∑ v : ↥(ν j), max (f v ω -
        ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v) 0) P :=
      integrable_finsetSum _ fun v _ => (hA2 j v).1
    have hfmv : Integrable (fun ω => fmax f ω - ⨆ v : ↥(ν j), f v ω) P := hfm.sub (hfv j)
    have hrest : Integrable (fun ω => ∑ v : ↥(ν j), max (f v ω -
        ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v) 0 +
        (ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) (x j ω) -
          f (x j ω) ω)) P := hsum.add (hUf j)
    have hpt : ∀ ω, fmax f ω - f (x j ω) ω ≤
        (fmax f ω - ⨆ v : ↥(ν j), f v ω) +
        (∑ v : ↥(ν j), max (f v ω -
          ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v) 0 +
          (ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) (x j ω) -
            f (x j ω) ω)) := by
      intro ω
      have h := ciSup_sub_le_sum_posPart_add' (fun v : ↥(ν j) => f v ω)
        (fun v : ↥(ν j) => ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v)
        (g₀ := f (x j ω) ω)
        (U₀ := ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) (x j ω))
        fun v => hucb j ω v
      linarith
    calc ∫ ω, (fmax f ω - f (x j ω) ω) ∂P
        ≤ ∫ ω, ((fmax f ω - ⨆ v : ↥(ν j), f v ω) +
            (∑ v : ↥(ν j), max (f v ω -
              ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v) 0 +
              (ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) (x j ω) -
                f (x j ω) ω))) ∂P :=
          integral_mono (hfm.sub (hfx j)) (hfmv.add hrest) hpt
      _ = ∫ ω, (fmax f ω - ⨆ v : ↥(ν j), f v ω) ∂P +
            (∑ v : ↥(ν j), ∫ ω, max (f v ω -
              ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v) 0 ∂P +
              ∫ ω, (ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) (x j ω) -
                f (x j ω) ω) ∂P) := by
          rw [integral_add hfmv hrest, integral_add hsum (hUf j),
            integral_finsetSum (f := fun (v : ↥(ν j)) ω => max (f v ω -
              ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v) 0) _
              fun v _ => (hA2 j v).1]
      _ ≤ 1 / (2 * (((j : ℕ) : ℝ) + 1) ^ 2) +
            (∑ v : ↥(ν j), ∫ ω, max (f v ω -
              ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v) 0 ∂P +
              ∫ ω, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ∂P) := by
          rw [hd.integral_ucb_eval_sub_eval' hk hη hk1 hkm hr hf hε hind hρ j (β j)]
          exact add_le_add (hgrid j) le_rfl
      _ = _ := by ring
  -- the `A₂` terms (43)–(44)
  have hA2sum : ∀ j, ∑ _v : ↥(ν j), Real.exp (-(β j) / 2) / √(2 * Real.pi) ≤
      1 / (((j : ℕ) : ℝ) + 1) ^ 2 / √(2 * Real.pi) := by
    intro j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hc : (0 : ℝ) < (ν j).card := by exact_mod_cast Finset.card_pos.2 (hν j)
    have hpos : (0 : ℝ) < (((j : ℕ) : ℝ) + 1) ^ 2 * (ν j).card := mul_pos (by positivity) hc
    have hexp : Real.exp (-(β j) / 2) ≤ 1 / ((((j : ℕ) : ℝ) + 1) ^ 2 * (ν j).card) := by
      rw [one_div, ← Real.exp_log (inv_pos.2 hpos), Real.log_inv]
      exact Real.exp_le_exp.2 (by linarith [hβ j])
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc ((ν j).card : ℝ) * Real.exp (-(β j) / 2)
        ≤ (ν j).card * (1 / ((((j : ℕ) : ℝ) + 1) ^ 2 * (ν j).card)) :=
          mul_le_mul_of_nonneg_left hexp hc.le
      _ = 1 / (((j : ℕ) : ℝ) + 1) ^ 2 := by
          field_simp
  -- the `A₃` terms (47)–(52)
  have hA3 : ∫ ω, (∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω))) ∂P ≤
      √B * √ξq * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ) := by
    have hpt : ∀ ω, ∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ≤
        √B * √ξq * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ) := fun ω =>
      sum_sqrt_mul_sqrt_postVar_le' hk hη hk1 hξ0 hξ hd.lt_of_mem hq (fun i => x i ω) hB hΨ
    calc ∫ ω, (∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω))) ∂P
        ≤ ∫ _, √B * √ξq * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ) ∂P :=
          integral_mono (integrable_finsetSum _ fun j _ => hσ j) (integrable_const _) hpt
      _ = √B * √ξq * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ) := by simp
  calc bayesCumRegret f x P
      = ∑ j, ∫ ω, (fmax f ω - f (x j ω) ω) ∂P := rfl
    _ ≤ ∑ j : Fin n, (1 / (2 * (((j : ℕ) : ℝ) + 1) ^ 2) +
          ∑ v : ↥(ν j), ∫ ω, max (f v ω -
            ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v) 0 ∂P +
          ∫ ω, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω)) ∂P) :=
        Finset.sum_le_sum fun j _ => hstep j
    _ = ∑ j : Fin n, 1 / (2 * (((j : ℕ) : ℝ) + 1) ^ 2) +
          ∑ j, ∑ v : ↥(ν j), ∫ ω, max (f v ω -
            ucb k η (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω) (β j) v) 0 ∂P +
          ∫ ω, (∑ j, √(β j) * √(postVar k (fun i : ↥(S j) => x i ω) η (x j ω))) ∂P := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, integral_finsetSum _ fun j _ => hσ j]
    _ ≤ Real.pi ^ 2 / 12 + Real.pi ^ 2 / (6 * √(2 * Real.pi)) +
        √B * √ξq * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ) := by
        refine add_le_add (add_le_add (sum_one_div_two_mul_succ_sq_le n) ?_) hA3
        refine (Finset.sum_le_sum fun j _ =>
          (Finset.sum_le_sum fun (v : ↥(ν j)) _ => (hA2 j v).2).trans (hA2sum j)).trans ?_
        rw [← Finset.sum_div, ← div_div]
        exact div_le_div_of_nonneg_right (sum_one_div_succ_sq_le n) (by positivity)

/-- **Theorem 2 (Bound on `BSR(n)` for asynchronous UCB) on a general search space.**
Let `f ~ GP(0, k)` with `k(x, x) ≤ 1` and `k` jointly measurable be observed through independent
`𝒩(0, η²)` noise, with `f` represented as a measurable function of a random element `ξ`
independent of the noise.  Let `x` be an adaptive design with completion schedule `S` and
measurable decision rules such that at every step at most `q − 1` evaluations are pending and
`x_j` maximises `U_j = μ_{D_j} + √β_j σ_{D_j}` over `X`.  Let the sample paths be dominated by an
integrable envelope, `f(x*) = sup_x f(x)` be measurable, and let `ν_j` be finite grids with
`𝔼[f(x*) − max_{ν_j} f] ≤ 1/(2 j²)`.  If `β_j ≥ 2 log(j² |ν_j|)`, `β_j ≤ B`, `ξ_q` satisfies
(34) and `Ψ_n` bounds the information gain of `n` evaluations, then

  `BSR(n) ≤ (π²/12 + π²/(6 √(2π))) / n + √(2 ξ_q B Ψ_n / (n log(1 + η⁻²)))`. -/
theorem bayesSimpleRegret_le_ucb' [Nonempty X] (hk : IsPSDKernel k) (hη : 0 < η)
    (hk1 : ∀ x, k x x ≤ 1) (hkm : Measurable fun p : X × X => k p.1 p.2) (hr : IsRepr f ξ F)
    (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P) (hind : IndepFun ξ (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → X) × (↥(S j) → ℝ) => ρ j p.1 p.2) (hn : 0 < n)
    {G : Ω → ℝ} (hG : Integrable G P) (hGb : ∀ x ω, |f x ω| ≤ G ω)
    (hfmm : Measurable (fmax f)) {ν : Fin n → Finset X} (hν : ∀ j, (ν j).Nonempty)
    (hgrid : ∀ j : Fin n, ∫ ω, (fmax f ω - ⨆ v : ↥(ν j), f v ω) ∂P ≤
      1 / (2 * (((j : ℕ) : ℝ) + 1) ^ 2))
    {β : Fin n → ℝ} (hβ : ∀ j : Fin n, 2 * Real.log ((((j : ℕ) : ℝ) + 1) ^ 2 * (ν j).card) ≤ β j)
    {B : ℝ} (hB : ∀ j, β j ≤ B) (hucb : IsUCBDesign k η β S x y)
    {q : ℕ} (hq : ∀ j, (Finset.Iio j \ S j).card < q) {ξq : ℝ} (hξ0 : 0 < ξq)
    (hξ : IsInfoGainBound k η q ξq) {Ψ : ℝ} (hΨ : ∀ a : Fin n → X, infoGain k a η ≤ Ψ) :
    bayesSimpleRegret f x P ≤
      (Real.pi ^ 2 / 12 + Real.pi ^ 2 / (6 * √(2 * Real.pi))) / n +
        √(2 * ξq * B * Ψ / (n * Real.log (1 + (η ^ 2)⁻¹))) := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy' hr hε.meas hρ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log (1 + (η ^ 2)⁻¹) :=
    Real.log_pos (by have := inv_pos.2 (pow_pos hη 2); linarith)
  have hB0 : 0 ≤ B := by
    refine le_trans (le_trans (mul_nonneg two_pos.le (Real.log_nonneg ?_)) (hβ ⟨0, hn⟩))
      (hB ⟨0, hn⟩)
    have hc : (1 : ℝ) ≤ (ν ⟨0, hn⟩).card := by exact_mod_cast Finset.card_pos.2 (hν _)
    have h0 : ((((⟨0, hn⟩ : Fin n) : ℕ) : ℝ) + 1) ^ 2 * (ν ⟨0, hn⟩).card =
        (ν ⟨0, hn⟩).card := by simp
    rw [h0]
    exact hc
  have hbdd : ∀ ω, BddAbove (Set.range fun x => f x ω) := fun ω =>
    ⟨G ω, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hGb x ω)⟩
  have hle_fmax : ∀ x ω, f x ω ≤ fmax f ω := fun x ω => le_ciSup (hbdd ω) x
  have hfm : Integrable (fmax f) P := by
    refine Integrable.mono' hG hfmm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨x₀⟩ := ‹Nonempty X›
    constructor
    · linarith [hle_fmax x₀ ω, (abs_le.1 (hGb x₀ ω)).1]
    · exact ciSup_le fun x => (le_abs_self _).trans (hGb x ω)
  have hfx : ∀ j, Integrable (fun ω => f (x j ω) ω) P := fun j =>
    Integrable.mono' hG (hr.measurable_comp (hmeas j).1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hGb _ ω)
  have hfxm : ∀ j, Measurable (fun ω => f (x j ω) ω) := fun j => hr.measurable_comp (hmeas j).1
  have hBCR := hd.bayesCumRegret_le_ucb' hk hη hk1 hkm hr hf hε hind hρ hG hGb hfmm hν hgrid hβ
    hB hucb hq hξ0 hξ hΨ
  refine (bayesSimpleRegret_le_bayesCumRegret_div hn hfm hfx hfxm).trans ?_
  calc bayesCumRegret f x P / n
      ≤ (Real.pi ^ 2 / 12 + Real.pi ^ 2 / (6 * √(2 * Real.pi)) +
          √B * √ξq * √n * √(2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ)) / n :=
        div_le_div_of_nonneg_right hBCR hn'.le
    _ = (Real.pi ^ 2 / 12 + Real.pi ^ 2 / (6 * √(2 * Real.pi))) / n +
        √(2 * ξq * B * Ψ / (n * Real.log (1 + (η ^ 2)⁻¹))) := by
        rw [add_div]
        congr 1
        have hQ : 2 * ξq * B * Ψ / (n * Real.log (1 + (η ^ 2)⁻¹)) =
            B * ξq * n * (2 / Real.log (1 + (η ^ 2)⁻¹) * Ψ) / (n : ℝ) ^ 2 := by
          field_simp
        rw [hQ, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn'.le, ← Real.sqrt_mul hB0,
          ← Real.sqrt_mul (mul_nonneg hB0 hξ0.le),
          ← Real.sqrt_mul (mul_nonneg (mul_nonneg hB0 hξ0.le) hn'.le)]

end IsAdaptiveDesign

end GP

end
