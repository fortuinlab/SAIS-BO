import AsyncBO.GP.RegretGeneral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Theorem 2 on the unit cube (rung 7)

The search space is the unit cube `X = [0,1]^d` with the sup norm.  The grid hypothesis of
`RegretGeneral.lean` is discharged from **Assumption 8** of the paper (Kandasamy et al.,
Lemma 12): the sample paths are Lipschitz with random constant `Σᵢ Lᵢ`, where
`P(Lᵢ > J) ≤ a e^{−(J/b)²}`.

* `midGrid d m`: the `m^d` cell midpoints of the uniform partition of the cube into `m^d` cells;
  every point is within sup-distance `1/(2m)` of a grid point.
* `integral_le_of_tail_gaussian`: `𝔼[L] ≤ a b √π / 2` from the tail bound, by the layer-cake
  formula and the Gaussian integral.
* `measurable_fmax_of_continuous`: `f(x*) = sup_x f(x)` is measurable for continuous paths
  (the supremum over a countable dense set).
* `abs_sub_le_sum_mul_norm_of_fderiv`: Assumption 8 in derivative form implies the Lipschitz
  form, by the mean value theorem.
* `bayesSimpleRegret_le_ucb_cube`: Theorem 2 with the paper's grid size
  `τ_j = j² d a b √π` and `β_j = 4(d+1) log j + 2d log(d a b √π)` (36), up to the constant slip
  noted in `Regret.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace GP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The unit cube `[0,1]^d` with the sup norm, as a type. -/
abbrev Cube (d : ℕ) : Type := ↥(Set.Icc (0 : Fin d → ℝ) 1)

variable {d : ℕ}

instance : Nonempty (Cube d) := ⟨⟨0, Set.left_mem_Icc.2 zero_le_one⟩⟩

/-! ### Uniform midpoint grids -/

section Grid

/-- The midpoint `(2c+1)/(2m)` of the `c`-th of `m` equal cells of `[0,1]`. -/
def midpoint (m : ℕ) (c : Fin m) : ℝ := (2 * (c : ℝ) + 1) / (2 * m)

theorem midpoint_mem (m : ℕ) (c : Fin m) : midpoint m c ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast c.pos
  have hc : ((c : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast c.isLt
  refine ⟨by unfold midpoint; positivity, ?_⟩
  unfold midpoint
  rw [div_le_one (by positivity)]
  linarith

/-- The grid point of the cube with cell indices `c`. -/
def midGridPt (m : ℕ) (c : Fin d → Fin m) : Cube d :=
  ⟨fun l => midpoint m (c l), fun l => (midpoint_mem m (c l)).1, fun l => (midpoint_mem m (c l)).2⟩

theorem midGridPt_injective (m : ℕ) : Function.Injective (midGridPt (d := d) m) := by
  intro c c' h
  funext l
  have h1 : midpoint m (c l) = midpoint m (c' l) := congrFun (congrArg Subtype.val h) l
  have hm : (0 : ℝ) < 2 * m := by have := (c l).pos; positivity
  unfold midpoint at h1
  rw [div_left_inj₀ hm.ne'] at h1
  have : (((c l : ℕ) : ℝ)) = ((c' l : ℕ) : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast this)

/-- The uniform midpoint grid with `m` points per coordinate. -/
def midGrid (d m : ℕ) : Finset (Cube d) := Finset.univ.image (midGridPt (d := d) m)

theorem card_midGrid (d m : ℕ) : (midGrid d m).card = m ^ d := by
  rw [midGrid, Finset.card_image_of_injective _ (midGridPt_injective m), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem midGrid_nonempty {m : ℕ} (hm : 0 < m) : (midGrid d m).Nonempty :=
  ⟨midGridPt m fun _ => ⟨0, hm⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The cell of `t ∈ [0,1]`: `min ⌊m t⌋ (m − 1)`. -/
def cellIdx (m : ℕ) (hm : 0 < m) (t : ℝ) : Fin m :=
  ⟨min ⌊(m : ℝ) * t⌋₊ (m - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm one_pos)⟩

theorem cellIdx_spec {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((cellIdx m hm t : ℕ) : ℝ) ≤ m * t ∧ (m : ℝ) * t ≤ (cellIdx m hm t : ℕ) + 1 := by
  obtain ⟨ht0, ht1⟩ := ht
  have hmt : 0 ≤ (m : ℝ) * t := by positivity
  simp only [cellIdx]
  by_cases h : ⌊(m : ℝ) * t⌋₊ ≤ m - 1
  · rw [min_eq_left h]
    exact ⟨Nat.floor_le hmt, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_right (not_le.1 h).le]
    have h' : m ≤ ⌊(m : ℝ) * t⌋₊ := by omega
    have h1 : (m : ℝ) ≤ m * t := (Nat.le_floor_iff hmt).1 h'
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have ht1' : t = 1 := le_antisymm ht1 (by nlinarith)
    rw [Nat.cast_pred hm, ht1', mul_one]
    constructor <;> linarith

theorem abs_sub_midpoint_le_aux {M t c : ℝ} (hM : 0 < M) (h1 : c ≤ M * t) (h2 : M * t ≤ c + 1) :
    |t - (2 * c + 1) / (2 * M)| ≤ 1 / (2 * M) := by
  have hM2 : (0 : ℝ) < 2 * M := by positivity
  have key : t - (2 * c + 1) / (2 * M) = (2 * M * t - 2 * c - 1) / (2 * M) := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hM2]
  refine div_le_div_of_nonneg_right ?_ hM2.le
  rw [abs_le]
  constructor <;> linarith

/-- Every point of the cube is within sup-distance `1/(2m)` of a grid point. -/
theorem exists_midGrid_norm_sub_le {m : ℕ} (hm : 0 < m) (x : Cube d) :
    ∃ v ∈ midGrid d m, ‖(x : Fin d → ℝ) - v‖ ≤ 1 / (2 * m) := by
  obtain ⟨xv, hx0, hx1⟩ := x
  refine ⟨midGridPt m fun l => cellIdx m hm (xv l),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  rw [Pi.sub_apply, Real.norm_eq_abs]
  obtain ⟨h1, h2⟩ := cellIdx_spec hm ⟨hx0 l, hx1 l⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  exact abs_sub_midpoint_le_aux hmpos h1 h2

/-- **Lemma 12, pointwise**: for an `L`-Lipschitz function (sup norm) on the cube,
`sup_x g(x) − max_{v ∈ ν} g(v) ≤ L / (2m)` on the midpoint grid `ν` with `m` points per
coordinate. -/
theorem ciSup_sub_ciSup_midGrid_le {m : ℕ} (hm : 0 < m) {g : Cube d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x x' : Cube d, |g x - g x'| ≤ L * ‖(x : Fin d → ℝ) - x'‖) :
    (⨆ x, g x) - ⨆ v : ↥(midGrid d m), g v ≤ L / (2 * m) := by
  have := (midGrid_nonempty (d := d) hm).to_subtype
  rw [sub_le_iff_le_add]
  refine ciSup_le fun x => ?_
  obtain ⟨v, hv, hdist⟩ := exists_midGrid_norm_sub_le hm x
  have h1 : g x - g v ≤ L * ‖(x : Fin d → ℝ) - v‖ := (le_abs_self _).trans (hLip x v)
  have h2 : L * ‖(x : Fin d → ℝ) - v‖ ≤ L * (1 / (2 * m)) := mul_le_mul_of_nonneg_left hdist hL
  have h3 : g v ≤ ⨆ v : ↥(midGrid d m), g v :=
    le_ciSup (f := fun v : ↥(midGrid d m) => g v) (Finite.bddAbove_range _) ⟨v, hv⟩
  have : L * (1 / (2 * m)) = L / (2 * m) := by ring
  linarith

end Grid

/-! ### Expectation of the Lipschitz constant from the tail bound -/

/-- **Assumption 8 ⇒ `𝔼[L] ≤ a b √π / 2`**, by the layer-cake formula
`𝔼[L] = ∫₀^∞ P(L > t) dt ≤ ∫₀^∞ a e^{−(t/b)²} dt`. -/
theorem integral_le_of_tail_gaussian [IsFiniteMeasure P] {L : Ω → ℝ} (hLm : Measurable L)
    (hL0 : ∀ ω, 0 ≤ L ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (htail : ∀ J : ℝ, 0 ≤ J → P {ω | J < L ω} ≤ ENNReal.ofReal (a * Real.exp (-(J / b) ^ 2))) :
    Integrable L P ∧ ∫ ω, L ω ∂P ≤ a * b * √Real.pi / 2 := by
  have hlayer := lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall hL0)
    hLm.aemeasurable
  have hfun : (fun t : ℝ => a * Real.exp (-(t / b) ^ 2)) =
      fun t => a * Real.exp (-(1 / b ^ 2) * t ^ 2) := by
    funext t
    congr 2
    rw [div_pow]
    ring
  have hg : Integrable (fun t : ℝ => a * Real.exp (-(t / b) ^ 2)) volume := by
    rw [hfun]
    exact (integrable_exp_neg_mul_sq (by positivity)).const_mul a
  have hval : ∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-(t / b) ^ 2) = a * b * √Real.pi / 2 := by
    rw [hfun, integral_const_mul, integral_gaussian_Ioi]
    have : Real.pi / (1 / b ^ 2) = Real.pi * b ^ 2 := by field_simp
    rw [this, Real.sqrt_mul' _ (sq_nonneg b), Real.sqrt_sq hb.le]
    ring
  have hnn : ∀ t : ℝ, 0 ≤ a * Real.exp (-(t / b) ^ 2) := fun t =>
    mul_nonneg ha (Real.exp_pos _).le
  have hle : ∫⁻ ω, ENNReal.ofReal (L ω) ∂P ≤ ENNReal.ofReal (a * b * √Real.pi / 2) := by
    rw [hlayer, ← hval, ofReal_integral_eq_lintegral_ofReal hg.integrableOn
      (Filter.Eventually.of_forall hnn)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact htail t (le_of_lt ht)
  exact integrable_and_integral_le_of_lintegral_le hLm hL0
    (div_nonneg (mul_nonneg (mul_nonneg ha hb.le) (Real.sqrt_nonneg _)) two_pos.le) hle

/-! ### Measurability of the maximum -/

/-- For a continuous function bounded above, the supremum over a dense set is the supremum. -/
theorem ciSup_eq_ciSup_dense {Y : Type*} [TopologicalSpace Y] [Nonempty Y] {s : Set Y}
    (hs : Dense s) {g : Y → ℝ} (hg : Continuous g) (hbdd : BddAbove (Set.range g)) :
    (⨆ y, g y) = ⨆ q : s, g q := by
  have hne : Nonempty s := hs.nonempty.to_subtype
  have hbdd' : BddAbove (Set.range fun q : s => g q) :=
    hbdd.mono (Set.range_comp_subset_range Subtype.val g)
  apply le_antisymm
  · refine ciSup_le fun y => ?_
    have hcl : closure s ⊆ {y | g y ≤ ⨆ q : s, g q} :=
      closure_minimal (fun q hq => le_ciSup hbdd' (⟨q, hq⟩ : s)) (isClosed_le hg continuous_const)
    exact hcl (by rw [hs.closure_eq]; exact Set.mem_univ y)
  · exact ciSup_le fun q => le_ciSup hbdd q

/-- `f(x*) = sup_x f(x)` is measurable when the sample paths are continuous and bounded. -/
theorem measurable_fmax_of_continuous {f : Cube d → Ω → ℝ} (hf : ∀ x, Measurable (f x))
    (hcont : ∀ ω, Continuous fun x => f x ω) (hbdd : ∀ ω, BddAbove (Set.range fun x => f x ω)) :
    Measurable (fmax f) := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (Cube d)
  have : Countable s := hsc.to_subtype
  have h : fmax f = fun ω => ⨆ q : s, f q ω := by
    funext ω
    exact ciSup_eq_ciSup_dense hsd (hcont ω) (hbdd ω)
  rw [h]
  exact Measurable.iSup fun q => hf q

/-! ### Assumption 8 in derivative form implies the Lipschitz form -/

/-- **Mean value bound**: if `g` is differentiable on the cube with `|∂g/∂xᵢ| ≤ Lᵢ` there, then
`|g(x) − g(x')| ≤ (Σᵢ Lᵢ) ‖x − x'‖_∞` on the cube. -/
theorem abs_sub_le_sum_mul_norm_of_fderiv {g : (Fin d → ℝ) → ℝ} {L : Fin d → ℝ}
    (hdiff : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, DifferentiableAt ℝ g x)
    (hL : ∀ i, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, |fderiv ℝ g x (Pi.single i 1)| ≤ L i)
    {x x' : Fin d → ℝ} (hx : x ∈ Set.Icc 0 1) (hx' : x' ∈ Set.Icc 0 1) :
    |g x - g x'| ≤ (∑ i, L i) * ‖x - x'‖ := by
  have h0 : (0 : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have hL0 : ∀ i, 0 ≤ L i := fun i => (abs_nonneg _).trans (hL i 0 h0)
  have hbound : ∀ z ∈ Set.Icc (0 : Fin d → ℝ) 1, ‖fderiv ℝ g z‖ ≤ ∑ i, L i := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => hL0 i) fun v => ?_
    have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc ‖fderiv ℝ g z v‖ = ‖∑ i, v i * fderiv ℝ g z (Pi.single i 1)‖ := by
          conv_lhs => rw [hv]
          rw [map_sum]
          simp only [map_smul, smul_eq_mul]
      _ ≤ ∑ i, ‖v i * fderiv ℝ g z (Pi.single i 1)‖ := norm_sum_le _ _
      _ = ∑ i, |v i| * |fderiv ℝ g z (Pi.single i 1)| := by
          simp only [Real.norm_eq_abs, abs_mul]
      _ ≤ ∑ i, ‖v‖ * L i :=
          Finset.sum_le_sum fun i _ => mul_le_mul
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (hL i z hz) (abs_nonneg _)
            (norm_nonneg _)
      _ = (∑ i, L i) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
  have := (convex_Icc (0 : Fin d → ℝ) 1).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hx' hx
  rwa [Real.norm_eq_abs] at this

/-! ### Theorem 2 on the unit cube -/

/-- `τ ≤ 2 ⌊τ⌋₊` for `τ ≥ 1`. -/
theorem le_two_mul_floor {τ : ℝ} (hτ : 1 ≤ τ) : τ ≤ 2 * ⌊τ⌋₊ := by
  have h1 : (1 : ℝ) ≤ ⌊τ⌋₊ := by exact_mod_cast Nat.floor_pos.2 hτ
  have h2 : τ < ⌊τ⌋₊ + 1 := Nat.lt_floor_add_one τ
  rcases le_or_gt 2 τ with h | h
  · linarith
  · linarith

/-- The paper's grid size `τ_j = j² d a b √π` (with `j` counted from `1`). -/
def gridSize (d : ℕ) (a b : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ 2 * (d * a * b * √Real.pi)

/-- The paper's exploration parameter (36): `β_j = 4(d+1) log j + 2d log(d a b √π)`. -/
def betaPaper (d : ℕ) (a b : ℝ) (j : ℕ) : ℝ :=
  4 * (d + 1) * Real.log ((j : ℝ) + 1) + 2 * d * Real.log (d * a * b * √Real.pi)

/-- The number of grid points per coordinate at step `j`: `⌊τ_j⌋`. -/
def gridPts (d : ℕ) (a b : ℝ) (j : ℕ) : ℕ := ⌊gridSize d a b j⌋₊

theorem one_le_gridSize {a b : ℝ} (hab : 1 ≤ d * a * b * √Real.pi) (j : ℕ) :
    1 ≤ gridSize d a b j := by
  unfold gridSize
  have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
    rw [pow_two]
    have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact one_le_mul_of_one_le_of_one_le this this
  exact one_le_mul_of_one_le_of_one_le h1 hab

theorem gridPts_pos {a b : ℝ} (hab : 1 ≤ d * a * b * √Real.pi) (j : ℕ) : 0 < gridPts d a b j :=
  Nat.floor_pos.2 (one_le_gridSize hab j)

/-- `2 log(j² |ν_j|) ≤ β_j` for the midpoint grid with `⌊τ_j⌋` points per coordinate. -/
theorem two_mul_log_card_midGrid_le_betaPaper {a b : ℝ} (hab : 1 ≤ d * a * b * √Real.pi)
    (j : ℕ) :
    2 * Real.log (((j : ℝ) + 1) ^ 2 * (midGrid d (gridPts d a b j)).card) ≤ betaPaper d a b j := by
  have hK : (0 : ℝ) < d * a * b * √Real.pi := by linarith
  have hτ := one_le_gridSize hab j
  have hm1 : (1 : ℝ) ≤ gridPts d a b j := by exact_mod_cast gridPts_pos hab j
  have hm_le : (gridPts d a b j : ℝ) ≤ gridSize d a b j := Nat.floor_le (by linarith)
  have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hcard : ((midGrid d (gridPts d a b j)).card : ℝ) = (gridPts d a b j : ℝ) ^ d := by
    rw [card_midGrid]
    push_cast
    rfl
  rw [hcard]
  calc 2 * Real.log (((j : ℝ) + 1) ^ 2 * (gridPts d a b j : ℝ) ^ d)
      ≤ 2 * Real.log (((j : ℝ) + 1) ^ 2 * gridSize d a b j ^ d) := by
        refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) two_pos.le
        · exact mul_pos (by positivity) (pow_pos (by linarith) d)
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hm_le d) (by positivity)
    _ = betaPaper d a b j := by
        unfold gridSize betaPaper
        rw [Real.log_mul (by positivity) (pow_ne_zero _ (by positivity)), Real.log_pow,
          Real.log_pow, Real.log_mul (by positivity) hK.ne', Real.log_pow]
        push_cast
        ring

/-- `(d a b √π / 2) / (2 ⌊τ_j⌋) ≤ 1 / (2 j²)`: the `A₁` constant. -/
theorem gridSize_bound {a b : ℝ} (hab : 1 ≤ d * a * b * √Real.pi) (j : ℕ) :
    d * a * b * √Real.pi / 2 / (2 * (gridPts d a b j : ℝ)) ≤ 1 / (2 * ((j : ℝ) + 1) ^ 2) := by
  have hτ := one_le_gridSize hab j
  have hm1 : (1 : ℝ) ≤ gridPts d a b j := by exact_mod_cast gridPts_pos hab j
  have h2m := le_two_mul_floor hτ
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  have : d * a * b * √Real.pi / 2 * (2 * ((j : ℝ) + 1) ^ 2) = gridSize d a b j := by
    unfold gridSize
    ring
  rw [this, one_mul]
  exact h2m

section Envelope

variable {f : Cube d → Ω → ℝ} {k : Cube d → Cube d → ℝ}

/-- **Assumption 8 gives an integrable envelope** of the sample paths on the cube:
`|f(x)| ≤ |f(x₀)| + (1 + ‖x₀‖) Σᵢ Lᵢ`. -/
theorem exists_envelope (hf : IsCenteredGP f k P) {L : Fin d → Ω → ℝ} (hLm : ∀ i, Measurable (L i))
    (hL0 : ∀ i ω, 0 ≤ L i ω)
    (hLip : ∀ ω (x x' : Cube d), |f x ω - f x' ω| ≤ (∑ i, L i ω) * ‖(x : Fin d → ℝ) - x'‖)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (htail : ∀ i (J : ℝ), 0 ≤ J →
      P {ω | J < L i ω} ≤ ENNReal.ofReal (a * Real.exp (-(J / b) ^ 2))) :
    ∃ G : Ω → ℝ, Integrable G P ∧ ∀ x ω, |f x ω| ≤ G ω := by
  have hP := hf.isProbabilityMeasure
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Cube d))
  have hLtot0 : ∀ ω, 0 ≤ ∑ i, L i ω := fun ω => Finset.sum_nonneg fun i _ => hL0 i ω
  have hLtot_int : Integrable (fun ω => ∑ i, L i ω) P :=
    integrable_finsetSum _ fun i _ =>
      (integral_le_of_tail_gaussian (P := P) (hLm i) (hL0 i) ha hb (htail i)).1
  have hnorm_le : ∀ x : Cube d, ‖(x : Fin d → ℝ) - x₀‖ ≤ 1 + ‖(x₀ : Fin d → ℝ)‖ := by
    intro x
    have hx : ‖(x : Fin d → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro l
      rw [Real.norm_eq_abs, abs_le]
      have h0 : (0 : ℝ) ≤ (x : Fin d → ℝ) l := x.property.1 l
      have h1 : (x : Fin d → ℝ) l ≤ 1 := x.property.2 l
      exact ⟨by linarith, h1⟩
    calc ‖(x : Fin d → ℝ) - x₀‖ ≤ ‖(x : Fin d → ℝ)‖ + ‖(x₀ : Fin d → ℝ)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖(x₀ : Fin d → ℝ)‖ := by linarith
  refine ⟨fun ω => |f x₀ ω| + (1 + ‖(x₀ : Fin d → ℝ)‖) * ∑ i, L i ω,
    (hf.integrable x₀).abs.add (hLtot_int.const_mul _), fun x ω => ?_⟩
  have h1 : |f x ω| ≤ |f x₀ ω| + |f x ω - f x₀ ω| := by
    have := abs_add_le (f x₀ ω) (f x ω - f x₀ ω)
    rwa [add_sub_cancel] at this
  have h2 : |f x ω - f x₀ ω| ≤ (∑ i, L i ω) * ‖(x : Fin d → ℝ) - x₀‖ := hLip ω x x₀
  have h3 : (∑ i, L i ω) * ‖(x : Fin d → ℝ) - x₀‖ ≤
      (∑ i, L i ω) * (1 + ‖(x₀ : Fin d → ℝ)‖) :=
    mul_le_mul_of_nonneg_left (hnorm_le x) (hLtot0 ω)
  linarith [mul_comm (∑ i, L i ω) (1 + ‖(x₀ : Fin d → ℝ)‖)]

omit mΩ in
/-- Lipschitz sample paths are continuous. -/
theorem continuous_path_of_lip {L : Fin d → Ω → ℝ} (hL0 : ∀ i ω, 0 ≤ L i ω)
    (hLip : ∀ ω (x x' : Cube d), |f x ω - f x' ω| ≤ (∑ i, L i ω) * ‖(x : Fin d → ℝ) - x'‖)
    (ω : Ω) : Continuous fun x : Cube d => f x ω := by
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨∑ i, L i ω, Finset.sum_nonneg fun i _ => hL0 i ω⟩) fun x x' => ?_).continuous
  rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
  exact hLip ω x x'

/-- Under Assumption 8, `f(x*)` is measurable and integrable. -/
theorem measurable_integrable_fmax_cube (hf : IsCenteredGP f k P) {L : Fin d → Ω → ℝ}
    (hLm : ∀ i, Measurable (L i)) (hL0 : ∀ i ω, 0 ≤ L i ω)
    (hLip : ∀ ω (x x' : Cube d), |f x ω - f x' ω| ≤ (∑ i, L i ω) * ‖(x : Fin d → ℝ) - x'‖)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (htail : ∀ i (J : ℝ), 0 ≤ J →
      P {ω | J < L i ω} ≤ ENNReal.ofReal (a * Real.exp (-(J / b) ^ 2))) :
    Measurable (fmax f) ∧ Integrable (fmax f) P := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Cube d))
  obtain ⟨G, hG, hGb⟩ := exists_envelope hf hLm hL0 hLip ha hb htail
  have hbdd : ∀ ω, BddAbove (Set.range fun x => f x ω) := fun ω =>
    ⟨G ω, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hGb x ω)⟩
  have hfmm : Measurable (fmax f) :=
    measurable_fmax_of_continuous hf.meas (continuous_path_of_lip hL0 hLip) hbdd
  refine ⟨hfmm, ?_⟩
  refine Integrable.mono' hG hfmm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hle : f x₀ ω ≤ fmax f ω := le_ciSup (hbdd ω) x₀
  constructor
  · linarith [(abs_le.1 (hGb x₀ ω)).1]
  · exact ciSup_le fun x => (le_abs_self _).trans (hGb x ω)

/-- Under Assumption 8, the simple-regret integrand `f(x*) − max_j f(x_j)` is integrable. -/
theorem IsAdaptiveDesign.integrable_regret_cube {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}
    {ξ : Ω → Γ} {F : Cube d → Γ → ℝ} {ε : Fin n → Ω → ℝ} {η : ℝ} {S : Fin n → Finset (Fin n)}
    {ρ : (j : Fin n) → (↥(S j) → Cube d) → (↥(S j) → ℝ) → Cube d} {x : Fin n → Ω → Cube d}
    {y : Fin n → Ω → ℝ} (hr : IsRepr f ξ F) (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P)
    (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → Cube d) × (↥(S j) → ℝ) => ρ j p.1 p.2) (hn : 0 < n)
    {L : Fin d → Ω → ℝ} (hLm : ∀ i, Measurable (L i)) (hL0 : ∀ i ω, 0 ≤ L i ω)
    (hLip : ∀ ω (x x' : Cube d), |f x ω - f x' ω| ≤ (∑ i, L i ω) * ‖(x : Fin d → ℝ) - x'‖)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (htail : ∀ i (J : ℝ), 0 ≤ J →
      P {ω | J < L i ω} ≤ ENNReal.ofReal (a * Real.exp (-(J / b) ^ 2))) :
    Integrable (fun ω => fmax f ω - ⨆ j, f (x j ω) ω) P := by
  have hP := hf.isProbabilityMeasure
  obtain ⟨G, hG, hGb⟩ := exists_envelope hf hLm hL0 hLip ha hb htail
  have hmeas := hd.measurable_xy' hr hε.meas hρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfx : ∀ j, Integrable (fun ω => f (x j ω) ω) P := fun j =>
    Integrable.mono' hG (hr.measurable_comp (hmeas j).1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hGb _ ω)
  exact (measurable_integrable_fmax_cube hf hLm hL0 hLip ha hb htail).2.sub
    (integrable_ciSup_fin (fun j => hr.measurable_comp (hmeas j).1) hfx)

end Envelope

namespace IsAdaptiveDesign

variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ} {f : Cube d → Ω → ℝ} {ε : Fin n → Ω → ℝ}
  {S : Fin n → Finset (Fin n)} {ρ : (j : Fin n) → (↥(S j) → Cube d) → (↥(S j) → ℝ) → Cube d}
  {x : Fin n → Ω → Cube d} {y : Fin n → Ω → ℝ} {ξ : Ω → Γ} {F : Cube d → Γ → ℝ}
  {k : Cube d → Cube d → ℝ} {η : ℝ}

/-- **Theorem 2 (Bound on `BSR(n)` for asynchronous UCB) on the unit cube `[0,1]^d`.**
Let `f ~ GP(0, k)` on the cube with `k(x, x) ≤ 1`, observed through independent `𝒩(0, η²)`
noise, and let the sample paths satisfy **Assumption 8** in Lipschitz form: `|f(x) − f(x')| ≤
(Σᵢ Lᵢ) ‖x − x'‖_∞` with `P(Lᵢ > J) ≤ a e^{−(J/b)²}` (see
`abs_sub_le_sum_mul_norm_of_fderiv` for the derivative form).  Let `x` be an adaptive design
with completion schedule `S` such that at most `q − 1` evaluations are pending and `x_j`
maximises `U_j = μ_{D_j} + √β_j σ_{D_j}` over the cube.  If `β_j ≥ 4(d+1) log j +
2d log(d a b √π)` (36), `β_j ≤ B`, `ξ_q` satisfies (34) and `Ψ_n` bounds the information gain
of `n` evaluations, then

  `BSR(n) ≤ (π²/12 + π²/(6 √(2π))) / n + √(2 ξ_q B Ψ_n / (n log(1 + η⁻²)))`. -/
theorem bayesSimpleRegret_le_ucb_cube (hk : IsPSDKernel k) (hη : 0 < η)
    (hk1 : ∀ x, k x x ≤ 1) (hkm : Measurable fun p : Cube d × Cube d => k p.1 p.2)
    (hr : IsRepr f ξ F) (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P)
    (hind : IndepFun ξ (obsVec ε) P) (hd : IsAdaptiveDesign f ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → Cube d) × (↥(S j) → ℝ) => ρ j p.1 p.2) (hn : 0 < n)
    {L : Fin d → Ω → ℝ} (hLm : ∀ i, Measurable (L i)) (hL0 : ∀ i ω, 0 ≤ L i ω)
    (hLip : ∀ ω (x x' : Cube d), |f x ω - f x' ω| ≤ (∑ i, L i ω) * ‖(x : Fin d → ℝ) - x'‖)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (htail : ∀ i (J : ℝ), 0 ≤ J →
      P {ω | J < L i ω} ≤ ENNReal.ofReal (a * Real.exp (-(J / b) ^ 2)))
    (hab : 1 ≤ d * a * b * √Real.pi)
    {β : Fin n → ℝ} (hβ : ∀ j : Fin n, betaPaper d a b j ≤ β j)
    {B : ℝ} (hB : ∀ j, β j ≤ B) (hucb : IsUCBDesign k η β S x y)
    {q : ℕ} (hq : ∀ j, (Finset.Iio j \ S j).card < q) {ξq : ℝ} (hξ0 : 0 < ξq)
    (hξ : IsInfoGainBound k η q ξq) {Ψ : ℝ} (hΨ : ∀ a : Fin n → Cube d, infoGain k a η ≤ Ψ) :
    bayesSimpleRegret f x P ≤
      (Real.pi ^ 2 / 12 + Real.pi ^ 2 / (6 * √(2 * Real.pi))) / n +
        √(2 * ξq * B * Ψ / (n * Real.log (1 + (η ^ 2)⁻¹))) := by
  have hP := hf.isProbabilityMeasure
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Cube d))
  -- the Lipschitz constant and its expectation
  have hLtot0 : ∀ ω, 0 ≤ ∑ i, L i ω := fun ω => Finset.sum_nonneg fun i _ => hL0 i ω
  have hLi := fun i => integral_le_of_tail_gaussian (P := P) (hLm i) (hL0 i) ha hb (htail i)
  have hLtot_int : Integrable (fun ω => ∑ i, L i ω) P :=
    integrable_finsetSum _ fun i _ => (hLi i).1
  have hLtot_exp : ∫ ω, (∑ i, L i ω) ∂P ≤ d * a * b * √Real.pi / 2 := by
    rw [integral_finsetSum _ fun i _ => (hLi i).1]
    calc ∑ i : Fin d, ∫ ω, L i ω ∂P ≤ ∑ _i : Fin d, a * b * √Real.pi / 2 :=
          Finset.sum_le_sum fun i _ => (hLi i).2
      _ = d * a * b * √Real.pi / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  obtain ⟨G, hG, hGb⟩ := exists_envelope hf hLm hL0 hLip ha hb htail
  have hbdd : ∀ ω, BddAbove (Set.range fun x => f x ω) := fun ω =>
    ⟨G ω, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hGb x ω)⟩
  -- continuity of the paths and measurability of the maximum
  have hcont : ∀ ω, Continuous fun x : Cube d => f x ω := fun ω => by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨∑ i, L i ω, hLtot0 ω⟩) fun x x' => ?_).continuous
    rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    exact hLip ω x x'
  have hfmm : Measurable (fmax f) := measurable_fmax_of_continuous hf.meas hcont hbdd
  have hfm : Integrable (fmax f) P := by
    refine Integrable.mono' hG hfmm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hle : f x₀ ω ≤ fmax f ω := le_ciSup (hbdd ω) x₀
    constructor
    · linarith [(abs_le.1 (hGb x₀ ω)).1]
    · exact ciSup_le fun x => (le_abs_self _).trans (hGb x ω)
  -- the grids
  obtain ⟨ν, hν_def⟩ : ∃ ν : Fin n → Finset (Cube d),
      ν = fun j : Fin n => midGrid d (gridPts d a b (j : ℕ)) := ⟨_, rfl⟩
  have hν : ∀ j, (ν j).Nonempty := fun j => by
    rw [hν_def]
    exact midGrid_nonempty (gridPts_pos hab j)
  have hgrid : ∀ j : Fin n, ∫ ω, (fmax f ω - ⨆ v : ↥(ν j), f v ω) ∂P ≤
      1 / (2 * (((j : ℕ) : ℝ) + 1) ^ 2) := by
    intro j
    have hmpos := gridPts_pos hab j
    have hm1 : (1 : ℝ) ≤ gridPts d a b j := by exact_mod_cast hmpos
    have := (hν j).to_subtype
    have hfv : Integrable (fun ω => ⨆ v : ↥(ν j), f v ω) P :=
      integrable_ciSup_fin (fun v : ↥(ν j) => hr.measurable_eval v) fun v => hf.integrable v
    have hpt : ∀ ω, fmax f ω - ⨆ v : ↥(ν j), f v ω ≤
        (∑ i, L i ω) / (2 * (gridPts d a b j : ℝ)) := by
      intro ω
      rw [hν_def]
      exact ciSup_sub_ciSup_midGrid_le hmpos (hLtot0 ω) (hLip ω)
    calc ∫ ω, (fmax f ω - ⨆ v : ↥(ν j), f v ω) ∂P
        ≤ ∫ ω, (∑ i, L i ω) / (2 * (gridPts d a b j : ℝ)) ∂P :=
          integral_mono (hfm.sub hfv) (hLtot_int.div_const _) hpt
      _ = (∫ ω, (∑ i, L i ω) ∂P) / (2 * (gridPts d a b j : ℝ)) := integral_div _ _
      _ ≤ d * a * b * √Real.pi / 2 / (2 * (gridPts d a b j : ℝ)) :=
          div_le_div_of_nonneg_right hLtot_exp (by linarith)
      _ ≤ 1 / (2 * (((j : ℕ) : ℝ) + 1) ^ 2) := gridSize_bound hab j
  have hβ' : ∀ j : Fin n, 2 * Real.log ((((j : ℕ) : ℝ) + 1) ^ 2 * (ν j).card) ≤ β j := fun j => by
    rw [hν_def]
    exact (two_mul_log_card_midGrid_le_betaPaper hab j).trans (hβ j)
  exact hd.bayesSimpleRegret_le_ucb' hk hη hk1 hkm hr hf hε hind hρ hn hG hGb hfmm hν hgrid hβ'
    hB hucb hq hξ0 hξ hΨ

end IsAdaptiveDesign

/-! ### Restriction of a process on `ℝ^d` to the cube -/

section Restrict

variable {T : Type} {Γ : Type*} [MeasurableSpace Γ]

omit mΩ in
theorem IsPSDKernel.restrict {k : T → T → ℝ} (hk : IsPSDKernel k) (s : Set T) :
    IsPSDKernel fun x y : s => k x y :=
  fun A => hk fun i => (A i : T)

theorem IsCenteredGP.restrict {f : T → Ω → ℝ} {k : T → T → ℝ} (hf : IsCenteredGP f k P)
    (s : Set T) : IsCenteredGP (fun x : s => f x) (fun x y : s => k x y) P where
  meas x := hf.meas x
  isGaussianProcess := hf.isGaussianProcess.restrict s
  mean x := hf.mean x
  cov x y := hf.cov x y

theorem IsRepr.restrict [MeasurableSpace T] {f : T → Ω → ℝ} {ξ : Ω → Γ} {F : T → Γ → ℝ}
    (hr : IsRepr f ξ F) (s : Set T) : IsRepr (fun x : s => f x) ξ fun x : s => F x where
  meas_ξ := hr.meas_ξ
  meas_F := hr.meas_F.comp (measurable_subtypeVal.prodMap measurable_id)
  eq x ω := hr.eq x ω

end Restrict

/-- **Theorem 2 on the unit cube, with Assumption 8 in derivative form.**  The Gaussian process
`f ~ GP(0, k)` lives on `ℝ^d`; its sample paths are differentiable on the cube with
`sup_{x ∈ [0,1]^d} |∂f/∂xᵢ(x)| ≤ Lᵢ` and `P(Lᵢ > J) ≤ a e^{−(J/b)²}` (Assumption 8); the design
takes values in the cube.  The conclusion is that of `bayesSimpleRegret_le_ucb_cube`. -/
theorem IsAdaptiveDesign.bayesSimpleRegret_le_ucb_cube_of_fderiv {Γ : Type*} [MeasurableSpace Γ]
    {n : ℕ}
    {f : (Fin d → ℝ) → Ω → ℝ} {k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {η : ℝ} {ξ : Ω → Γ}
    {F : (Fin d → ℝ) → Γ → ℝ} {ε : Fin n → Ω → ℝ} {S : Fin n → Finset (Fin n)}
    {ρ : (j : Fin n) → (↥(S j) → Cube d) → (↥(S j) → ℝ) → Cube d} {x : Fin n → Ω → Cube d}
    {y : Fin n → Ω → ℝ}
    (hk : IsPSDKernel k) (hη : 0 < η) (hk1 : ∀ x, k x x ≤ 1)
    (hkm : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => k p.1 p.2)
    (hr : IsRepr f ξ F) (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P)
    (hind : IndepFun ξ (obsVec ε) P) (hd : IsAdaptiveDesign (fun x : Cube d => f x) ε S ρ x y)
    (hρ : ∀ j, Measurable fun p : (↥(S j) → Cube d) × (↥(S j) → ℝ) => ρ j p.1 p.2) (hn : 0 < n)
    (hdiff : ∀ ω, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, DifferentiableAt ℝ (fun x => f x ω) x)
    {L : Fin d → Ω → ℝ} (hLm : ∀ i, Measurable (L i)) (hL0 : ∀ i ω, 0 ≤ L i ω)
    (hL : ∀ ω i, ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |fderiv ℝ (fun x => f x ω) x (Pi.single i 1)| ≤ L i ω)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (htail : ∀ i (J : ℝ), 0 ≤ J →
      P {ω | J < L i ω} ≤ ENNReal.ofReal (a * Real.exp (-(J / b) ^ 2)))
    (hab : 1 ≤ d * a * b * √Real.pi)
    {β : Fin n → ℝ} (hβ : ∀ j : Fin n, betaPaper d a b j ≤ β j)
    {B : ℝ} (hB : ∀ j, β j ≤ B) (hucb : IsUCBDesign (fun x y : Cube d => k x y) η β S x y)
    {q : ℕ} (hq : ∀ j, (Finset.Iio j \ S j).card < q) {ξq : ℝ} (hξ0 : 0 < ξq)
    (hξ : IsInfoGainBound (fun x y : Cube d => k x y) η q ξq) {Ψ : ℝ}
    (hΨ : ∀ a : Fin n → Cube d, infoGain (fun x y : Cube d => k x y) a η ≤ Ψ) :
    bayesSimpleRegret (fun x : Cube d => f x) x P ≤
      (Real.pi ^ 2 / 12 + Real.pi ^ 2 / (6 * √(2 * Real.pi))) / n +
        √(2 * ξq * B * Ψ / (n * Real.log (1 + (η ^ 2)⁻¹))) :=
  hd.bayesSimpleRegret_le_ucb_cube (hk.restrict _) hη (fun x => hk1 x)
    (hkm.comp (measurable_subtypeVal.prodMap measurable_subtypeVal)) (hr.restrict _)
    (hf.restrict _) hε hind hρ hn hLm hL0
    (fun ω x x' => abs_sub_le_sum_mul_norm_of_fderiv (hdiff ω) (hL ω) x.property x'.property)
    ha hb htail hab hβ hB hucb hq hξ0 hξ hΨ

end GP

end
