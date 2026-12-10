import AsyncBO.GP.Cube

/-!
# Random completion schedules (rung 8)

In asynchronous Bayesian optimisation the completion schedule `S` (which evaluations have
completed when step `j` is chosen) is random: it is determined by the evaluation times, which are
assumed independent of the objective and of the observation noise.  Theorem 2 for a random
schedule follows from the fixed-schedule theorem by conditioning on `S = s`:

* under `P[|S = s]` the law of `(ξ, ε)` is unchanged (`map_cond_eq_of_indep`), so the Gaussian
  process, white noise, independence and tail hypotheses transfer (`IsCenteredGP.of_map_eq`,
  `IsWhiteNoise.of_map_eq`, `IndepFun.of_map_prodMk_eq`);
* the design driven by the fixed schedule `s` (`canonX`, `canonY`: the fixed points of the
  causal recursion) agrees with the actual design on `{S = s}` (`canon_eq_of_schedule_eq`);
* `BSR(n) = Σ_s P(S = s) · BSR(n | S = s) ≤ bound`.

The main result is `bayesSimpleRegret_le_ucb_cube_random`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace GP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P P' : Measure Ω}
variable {X : Type} [MeasurableSpace X] {Γ : Type*} [MeasurableSpace Γ]

/-! ### The hypotheses depend only on the law of `(ξ, ε)` -/

section LawTransfer

theorem integral_comp_eq_of_map_eq {ξ : Ω → Γ} (hξ : Measurable ξ) {g : Γ → ℝ} (hg : Measurable g)
    (heq : P'.map ξ = P.map ξ) : ∫ ω, g (ξ ω) ∂P' = ∫ ω, g (ξ ω) ∂P := by
  rw [← integral_map hξ.aemeasurable hg.aestronglyMeasurable,
    ← integral_map hξ.aemeasurable hg.aestronglyMeasurable, heq]

theorem hasGaussianLaw_of_map_eq {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] {Y : Ω → E} (hY : Measurable Y) (h : HasGaussianLaw Y P)
    (heq : P'.map Y = P.map Y) : HasGaussianLaw Y P' where
  aemeasurable := hY.aemeasurable
  isGaussian_map := by rw [heq]; exact h.isGaussian_map

/-- A centred Gaussian process represented through `ξ` stays one under any measure giving `ξ`
the same law. -/
theorem IsCenteredGP.of_map_eq {F : X → Γ → ℝ} {ξ : Ω → Γ} {k : X → X → ℝ} (hξ : Measurable ξ)
    (hF : Measurable fun p : X × Γ => F p.1 p.2) (hf : IsCenteredGP (fun x ω => F x (ξ ω)) k P)
    (heq : P'.map ξ = P.map ξ) : IsCenteredGP (fun x ω => F x (ξ ω)) k P' where
  meas x := hf.meas x
  isGaussianProcess := ⟨fun I => by
    have hm : Measurable fun γ : Γ => I.restrict fun x => F x γ :=
      measurable_pi_iff.2 fun i => (Measurable.of_uncurry_left (f := F) hF : Measurable (F i))
    refine hasGaussianLaw_of_map_eq (hm.comp hξ) (hf.isGaussianProcess.hasGaussianLaw I) ?_
    change P'.map ((fun γ : Γ => I.restrict fun x => F x γ) ∘ ξ) =
      P.map ((fun γ : Γ => I.restrict fun x => F x γ) ∘ ξ)
    rw [← Measure.map_map hm hξ, ← Measure.map_map hm hξ, heq]⟩
  mean x :=
    (integral_comp_eq_of_map_eq hξ (Measurable.of_uncurry_left (f := F) hF) heq).trans (hf.mean x)
  cov x y := by
    have hFx : Measurable (F x) := Measurable.of_uncurry_left (f := F) hF
    have hFy : Measurable (F y) := Measurable.of_uncurry_left (f := F) hF
    have hmx : ∫ ω, F x (ξ ω) ∂P' = ∫ ω, F x (ξ ω) ∂P := integral_comp_eq_of_map_eq hξ hFx heq
    have hmy : ∫ ω, F y (ξ ω) ∂P' = ∫ ω, F y (ξ ω) ∂P := integral_comp_eq_of_map_eq hξ hFy heq
    rw [← hf.cov x y]
    simp only [covariance]
    rw [hmx, hmy]
    exact integral_comp_eq_of_map_eq hξ
      (g := fun γ => (F x γ - ∫ ω, F x (ξ ω) ∂P) * (F y γ - ∫ ω, F y (ξ ω) ∂P))
      ((hFx.sub measurable_const).mul (hFy.sub measurable_const)) heq

/-- White noise stays white noise under any measure giving the noise vector the same law. -/
theorem IsWhiteNoise.of_map_eq {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → Ω → ℝ} {η : ℝ}
    (hε : IsWhiteNoise ε η P) (heq : P'.map (obsVec ε) = P.map (obsVec ε)) :
    IsWhiteNoise ε η P' where
  meas := hε.meas
  hasGaussianLaw :=
    hasGaussianLaw_of_map_eq (measurable_pi_iff.2 hε.meas) hε.hasGaussianLaw heq
  mean i := by
    have hεm : Measurable (obsVec ε) := measurable_pi_iff.2 hε.meas
    exact (integral_comp_eq_of_map_eq hεm (g := fun v : ι → ℝ => v i) (measurable_pi_apply i)
      heq).trans (hε.mean i)
  cov i j := by
    have hεm : Measurable (obsVec ε) := measurable_pi_iff.2 hε.meas
    have hmi : ∫ ω, ε i ω ∂P' = ∫ ω, ε i ω ∂P :=
      integral_comp_eq_of_map_eq hεm (g := fun v : ι → ℝ => v i) (measurable_pi_apply i) heq
    have hmj : ∫ ω, ε j ω ∂P' = ∫ ω, ε j ω ∂P :=
      integral_comp_eq_of_map_eq hεm (g := fun v : ι → ℝ => v j) (measurable_pi_apply j) heq
    rw [← hε.cov i j]
    simp only [covariance]
    rw [hmi, hmj]
    exact integral_comp_eq_of_map_eq hεm
      (g := fun v : ι → ℝ => (v i - ∫ ω, ε i ω ∂P) * (v j - ∫ ω, ε j ω ∂P))
      (((measurable_pi_apply i).sub measurable_const).mul
        ((measurable_pi_apply j).sub measurable_const)) heq

/-- Independence depends only on the joint law. -/
theorem IndepFun.of_map_prodMk_eq [IsFiniteMeasure P] [IsFiniteMeasure P'] {β β' : Type*}
    [MeasurableSpace β] [MeasurableSpace β'] {g : Ω → β} {h : Ω → β'} (hg : Measurable g)
    (hh : Measurable h) (hind : IndepFun g h P)
    (heq : P'.map (fun ω => (g ω, h ω)) = P.map fun ω => (g ω, h ω)) : IndepFun g h P' := by
  have h1 : P'.map g = P.map g := by
    rw [← Measure.fst_map_prodMk hg hh, ← Measure.fst_map_prodMk (μ := P) hg hh, heq]
  have h2 : P'.map h = P.map h := by
    rw [← Measure.snd_map_prodMk hg hh, ← Measure.snd_map_prodMk (μ := P) hg hh, heq]
  rw [indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable] at hind ⊢
  rw [heq, h1, h2]
  exact hind

/-- Conditioning on an event independent of `g` does not change the law of `g`. -/
theorem map_cond_eq_of_indep {Δ : Type*} [MeasurableSpace Δ] [IsFiniteMeasure P] {g : Ω → Δ}
    (hg : Measurable g) {E : Set Ω} (hE : MeasurableSet E) (hE0 : P E ≠ 0)
    (hind : ∀ A, MeasurableSet A → P (E ∩ g ⁻¹' A) = P E * P (g ⁻¹' A)) :
    (P[|E]).map g = P.map g := by
  ext A hA
  rw [Measure.map_apply hg hA, Measure.map_apply hg hA, cond_apply hE P, hind A hA, ← mul_assoc,
    ENNReal.inv_mul_cancel hE0 (measure_ne_top P E), one_mul]

theorem restrict_eq_smul_cond [IsFiniteMeasure P] {E : Set Ω} (hE0 : P E ≠ 0) :
    P.restrict E = P E • P[|E] := by
  change P.restrict E = P E • ((P E)⁻¹ • P.restrict E)
  rw [smul_smul, ENNReal.mul_inv_cancel hE0 (measure_ne_top P E), one_smul]

end LawTransfer

/-! ### The design driven by a fixed schedule -/

/-- A completion schedule for `n` steps. -/
abbrev Schedule (n : ℕ) : Type := Fin n → Finset (Fin n)

section Canonical

variable [Nonempty X] {n : ℕ}
variable (ρ : (s : Schedule n) → (j : Fin n) → (↥(s j) → X) → (↥(s j) → ℝ) → X) (s : Schedule n)

/-- One step of the full design recursion at observations `v`. -/
def designUpdFull (v : Fin n → ℝ) (xv : Fin n → X) : Fin n → X :=
  fun j => ρ s j (fun i : ↥(s j) => xv i) (fun i : ↥(s j) => v i)

omit [MeasurableSpace X] [Nonempty X] in
theorem isCausal_designUpdFull (hS : IsSchedule s) (v : Fin n → ℝ) :
    IsCausal (designUpdFull ρ s v) := by
  intro j xv xv' h
  simp only [designUpdFull]
  congr 1
  funext i
  exact h i (hS.lt_of_mem j i i.property)

/-- The design of all `n` steps as a function of all `n` observations. -/
def designFull (v : Fin n → ℝ) : Fin n → X :=
  causalFix (designUpdFull ρ s v) fun _ => Classical.arbitrary X

omit [MeasurableSpace X] in
theorem designFull_apply (hS : IsSchedule s) (v : Fin n → ℝ) (j : Fin n) :
    designFull ρ s v j =
      ρ s j (fun i : ↥(s j) => designFull ρ s v i) (fun i : ↥(s j) => v i) :=
  (congrFun ((isCausal_designUpdFull ρ s hS v).causalFix_fixed _) j).symm

omit [MeasurableSpace X] in
theorem isCausal_designFull (hS : IsSchedule s) : IsCausal (designFull ρ s) := by
  intro j
  refine (wellFounded_lt (α := Fin n)).induction
    (C := fun j => ∀ v v' : Fin n → ℝ, (∀ l < j, v l = v' l) →
      designFull ρ s v j = designFull ρ s v' j) j fun j ih v v' h => ?_
  rw [designFull_apply ρ s hS, designFull_apply ρ s hS]
  congr 1
  · funext i
    exact ih i (hS.lt_of_mem j i i.property) v v' fun m hm =>
      h m (hm.trans (hS.lt_of_mem j i i.property))
  · funext i
    exact h i (hS.lt_of_mem j i i.property)

variable (F : X → Γ → ℝ)

/-- The observations driven by `(γ, e)`: the fixed point of `y = e + F(designFull y, γ)`. -/
def canonObs (γ : Γ) (e : Fin n → ℝ) : Fin n → ℝ :=
  causalFix (fun z => e + fun j => F (designFull ρ s z j) γ) 0

omit [MeasurableSpace X] [MeasurableSpace Γ] in
theorem canonObs_fixed (hS : IsSchedule s) (γ : Γ) (e : Fin n → ℝ) :
    canonObs ρ s F γ e = e + fun j => F (designFull ρ s (canonObs ρ s F γ e) j) γ := by
  have hc : IsCausal fun z : Fin n → ℝ => fun j => F (designFull ρ s z j) γ :=
    fun i z z' h => by simp only [isCausal_designFull ρ s hS i z z' h]
  exact ((hc.add_left e).causalFix_fixed 0).symm

variable (ξ : Ω → Γ) (ε : Fin n → Ω → ℝ)

/-- The design of the fixed schedule `s`, driven by `(ξ, ε)`. -/
def canonX (j : Fin n) (ω : Ω) : X := designFull ρ s (canonObs ρ s F (ξ ω) (obsVec ε ω)) j

/-- The observations of the fixed schedule `s`, driven by `(ξ, ε)`. -/
def canonY (j : Fin n) (ω : Ω) : ℝ := canonObs ρ s F (ξ ω) (obsVec ε ω) j

omit mΩ [MeasurableSpace X] [MeasurableSpace Γ] in
theorem canonY_eq (hS : IsSchedule s) (j : Fin n) (ω : Ω) :
    canonY ρ s F ξ ε j ω = F (canonX ρ s F ξ ε j ω) (ξ ω) + ε j ω := by
  have h := congrFun (canonObs_fixed ρ s F hS (ξ ω) (obsVec ε ω)) j
  simp only [Pi.add_apply] at h
  rw [canonY, canonX, h, add_comm]

omit mΩ [MeasurableSpace Γ] in
theorem isAdaptiveDesign_canon (hS : IsSchedule s)
    (hρ : ∀ j, Measurable fun p : (↥(s j) → X) × (↥(s j) → ℝ) => ρ s j p.1 p.2) :
    IsAdaptiveDesign (fun x ω => F x (ξ ω)) ε s (ρ s) (canonX ρ s F ξ ε) (canonY ρ s F ξ ε) where
  lt_of_mem := hS.lt_of_mem
  mono := hS.mono
  meas_ρ j _ := Measurable.of_uncurry_left (f := ρ s j) (hρ j)
  x_eq j _ := designFull_apply ρ s hS _ j
  y_eq j ω := canonY_eq ρ s F ξ ε hS j ω

omit mΩ [MeasurableSpace X] [MeasurableSpace Γ] in
/-- On the event `{S = s}` the design of the fixed schedule `s` is the actual design. -/
theorem canon_eq_of_schedule_eq {S : Ω → Schedule n} (hS : ∀ ω, IsSchedule (S ω))
    {x : Fin n → Ω → X} {y : Fin n → Ω → ℝ}
    (hx_eq : ∀ j ω, x j ω = ρ (S ω) j (fun i : ↥(S ω j) => x i ω) (fun i : ↥(S ω j) => y i ω))
    (hy_eq : ∀ j ω, y j ω = F (x j ω) (ξ ω) + ε j ω) {ω : Ω} (hs : S ω = s) (j : Fin n) :
    canonX ρ s F ξ ε j ω = x j ω ∧ canonY ρ s F ξ ε j ω = y j ω := by
  subst hs
  refine (wellFounded_lt (α := Fin n)).induction
    (C := fun j => canonX ρ (S ω) F ξ ε j ω = x j ω ∧ canonY ρ (S ω) F ξ ε j ω = y j ω) j
    fun j ih => ?_
  have hx : canonX ρ (S ω) F ξ ε j ω = x j ω := by
    rw [hx_eq j ω, canonX, designFull_apply ρ (S ω) (hS ω)]
    congr 1
    · funext i
      exact (ih i ((hS ω).lt_of_mem j i i.property)).1
    · funext i
      exact (ih i ((hS ω).lt_of_mem j i i.property)).2
  exact ⟨hx, by rw [canonY_eq ρ (S ω) F ξ ε (hS ω), hx, hy_eq j ω]⟩

end Canonical

/-! ### Theorem 2 on the unit cube with a random completion schedule -/

/-- **Theorem 2 (Bound on `BSR(n)` for asynchronous UCB) on the unit cube with a random
completion schedule.**  The schedule `S : Ω → Schedule n` is independent of `(ξ, ε)` (hence of
the objective and the noise), each of its values is a completion schedule with at most `q − 1`
pending evaluations, and the design follows the UCB rule `ρ` with the realised schedule.  The
other hypotheses are those of `bayesSimpleRegret_le_ucb_cube`, with the Lipschitz constants
`Λᵢ ∘ ξ` functionals of the objective.  Then

  `BSR(n) ≤ (π²/12 + π²/(6 √(2π))) / n + √(2 ξ_q B Ψ_n / (n log(1 + η⁻²)))`. -/
theorem bayesSimpleRegret_le_ucb_cube_random {d n : ℕ} {f : Cube d → Ω → ℝ}
    {k : Cube d → Cube d → ℝ} {η : ℝ} {ξ : Ω → Γ} {F : Cube d → Γ → ℝ} {ε : Fin n → Ω → ℝ}
    {S : Ω → Schedule n}
    {ρ : (s : Schedule n) → (j : Fin n) → (↥(s j) → Cube d) → (↥(s j) → ℝ) → Cube d}
    {x : Fin n → Ω → Cube d} {y : Fin n → Ω → ℝ}
    (hk : IsPSDKernel k) (hη : 0 < η) (hk1 : ∀ x, k x x ≤ 1)
    (hkm : Measurable fun p : Cube d × Cube d => k p.1 p.2)
    (hr : IsRepr f ξ F) (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P)
    (hind : IndepFun ξ (obsVec ε) P)
    (hSm : ∀ s, MeasurableSet {ω | S ω = s})
    (hSind : ∀ s (A : Set (Γ × (Fin n → ℝ))), MeasurableSet A →
      P ({ω | S ω = s} ∩ (fun ω => (ξ ω, obsVec ε ω)) ⁻¹' A) =
        P {ω | S ω = s} * P ((fun ω => (ξ ω, obsVec ε ω)) ⁻¹' A))
    (hS : ∀ ω, IsSchedule (S ω))
    (hρ : ∀ (s : Schedule n) (j : Fin n),
      Measurable fun p : (↥(s j) → Cube d) × (↥(s j) → ℝ) => ρ s j p.1 p.2)
    (hx_eq : ∀ j ω, x j ω = ρ (S ω) j (fun i : ↥(S ω j) => x i ω) (fun i : ↥(S ω j) => y i ω))
    (hy_eq : ∀ j ω, y j ω = f (x j ω) ω + ε j ω) (hn : 0 < n)
    {Λ : Fin d → Γ → ℝ} (hΛ : ∀ i, Measurable (Λ i)) (hΛ0 : ∀ i γ, 0 ≤ Λ i γ)
    (hLip : ∀ ω (x x' : Cube d),
      |f x ω - f x' ω| ≤ (∑ i, Λ i (ξ ω)) * ‖(x : Fin d → ℝ) - x'‖)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (htail : ∀ i (J : ℝ), 0 ≤ J →
      P {ω | J < Λ i (ξ ω)} ≤ ENNReal.ofReal (a * Real.exp (-(J / b) ^ 2)))
    (hab : 1 ≤ d * a * b * √Real.pi)
    {β : Fin n → ℝ} (hβ : ∀ j : Fin n, betaPaper d a b j ≤ β j) {B : ℝ} (hB : ∀ j, β j ≤ B)
    (hucbρ : ∀ (s : Schedule n) (j : Fin n) (xv : ↥(s j) → Cube d) (v : ↥(s j) → ℝ) x',
      ucb k η xv v (β j) x' ≤ ucb k η xv v (β j) (ρ s j xv v))
    {q : ℕ} (hq : ∀ ω j, (Finset.Iio j \ S ω j).card < q) {ξq : ℝ} (hξ0 : 0 < ξq)
    (hξ : IsInfoGainBound k η q ξq) {Ψ : ℝ} (hΨ : ∀ a : Fin n → Cube d, infoGain k a η ≤ Ψ) :
    bayesSimpleRegret f x P ≤
      (Real.pi ^ 2 / 12 + Real.pi ^ 2 / (6 * √(2 * Real.pi))) / n +
        √(2 * ξq * B * Ψ / (n * Real.log (1 + (η ^ 2)⁻¹))) := by
  have hP := hf.isProbabilityMeasure
  have hξm := hr.meas_ξ
  have hεm : Measurable (obsVec ε) := measurable_pi_iff.2 hε.meas
  have hgm : Measurable fun ω => (ξ ω, obsVec ε ω) := hξm.prodMk hεm
  have hfF : f = fun x ω => F x (ξ ω) := funext fun x => funext fun ω => hr.eq x ω
  have hy_eq' : ∀ j ω, y j ω = F (x j ω) (ξ ω) + ε j ω := fun j ω => by rw [hy_eq j ω, hr.eq]
  obtain ⟨R, hR_def⟩ : ∃ R : Ω → ℝ, R = fun ω => fmax f ω - ⨆ j, f (x j ω) ω := ⟨_, rfl⟩
  obtain ⟨bound, hbound_def⟩ : ∃ bound : ℝ, bound =
      (Real.pi ^ 2 / 12 + Real.pi ^ 2 / (6 * √(2 * Real.pi))) / n +
        √(2 * ξq * B * Ψ / (n * Real.log (1 + (η ^ 2)⁻¹))) := ⟨_, rfl⟩
  -- the bound under `P[|S = s]`
  have key : ∀ s : Schedule n, P {ω | S ω = s} ≠ 0 →
      Integrable R (P[|{ω | S ω = s}]) ∧ ∫ ω, R ω ∂P[|{ω | S ω = s}] ≤ bound := by
    intro s hs0
    have hE := hSm s
    have hPs : IsProbabilityMeasure (P[|{ω | S ω = s}]) := cond_isProbabilityMeasure hs0
    have hlaw : (P[|{ω | S ω = s}]).map (fun ω => (ξ ω, obsVec ε ω)) =
        P.map fun ω => (ξ ω, obsVec ε ω) :=
      map_cond_eq_of_indep hgm hE hs0 (hSind s)
    have hlawξ : (P[|{ω | S ω = s}]).map ξ = P.map ξ := by
      rw [← Measure.fst_map_prodMk hξm hεm, ← Measure.fst_map_prodMk (μ := P) hξm hεm, hlaw]
    have hlawε : (P[|{ω | S ω = s}]).map (obsVec ε) = P.map (obsVec ε) := by
      rw [← Measure.snd_map_prodMk hξm hεm, ← Measure.snd_map_prodMk (μ := P) hξm hεm, hlaw]
    -- transferred hypotheses
    have hf' : IsCenteredGP f k (P[|{ω | S ω = s}]) := by
      rw [hfF]
      exact IsCenteredGP.of_map_eq hξm hr.meas_F (hfF ▸ hf) hlawξ
    have hε' : IsWhiteNoise ε η (P[|{ω | S ω = s}]) := hε.of_map_eq hlawε
    have hind' : IndepFun ξ (obsVec ε) (P[|{ω | S ω = s}]) :=
      IndepFun.of_map_prodMk_eq hξm hεm hind hlaw
    have htail' : ∀ i (J : ℝ), 0 ≤ J → (P[|{ω | S ω = s}]) {ω | J < Λ i (ξ ω)} ≤
        ENNReal.ofReal (a * Real.exp (-(J / b) ^ 2)) := by
      intro i J hJ
      have hA : MeasurableSet {γ | J < Λ i γ} := measurableSet_lt measurable_const (hΛ i)
      calc (P[|{ω | S ω = s}]) {ω | J < Λ i (ξ ω)}
          = (P[|{ω | S ω = s}]).map ξ {γ | J < Λ i γ} := by rw [Measure.map_apply hξm hA]; rfl
        _ = P.map ξ {γ | J < Λ i γ} := by rw [hlawξ]
        _ = P {ω | J < Λ i (ξ ω)} := by rw [Measure.map_apply hξm hA]; rfl
        _ ≤ _ := htail i J hJ
    -- the schedule `s` is realised
    obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, S ω₀ = s := by
      by_contra h
      apply hs0
      have : {ω | S ω = s} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ω hω => h ⟨ω, hω⟩
      rw [this, measure_empty]
    have hSs : IsSchedule s := hω₀ ▸ hS ω₀
    have hq' : ∀ j, (Finset.Iio j \ s j).card < q := fun j => hω₀ ▸ hq ω₀ j
    -- the design of the fixed schedule `s`
    have hd' : IsAdaptiveDesign f ε s (ρ s) (canonX ρ s F ξ ε) (canonY ρ s F ξ ε) := by
      rw [hfF]
      exact isAdaptiveDesign_canon ρ s F ξ ε hSs (hρ s)
    have hucb' : IsUCBDesign k η β s (canonX ρ s F ξ ε) (canonY ρ s F ξ ε) := by
      intro j ω x'
      rw [hd'.x_eq j ω]
      exact hucbρ s j _ _ x'
    have hLm' : ∀ i, Measurable fun ω => Λ i (ξ ω) := fun i => (hΛ i).comp hξm
    have hL0' : ∀ i ω, 0 ≤ Λ i (ξ ω) := fun i ω => hΛ0 i (ξ ω)
    have hbound := hd'.bayesSimpleRegret_le_ucb_cube hk hη hk1 hkm hr hf' hε' hind' (hρ s) hn
      (L := fun i ω => Λ i (ξ ω)) hLm' hL0' hLip ha hb htail' hab hβ hB hucb' hq' hξ0 hξ hΨ
    have hint := hd'.integrable_regret_cube hr hf' hε' (hρ s) hn (L := fun i ω => Λ i (ξ ω))
      hLm' hL0' hLip ha hb htail'
    -- on `{S = s}` the canonical design is the actual one
    have hae : (fun ω => fmax f ω - ⨆ j, f (canonX ρ s F ξ ε j ω) ω) =ᵐ[P[|{ω | S ω = s}]] R := by
      filter_upwards [ae_cond_mem hE] with ω hω
      have hc : ∀ j, canonX ρ s F ξ ε j ω = x j ω := fun j =>
        (canon_eq_of_schedule_eq ρ s F ξ ε hS hx_eq hy_eq' hω j).1
      rw [hR_def]
      simp only [hc]
    refine ⟨hint.congr hae, ?_⟩
    rw [← integral_congr_ae hae, hbound_def]
    exact hbound
  -- the events `{S = s}` partition `Ω`
  have hdisj : Pairwise (Function.onFun Disjoint fun s : Schedule n => {ω | S ω = s}) :=
    fun s t hst =>
      (Set.disjoint_left.2 fun ω (hs : S ω = s) (ht : S ω = t) => hst (hs.symm.trans ht) :
        Disjoint {ω | S ω = s} {ω | S ω = t})
  have hunion : (⋃ s : Schedule n, {ω | S ω = s}) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun ω => ⟨S ω, rfl⟩
  have hintOn : ∀ s, IntegrableOn R {ω | S ω = s} P := by
    intro s
    by_cases hs0 : P {ω | S ω = s} = 0
    · rw [IntegrableOn, Measure.restrict_eq_zero.2 hs0]
      exact integrable_zero_measure
    · rw [IntegrableOn, restrict_eq_smul_cond hs0]
      exact (key s hs0).1.smul_measure (measure_ne_top _ _)
  have hdecomp : ∫ ω, R ω ∂P = ∑ s : Schedule n, ∫ ω in {ω | S ω = s}, R ω ∂P := by
    rw [← integral_iUnion_fintype hSm hdisj hintOn, hunion, Measure.restrict_univ]
  have hpiece : ∀ s : Schedule n,
      ∫ ω in {ω | S ω = s}, R ω ∂P ≤ (P {ω | S ω = s}).toReal * bound := by
    intro s
    by_cases hs0 : P {ω | S ω = s} = 0
    · rw [Measure.restrict_eq_zero.2 hs0, integral_zero_measure, hs0, ENNReal.toReal_zero,
        zero_mul]
    · rw [restrict_eq_smul_cond hs0, integral_smul_measure, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (key s hs0).2 ENNReal.toReal_nonneg
  have hsum : ∑ s : Schedule n, (P {ω | S ω = s}).toReal = 1 := by
    have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Schedule n)))
        fun s : Schedule n => {ω | S ω = s} := fun s _ t _ hst => hdisj hst
    have hbu : (⋃ s ∈ (Finset.univ : Finset (Schedule n)), {ω | S ω = s}) = Set.univ := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using hunion
    rw [← ENNReal.toReal_sum fun s _ => measure_ne_top _ _,
      ← measure_biUnion_finset hpd fun s _ => hSm s, hbu, measure_univ, ENNReal.toReal_one]
  calc bayesSimpleRegret f x P = ∫ ω, R ω ∂P := by rw [hR_def]; rfl
    _ = ∑ s : Schedule n, ∫ ω in {ω | S ω = s}, R ω ∂P := hdecomp
    _ ≤ ∑ s : Schedule n, (P {ω | S ω = s}).toReal * bound :=
        Finset.sum_le_sum fun s _ => hpiece s
    _ = bound := by rw [← Finset.sum_mul, hsum, one_mul]
    _ = _ := hbound_def

end GP

end
