import AsyncBO.GP.Model
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Adaptive conditioning on a finite grid

Rung 2b of the formalisation.  In the asynchronous algorithm the locations `x_i` are not fixed
in advance: `x_j` is chosen by a measurable rule `ρ j` from the data `D_j = (x_i, y_i)_{i ∈ S j}`
completed before step `j` is dispatched, and `y_j = f (x_j) + ε_j`.  The paper (like every
Bayesian-optimisation paper) then uses the *fixed-design* posterior formulas with the random
design plugged in, e.g. `𝔼[f(x_j) | D_j] = μ_{D_j}(x_j)`.  This file proves that this is
legitimate when the search space `X` is finite.

The argument avoids densities entirely.  For each candidate design `a : Fin n → X` let
`E a := {x_i = a_i for all i ≤ j}` (`designEvent`).  These events cover `Ω`, and on `E a`

* the adaptive observations coincide with the fixed-design observations `f (a i) + ε i`;
* the σ-algebras `σ(y_{S j})` and `σ(y^a_{S j})` have the same trace
  (`measurableSet_inter_comap_iff`), so by Mathlib's
  `condExp_ae_eq_restrict_of_measurableSpace_eq_on` the two conditional expectations agree
  a.e. on `E a`;
* the fixed-design conditional expectation is known from rungs 1 and 2a.

`condExp_ae_eq_of_cover` packages this localisation principle; the two main results are

* `IsAdaptiveDesign.condExp_eval_eq_postMean`: `𝔼[f(x_j) | σ(y_{S j})] = μ_{D_j}(x_j)` a.s.,
  the tower-property step (47) of the paper;
* `IsAdaptiveDesign.condExp_comp_adaptResid`: for bounded measurable `φ`,
  `𝔼[φ(f(x_j) − μ_{D_j}(x_j)) | σ(y_{S j})] = ∫ φ d𝒩(0, σ²_{D_j}(x_j))`, the conditional law
  used in Lemma 13 and the `A₂` term.

The only hypotheses on the schedule are `S j ⊆ {i < j}` and monotonicity `i ≤ j → S i ⊆ S j`,
which hold for any asynchronous scheme once steps are indexed in dispatch order.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory

noncomputable section

namespace GP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### Localisation of conditional expectations -/

omit mΩ in
/-- If two maps agree on `E`, the σ-algebras they generate have the same trace on `E`. -/
theorem measurableSet_inter_comap_iff {β : Type*} {mβ : MeasurableSpace β} {g g' : Ω → β}
    {E : Set Ω} (hE : MeasurableSet[mβ.comap g] E) (hE' : MeasurableSet[mβ.comap g'] E)
    (hgg' : ∀ ω ∈ E, g ω = g' ω) (t : Set Ω) :
    MeasurableSet[mβ.comap g] (E ∩ t) ↔ MeasurableSet[mβ.comap g'] (E ∩ t) := by
  have key : ∀ {g g' : Ω → β}, MeasurableSet[mβ.comap g] E → MeasurableSet[mβ.comap g'] E →
      (∀ ω ∈ E, g ω = g' ω) → MeasurableSet[mβ.comap g] (E ∩ t) →
      MeasurableSet[mβ.comap g'] (E ∩ t) := by
    intro g g' _ hE' hgg' h
    obtain ⟨s, hs, hst⟩ := MeasurableSpace.measurableSet_comap.1 h
    have : E ∩ t = E ∩ g' ⁻¹' s := by
      ext ω
      constructor
      · rintro ⟨hωE, hωt⟩
        refine ⟨hωE, ?_⟩
        have hω : ω ∈ g ⁻¹' s := by rw [hst]; exact ⟨hωE, hωt⟩
        simpa [Set.mem_preimage, hgg' ω hωE] using hω
      · rintro ⟨hωE, hωs⟩
        have hω : ω ∈ g ⁻¹' s := by simpa [Set.mem_preimage, hgg' ω hωE] using hωs
        have : ω ∈ E ∩ t := by rw [← hst]; exact hω
        exact ⟨hωE, this.2⟩
    rw [this]
    exact hE'.inter (MeasurableSpace.measurableSet_comap.2 ⟨s, hs, rfl⟩)
  exact ⟨key hE hE' hgg', key hE' hE fun ω hω => (hgg' ω hω).symm⟩

/-- **Localisation principle.**  Let `(E a)_a` be countably many `m`-measurable events covering
`Ω`, and for each `a` a σ-algebra `m' a` having the same trace as `m` on `E a`.  If `Fad = F a`
and `Ψad = Ψ a` on `E a`, and `μ[F a | m' a] = Ψ a` a.e., then `μ[Fad | m] = Ψad` a.e. -/
theorem condExp_ae_eq_of_cover {μ : Measure Ω} [IsFiniteMeasure μ] {α : Type*} [Countable α]
    {m : MeasurableSpace Ω} {m' : α → MeasurableSpace Ω} {E : α → Set Ω}
    {F : α → Ω → ℝ} {Fad : Ω → ℝ} {Ψ : α → Ω → ℝ} {Ψad : Ω → ℝ}
    (hm : m ≤ mΩ) (hm' : ∀ a, m' a ≤ mΩ)
    (hcover : ∀ ω, ∃ a, ω ∈ E a) (hE : ∀ a, MeasurableSet[m] (E a))
    (htrace : ∀ a t, MeasurableSet[m] (E a ∩ t) ↔ MeasurableSet[m' a] (E a ∩ t))
    (hFad : Integrable Fad μ) (hF : ∀ a, Integrable (F a) μ)
    (hF_eq : ∀ a, ∀ ω ∈ E a, Fad ω = F a ω) (hΨ_eq : ∀ a, ∀ ω ∈ E a, Ψad ω = Ψ a ω)
    (hcond : ∀ a, μ[F a | m' a] =ᵐ[μ] Ψ a) :
    μ[Fad | m] =ᵐ[μ] Ψad := by
  have hres : ∀ a, μ[Fad | m] =ᵐ[μ.restrict (E a)] Ψad := by
    intro a
    have hEm0 : MeasurableSet[mΩ] (E a) := hm _ (hE a)
    have h1 : μ[Fad | m] =ᵐ[μ.restrict (E a)] (μ.restrict (E a))[Fad | m] :=
      (condExp_restrict_ae_eq_restrict (μ := μ) hm (hE a) hFad).symm
    have hFF : Fad =ᵐ[μ.restrict (E a)] F a :=
      ((ae_restrict_iff' hEm0).2 (Filter.Eventually.of_forall (hF_eq a)) :
        ∀ᵐ ω ∂μ.restrict (E a), Fad ω = F a ω)
    have h2 : (μ.restrict (E a))[Fad | m] =ᵐ[μ.restrict (E a)] (μ.restrict (E a))[F a | m] :=
      condExp_congr_ae hFF
    have h3 : (μ.restrict (E a))[F a | m] =ᵐ[μ.restrict (E a)] μ[F a | m] :=
      condExp_restrict_ae_eq_restrict hm (hE a) (hF a)
    have h4 : μ[F a | m] =ᵐ[μ.restrict (E a)] μ[F a | m' a] :=
      condExp_ae_eq_restrict_of_measurableSpace_eq_on hm (hm' a) (hE a) (htrace a)
    have h5 : μ[F a | m' a] =ᵐ[μ.restrict (E a)] Ψ a := ae_restrict_of_ae (hcond a)
    have h6 : Ψ a =ᵐ[μ.restrict (E a)] Ψad :=
      ((ae_restrict_iff' hEm0).2 (Filter.Eventually.of_forall fun ω hω => (hΨ_eq a ω hω).symm) :
        ∀ᵐ ω ∂μ.restrict (E a), Ψ a ω = Ψad ω)
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  have h : ∀ a, ∀ᵐ ω ∂μ, ω ∈ E a → μ[Fad | m] ω = Ψad ω := fun a =>
    (ae_restrict_iff' (hm _ (hE a))).1
      (hres a : ∀ᵐ ω ∂μ.restrict (E a), μ[Fad | m] ω = Ψad ω)
  filter_upwards [ae_all_iff.2 h] with ω hω
  obtain ⟨a, ha⟩ := hcover ω
  exact hω a ha

/-! ### Compositions with finitely-valued random variables -/

section FiniteValued

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

theorem measurable_comp_fin [Countable α] {g : Ω → α} (hg : Measurable g) {h : α → Ω → ℝ}
    (hh : ∀ a, Measurable (h a)) : Measurable fun ω => h (g ω) ω :=
  (measurable_from_prod_countable_right (f := fun p : α × Ω => h p.1 p.2) hh).comp
    (hg.prodMk measurable_id)

theorem integrable_comp_fin {μ : Measure Ω} [Fintype α] {g : Ω → α} (hg : Measurable g)
    {h : α → Ω → ℝ} (hh : ∀ a, Integrable (h a) μ) : Integrable (fun ω => h (g ω) ω) μ := by
  have : (fun ω => h (g ω) ω) = fun ω => ∑ a, (g ⁻¹' {a}).indicator (h a) ω := by
    funext ω
    rw [Finset.sum_eq_single (g ω)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [this]
  exact integrable_finsetSum _ fun a _ => (hh a).indicator (hg (measurableSet_singleton a))

end FiniteValued

/-! ### Restricting noise and independence to a sub-design -/

section Restrict

variable {P : Measure Ω}

theorem IsWhiteNoise.restrict {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → Ω → ℝ} {η : ℝ}
    (hε : IsWhiteNoise ε η P) (s : Finset ι) : IsWhiteNoise (fun i : ↥s => ε i) η P where
  meas i := hε.meas i
  hasGaussianLaw := by
    let L : (ι → ℝ) →L[ℝ] (↥s → ℝ) :=
      ContinuousLinearMap.pi fun i : ↥s => (ContinuousLinearMap.proj (i : ι) : (ι → ℝ) →L[ℝ] ℝ)
    have hfun : (fun ω (i : ↥s) => ε i ω) = fun ω => L fun i => ε i ω := by
      funext ω i
      simp [L]
    rw [hfun]
    exact hε.hasGaussianLaw.map_fun L
  mean i := hε.mean i
  cov i j := by
    rw [hε.cov]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Subtype.ext h1) h2
    · exact absurd (congrArg Subtype.val h2) h1
    · rfl

theorem indepFun_path_restrict {X : Type*} {f : X → Ω → ℝ} {ι : Type} {ε : ι → Ω → ℝ}
    (hind : IndepFun (path f) (obsVec ε) P) (s : Finset ι) :
    IndepFun (path f) (obsVec fun i : ↥s => ε i) P :=
  hind.comp (φ := id) (ψ := fun v : ι → ℝ => fun i : ↥s => v i) measurable_id
    (measurable_pi_iff.2 fun i => measurable_pi_apply (i : ι))

end Restrict

/-! ### Adaptive designs -/

section Adaptive

variable {P : Measure Ω} {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {n : ℕ}

/-- An adaptive design with a deterministic completion schedule.  Step `j` is dispatched with
the data of the steps `S j` (all earlier, and `S` is monotone in dispatch order); its location
is `x j = ρ j (x_{S j}) (y_{S j})` for a measurable rule `ρ j`, and its observation is
`y j = f (x j) + ε j`. -/
structure IsAdaptiveDesign (f : X → Ω → ℝ) (ε : Fin n → Ω → ℝ) (S : Fin n → Finset (Fin n))
    (ρ : (j : Fin n) → (↥(S j) → X) → (↥(S j) → ℝ) → X) (x : Fin n → Ω → X)
    (y : Fin n → Ω → ℝ) : Prop where
  lt_of_mem : ∀ j, ∀ i ∈ S j, i < j
  mono : ∀ i j, i ≤ j → S i ⊆ S j
  meas_ρ : ∀ j b, Measurable (ρ j b)
  x_eq : ∀ j ω, x j ω = ρ j (fun i : ↥(S j) => x i ω) (fun i : ↥(S j) => y i ω)
  y_eq : ∀ j ω, y j ω = f (x j ω) ω + ε j ω

/-- The event that the locations decided by step `j` are given by the design `a`. -/
def designEvent (x : Fin n → Ω → X) (j : Fin n) (a : Fin n → X) : Set Ω :=
  {ω | ∀ i, i ≤ j → x i ω = a i}

/-- The adaptive residual `f(x_j) − μ_{D_j}(x_j)`. -/
def adaptResid (k : X → X → ℝ) (η : ℝ) (f : X → Ω → ℝ) (S : Fin n → Finset (Fin n))
    (x : Fin n → Ω → X) (y : Fin n → Ω → ℝ) (j : Fin n) : Ω → ℝ :=
  fun ω => f (x j ω) ω - postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) (x j ω)

namespace IsAdaptiveDesign

variable {f : X → Ω → ℝ} {ε : Fin n → Ω → ℝ} {S : Fin n → Finset (Fin n)}
  {ρ : (j : Fin n) → (↥(S j) → X) → (↥(S j) → ℝ) → X} {x : Fin n → Ω → X} {y : Fin n → Ω → ℝ}

omit mΩ [Fintype X] [MeasurableSingletonClass X] in
theorem y_eq_of_mem (hd : IsAdaptiveDesign f ε S ρ x y) {j : Fin n} {a : Fin n → X} {ω : Ω}
    (hω : ω ∈ designEvent x j a) {i : Fin n} (hi : i ≤ j) : y i ω = noisyObs f a ε i ω := by
  rw [hd.y_eq, hω i hi]; rfl

omit mΩ [Fintype X] [MeasurableSingletonClass X] in
/-- On `designEvent x j a`, the adaptive observations are the fixed-design observations. -/
theorem obsVec_eq_of_mem (hd : IsAdaptiveDesign f ε S ρ x y) {j : Fin n} {a : Fin n → X} {ω : Ω}
    (hω : ω ∈ designEvent x j a) :
    obsVec (fun i : ↥(S j) => y i) ω = obsVec (fun i : ↥(S j) => noisyObs f a ε i) ω :=
  funext fun i => hd.y_eq_of_mem hω (hd.lt_of_mem j i i.property).le

omit mΩ [Fintype X] [MeasurableSingletonClass X] in
/-- `designEvent x j a` is determined by the fixed-design observations: it is the event that
the rules `ρ i`, fed with the design `a` and the observations `f (a i) + ε i`, reproduce `a`. -/
theorem mem_designEvent_iff (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n) (a : Fin n → X)
    (ω : Ω) :
    ω ∈ designEvent x j a ↔ ∀ i, i ≤ j →
      ρ i (fun i' : ↥(S i) => a i') (fun i' : ↥(S i) => noisyObs f a ε i' ω) = a i := by
  constructor
  · intro hω i hi
    rw [← hω i hi, hd.x_eq]
    refine congrArg₂ (ρ i) (funext fun i' => ?_) (funext fun i' => ?_)
    · exact (hω i' ((hd.lt_of_mem i i' i'.property).trans_le hi).le).symm
    · exact (hd.y_eq_of_mem hω ((hd.lt_of_mem i i' i'.property).trans_le hi).le).symm
  · intro hρ i
    induction i using Fin.strong_induction_on with
    | h i ih =>
      intro hi
      rw [hd.x_eq, ← hρ i hi]
      refine congrArg₂ (ρ i) (funext fun i' => ?_) (funext fun i' => ?_)
      · exact ih i' (hd.lt_of_mem i i' i'.property)
          ((hd.lt_of_mem i i' i'.property).trans_le hi).le
      · rw [hd.y_eq, ih i' (hd.lt_of_mem i i' i'.property)
          ((hd.lt_of_mem i i' i'.property).trans_le hi).le]
        rfl

omit mΩ [Fintype X] [MeasurableSingletonClass X] in
theorem measurable_y_of_mem (j : Fin n) {i : Fin n} (hi : i ∈ S j) :
    Measurable[obsSigma fun i : ↥(S j) => y i] (y i) := by
  have h : Measurable[obsSigma fun i : ↥(S j) => y i] (obsVec fun i : ↥(S j) => y i) :=
    measurable_iff_comap_le.2 le_rfl
  exact (measurable_pi_apply (⟨i, hi⟩ : ↥(S j))).comp h

omit mΩ in
/-- Every location decided by step `j` is a function of the observations `y_{S j}`. -/
theorem measurable_x_of_le (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n) :
    ∀ i, i ≤ j → Measurable[obsSigma fun i : ↥(S j) => y i] (x i) := by
  intro i
  induction i using Fin.strong_induction_on with
  | h i ih =>
    intro hi
    have hx : x i = fun ω => Function.uncurry (ρ i)
        ((fun i' : ↥(S i) => x i' ω), (fun i' : ↥(S i) => y i' ω)) :=
      funext fun ω => hd.x_eq i ω
    have hpair : Measurable[obsSigma fun i : ↥(S j) => y i]
        fun ω => ((fun i' : ↥(S i) => x i' ω), (fun i' : ↥(S i) => y i' ω)) := by
      refine Measurable.prodMk ?_ ?_
      · exact (@measurable_pi_iff Ω (↥(S i)) (fun _ => X) (obsSigma fun i : ↥(S j) => y i) _ _).2
          fun i' => ih i' (hd.lt_of_mem i i' i'.property)
            ((hd.lt_of_mem i i' i'.property).trans_le hi).le
      · exact (@measurable_pi_iff Ω (↥(S i)) (fun _ => ℝ) (obsSigma fun i : ↥(S j) => y i) _ _).2
          fun i' => measurable_y_of_mem j (hd.mono i j hi i'.property)
    rw [hx]
    exact (measurable_from_prod_countable_right (f := Function.uncurry (ρ i))
      fun b => hd.meas_ρ i b).comp hpair

omit mΩ in
theorem measurableSet_designEvent (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n)
    (a : Fin n → X) : MeasurableSet[obsSigma fun i : ↥(S j) => y i] (designEvent x j a) := by
  have : designEvent x j a =
      (fun ω (i : {i : Fin n // i ≤ j}) => x i ω) ⁻¹' {fun i : {i : Fin n // i ≤ j} => a i} := by
    ext ω
    simp [designEvent, funext_iff]
  rw [this]
  exact (@measurable_pi_iff Ω {i : Fin n // i ≤ j} (fun _ => X) (obsSigma fun i : ↥(S j) => y i)
    _ _).2 (fun i => hd.measurable_x_of_le j i i.property) (measurableSet_singleton _)

omit mΩ [Fintype X] in
theorem measurableSet_designEvent_fixed (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n)
    (a : Fin n → X) :
    MeasurableSet[obsSigma fun i : ↥(S j) => noisyObs f a ε i] (designEvent x j a) := by
  have : designEvent x j a = (fun ω (i : {i : Fin n // i ≤ j}) =>
      ρ i (fun i' : ↥(S i) => a i') (fun i' : ↥(S i) => noisyObs f a ε i' ω)) ⁻¹'
        {fun i : {i : Fin n // i ≤ j} => a i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Subtype.forall]
    exact hd.mem_designEvent_iff j a ω
  rw [this]
  refine (@measurable_pi_iff Ω {i : Fin n // i ≤ j} (fun _ => X)
    (obsSigma fun i : ↥(S j) => noisyObs f a ε i) _ _).2 (fun i => ?_) (measurableSet_singleton _)
  refine (hd.meas_ρ i _).comp ?_
  have h : Measurable[obsSigma fun i : ↥(S j) => noisyObs f a ε i]
      (obsVec fun i : ↥(S j) => noisyObs f a ε i) := measurable_iff_comap_le.2 le_rfl
  exact (@measurable_pi_iff Ω (↥(S i)) (fun _ => ℝ)
    (obsSigma fun i : ↥(S j) => noisyObs f a ε i) _ _).2 fun i' =>
      (measurable_pi_apply (⟨i', hd.mono i j i.property i'.property⟩ : ↥(S j))).comp h

/-- All locations and observations are measurable. -/
theorem measurable_xy (hd : IsAdaptiveDesign f ε S ρ x y) (hf : ∀ v, Measurable (f v))
    (hε : ∀ i, Measurable (ε i)) : ∀ i, Measurable (x i) ∧ Measurable (y i) := by
  intro i
  induction i using Fin.strong_induction_on with
  | h i ih =>
    have hx : Measurable (x i) := by
      have : x i = fun ω => Function.uncurry (ρ i)
          ((fun i' : ↥(S i) => x i' ω), (fun i' : ↥(S i) => y i' ω)) :=
        funext fun ω => hd.x_eq i ω
      have hpair : Measurable fun ω => ((fun i' : ↥(S i) => x i' ω), (fun i' : ↥(S i) => y i' ω)) :=
        (measurable_pi_iff.2 fun i' : ↥(S i) => (ih i' (hd.lt_of_mem i i' i'.property)).1).prodMk
          (measurable_pi_iff.2 fun i' : ↥(S i) => (ih i' (hd.lt_of_mem i i' i'.property)).2)
      rw [this]
      exact (measurable_from_prod_countable_right (f := Function.uncurry (ρ i))
        fun b => hd.meas_ρ i b).comp hpair
    refine ⟨hx, ?_⟩
    have : y i = fun ω => f (x i ω) ω + ε i ω := funext fun ω => hd.y_eq i ω
    rw [this]
    exact (measurable_comp_fin hx hf).add (hε i)

variable {k : X → X → ℝ} {η : ℝ}

/-- **Adaptive posterior mean**: `𝔼[f(x_j) | σ(y_{S j})] = μ_{D_j}(x_j)` almost surely, where
`μ_{D_j}` is the fixed-design posterior mean with the random design `x_{S j}` plugged in. -/
theorem condExp_eval_eq_postMean (hk : IsPSDKernel k) (hη : 0 < η) (hf : IsCenteredGP f k P)
    (hε : IsWhiteNoise ε η P) (hind : IndepFun (path f) (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n) :
    P[fun ω => f (x j ω) ω | obsSigma fun i : ↥(S j) => y i] =ᵐ[P]
      fun ω => postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) (x j ω) := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy hf.meas hε.meas
  refine condExp_ae_eq_of_cover (α := Fin n → X) (E := designEvent x j)
    (m' := fun a => obsSigma fun i : ↥(S j) => noisyObs f a ε i)
    (F := fun a => f (a j))
    (Ψ := fun a ω =>
      postMean k (fun i : ↥(S j) => a i) η (fun i : ↥(S j) => noisyObs f a ε i ω) (a j))
    (obsSigma_le fun i => (hmeas i).2)
    (fun a => obsSigma_le fun i => (hf.meas _).add (hε.meas _))
    (fun ω => ⟨fun i => x i ω, fun _ _ => rfl⟩)
    (fun a => hd.measurableSet_designEvent j a)
    (fun a t => measurableSet_inter_comap_iff (hd.measurableSet_designEvent j a)
      (hd.measurableSet_designEvent_fixed j a) (fun ω hω => hd.obsVec_eq_of_mem hω) t)
    (integrable_comp_fin (hmeas j).1 hf.integrable) (fun a => hf.integrable (a j))
    (fun a ω hω => by rw [hω j le_rfl]) ?_ ?_
  · intro a ω hω
    have h1 : (fun i : ↥(S j) => x i ω) = fun i : ↥(S j) => a i :=
      funext fun i => hω i (hd.lt_of_mem j i i.property).le
    have h2 : (fun i : ↥(S j) => y i ω) = fun i : ↥(S j) => noisyObs f a ε i ω :=
      funext fun i => hd.y_eq_of_mem hω (hd.lt_of_mem j i i.property).le
    rw [h1, h2, hω j le_rfl]
  · intro a
    exact hf.condExp_eq_postMean hk hη (hε.restrict (S j)) (indepFun_path_restrict hind (S j))
      (fun i : ↥(S j) => a i) (a j)

/-- **Adaptive conditional law**: for bounded measurable `φ`,
`𝔼[φ(f(x_j) − μ_{D_j}(x_j)) | σ(y_{S j})] = ∫ φ d𝒩(0, σ²_{D_j}(x_j))` almost surely. -/
theorem condExp_comp_adaptResid (hk : IsPSDKernel k) (hη : 0 < η) (hf : IsCenteredGP f k P)
    (hε : IsWhiteNoise ε η P) (hind : IndepFun (path f) (obsVec ε) P)
    (hd : IsAdaptiveDesign f ε S ρ x y) (j : Fin n) {φ : ℝ → ℝ} (hφ : Measurable φ) (C : ℝ)
    (hC : ∀ r, ‖φ r‖ ≤ C) :
    P[φ ∘ adaptResid k η f S x y j | obsSigma fun i : ↥(S j) => y i] =ᵐ[P]
      fun ω =>
        ∫ r, φ r ∂(gaussianReal 0 (postVar k (fun i : ↥(S j) => x i ω) η (x j ω)).toNNReal) := by
  have hP := hf.isProbabilityMeasure
  have hmeas := hd.measurable_xy hf.meas hε.meas
  have hres_meas : Measurable (adaptResid k η f S x y j) := by
    change Measurable fun ω =>
      f (x j ω) ω - postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) (x j ω)
    refine (measurable_comp_fin (hmeas j).1 hf.meas).sub ?_
    have hg : Measurable fun ω => ((fun i : ↥(S j) => x i ω), x j ω) :=
      (measurable_pi_iff.2 fun i : ↥(S j) => (hmeas i).1).prodMk (hmeas j).1
    exact measurable_comp_fin hg
      (h := fun p => linPred (gram k p.1 η) (crossVec k p.1 p.2) fun i : ↥(S j) => y i)
      fun p => measurable_linPred fun i => (hmeas i).2
  refine condExp_ae_eq_of_cover (α := Fin n → X) (E := designEvent x j)
    (m' := fun a => obsSigma fun i : ↥(S j) => noisyObs f a ε i)
    (F := fun a => φ ∘ resid (f (a j)) (gram k (fun i : ↥(S j) => a i) η)
      (crossVec k (fun i : ↥(S j) => a i) (a j)) (fun i : ↥(S j) => noisyObs f a ε i))
    (Ψ := fun a _ =>
      ∫ r, φ r ∂(gaussianReal 0 (postVar k (fun i : ↥(S j) => a i) η (a j)).toNNReal))
    (obsSigma_le fun i => (hmeas i).2)
    (fun a => obsSigma_le fun i => (hf.meas _).add (hε.meas _))
    (fun ω => ⟨fun i => x i ω, fun _ _ => rfl⟩)
    (fun a => hd.measurableSet_designEvent j a)
    (fun a t => measurableSet_inter_comap_iff (hd.measurableSet_designEvent j a)
      (hd.measurableSet_designEvent_fixed j a) (fun ω hω => hd.obsVec_eq_of_mem hω) t)
    (Integrable.of_bound (hφ.comp hres_meas).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => hC _))
    (fun a => Integrable.of_bound (Measurable.aestronglyMeasurable (hφ.comp
      (hf.isCenteredGaussianPair (hε.restrict (S j)) (indepFun_path_restrict hind (S j))
        (fun i : ↥(S j) => a i) (a j)).measurable_resid)) C
      (Filter.Eventually.of_forall fun ω => hC _))
    ?_ ?_ ?_
  · intro a ω hω
    have h1 : (fun i : ↥(S j) => x i ω) = fun i : ↥(S j) => a i :=
      funext fun i => hω i (hd.lt_of_mem j i i.property).le
    have h2 : (fun i : ↥(S j) => y i ω) = fun i : ↥(S j) => noisyObs f a ε i ω :=
      funext fun i => hd.y_eq_of_mem hω (hd.lt_of_mem j i i.property).le
    change φ (f (x j ω) ω -
        postMean k (fun i : ↥(S j) => x i ω) η (fun i : ↥(S j) => y i ω) (x j ω)) =
      φ (resid _ _ _ _ ω)
    rw [h1, h2, hω j le_rfl]
    rfl
  · intro a ω hω
    have h1 : (fun i : ↥(S j) => x i ω) = fun i : ↥(S j) => a i :=
      funext fun i => hω i (hd.lt_of_mem j i i.property).le
    change (∫ r, φ r ∂(gaussianReal 0
      (postVar k (fun i : ↥(S j) => x i ω) η (x j ω)).toNNReal)) = _
    rw [h1, hω j le_rfl]
  · intro a
    exact hf.condExp_comp_resid hk hη (hε.restrict (S j)) (indepFun_path_restrict hind (S j))
      (fun i : ↥(S j) => a i) (a j) hφ

end IsAdaptiveDesign

end Adaptive

end GP

end
