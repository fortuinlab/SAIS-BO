import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Causal maps, causal shears and the density of adaptively observed noise

This file contains the measure-theoretic core needed to condition on *adaptively chosen*
observation locations when the search space is a continuum (rung 5a).

* A self-map `u` of `ι → γ` (with `ι` a finite linear order) is **causal** if `u z i` depends on
  `z` only through the coordinates `z k`, `k < i` (`IsCausal`).  A causal map has a unique fixed
  point, reached after `card ι` iterations from any start (`causalFix`).  Adaptive designs and
  adaptive observations are such fixed points.
* The **causal shear** `y ↦ y + c y`, for causal measurable `c : (ι → ℝ) → ι → ℝ`, preserves
  Lebesgue measure on `ι → ℝ` (`measurePreserving_add_causal`).  Its inverse `ε ↦ T ε`, where
  `T ε` is the unique solution of `y = ε + c y`, is the measurable equivalence `shearEquiv`.
  For fixed sample path, the map `noise ↦ observations` of an adaptive design is such a shear,
  so the law of the observations has the density `∏ᵢ φ_η(yᵢ − f(xᵢ(y)))` w.r.t. Lebesgue measure.
* `pi_gaussianReal_eq_withDensity`: the product of `𝒩(0, v)` laws is Lebesgue measure with
  the product density.
* `lintegral_comp_indepFun`: if `ξ ⟂ g` then `𝔼 Φ(ξ, g) = 𝔼 ∫ Φ(ξ, e) d(law g)(e)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace GP

/-! ### Causal maps and their fixed points -/

section Causal

variable {ι : Type*} [LinearOrder ι] {γ : Type*}

/-- A self-map `u` of `ι → γ` is *causal* if `u z i` depends on `z` only through the
coordinates `z k` with `k < i`. -/
def IsCausal {δ : Type*} (u : (ι → γ) → ι → δ) : Prop :=
  ∀ i z z', (∀ k < i, z k = z' k) → u z i = u z' i

variable {u : (ι → γ) → ι → γ}

/-- A causal map has at most one fixed point. -/
theorem IsCausal.fixed_unique [Finite ι] (hu : IsCausal u) {z z' : ι → γ} (hz : u z = z)
    (hz' : u z' = z') : z = z' := by
  funext i
  refine (wellFounded_lt (α := ι)).induction (C := fun i => z i = z' i) i fun i ih => ?_
  rw [← congrFun hz i, ← congrFun hz' i]
  exact hu i z z' ih

/-- The number of indices strictly below `i`. -/
def rank [Fintype ι] (i : ι) : ℕ := (Finset.univ.filter fun k => k < i).card

theorem rank_lt_rank [Fintype ι] {k i : ι} (h : k < i) : rank k < rank i := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨k, by simp [h], by simp⟩
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.trans h

theorem rank_lt_card [Fintype ι] (i : ι) : rank i < Fintype.card ι := by
  rw [← Finset.card_univ]
  exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, Finset.mem_univ _, lt_irrefl i⟩)

/-- After `m` iterations of a causal map, the coordinates of rank `< m` have stabilised. -/
theorem IsCausal.iterate_apply_eq [Fintype ι] (hu : IsCausal u) (z₀ : ι → γ) :
    ∀ m i, rank i < m → u^[m] z₀ i = u^[m + 1] z₀ i := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    rw [Function.iterate_succ_apply' u m, Function.iterate_succ_apply' u (m + 1)]
    exact hu i _ _ fun k hk => ih k ((rank_lt_rank hk).trans_le (Nat.lt_succ_iff.1 hi))

/-- The fixed point of a causal map: `card ι` iterations from the start `z₀`. -/
def causalFix [Fintype ι] (u : (ι → γ) → ι → γ) (z₀ : ι → γ) : ι → γ :=
  u^[Fintype.card ι] z₀

theorem IsCausal.causalFix_fixed [Fintype ι] (hu : IsCausal u) (z₀ : ι → γ) :
    u (causalFix u z₀) = causalFix u z₀ := by
  funext i
  have h := hu.iterate_apply_eq z₀ (Fintype.card ι) i (rank_lt_card i)
  rw [Function.iterate_succ_apply'] at h
  exact h.symm

theorem IsCausal.eq_causalFix [Fintype ι] (hu : IsCausal u) {z : ι → γ} (hz : u z = z)
    (z₀ : ι → γ) : z = causalFix u z₀ :=
  hu.fixed_unique hz (hu.causalFix_fixed z₀)

omit [LinearOrder ι] in
/-- The fixed point depends measurably on a parameter. -/
theorem measurable_causalFix {α : Type*} [MeasurableSpace α] [MeasurableSpace γ] [Fintype ι]
    {u : α → (ι → γ) → ι → γ} (hu : Measurable fun p : α × (ι → γ) => u p.1 p.2)
    (z₀ : ι → γ) : Measurable fun a => causalFix (u a) z₀ := by
  suffices h : ∀ m, Measurable fun a => (u a)^[m] z₀ from h _
  intro m
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact hu.comp (measurable_id.prodMk ih)

end Causal

/-! ### Causal shears preserve Lebesgue measure -/

section Shear

theorem IsCausal.add_left {ι : Type*} [LinearOrder ι] {c : (ι → ℝ) → ι → ℝ} (hc : IsCausal c)
    (ε : ι → ℝ) : IsCausal fun z => ε + c z := fun i z z' h => by
  simp only [Pi.add_apply]
  rw [hc i z z' h]

theorem IsCausal.neg {ι : Type*} [LinearOrder ι] {c : (ι → ℝ) → ι → ℝ} (hc : IsCausal c) :
    IsCausal fun z => -(c z) := fun i z z' h => by
  simp only [Pi.neg_apply]
  rw [hc i z z' h]

/-- **Causal shears preserve Lebesgue measure.**  Induction on `card ι`, splitting off the
minimal index: there the shear is a translation, and on the remaining indices it is again a
causal shear (for each value of the first coordinate), so `MeasurePreserving.skew_product`
applies. -/
theorem measurePreserving_add_causal_aux :
    ∀ (m : ℕ) {ι : Type} [Fintype ι] [LinearOrder ι], Fintype.card ι = m →
      ∀ c : (ι → ℝ) → ι → ℝ, IsCausal c → Measurable c →
        MeasurePreserving (fun y => y + c y) (Measure.pi fun _ : ι => (volume : Measure ℝ))
          (Measure.pi fun _ : ι => (volume : Measure ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro ι _ _ hcard c _ _
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    have heq : (fun y : ι → ℝ => y + c y) = id := by
      funext y
      funext i
      exact isEmptyElim i
    rw [heq]
    exact MeasurePreserving.id _
  | succ m ih =>
    intro ι _ _ hcard c hc hm
    have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, ∀ i, i₀ ≤ i :=
      ⟨Finset.univ.min' Finset.univ_nonempty, fun i => Finset.min'_le _ _ (Finset.mem_univ i)⟩
    classical
    obtain ⟨p, hp⟩ : ∃ p : ι → Prop, p = fun i => i = i₀ := ⟨_, rfl⟩
    obtain ⟨e, he_def⟩ : ∃ e : (ι → ℝ) ≃ᵐ ({i // p i} → ℝ) × ({i // ¬p i} → ℝ),
        e = MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p := ⟨_, rfl⟩
    have he : MeasurePreserving e (Measure.pi fun _ : ι => (volume : Measure ℝ))
        ((Measure.pi fun _ : {i // p i} => (volume : Measure ℝ)).prod
          (Measure.pi fun _ : {i // ¬p i} => (volume : Measure ℝ))) := by
      rw [he_def]
      exact measurePreserving_piEquivPiSubtypeProd (fun _ : ι => (volume : Measure ℝ)) p
    have hsymm : ∀ (a : {i // p i} → ℝ) (b : {i // ¬p i} → ℝ) (l : ι),
        e.symm (a, b) l = if h : p l then a ⟨l, h⟩ else b ⟨l, h⟩ := by
      intro a b l
      rw [he_def]
      rfl
    have happ : ∀ (y : ι → ℝ),
        e y = (fun i : {i // p i} => y i.val, fun i : {i // ¬p i} => y i.val) := by
      intro y
      rw [he_def]
      rfl
    -- the constant translation of the minimal coordinate
    obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : {i // p i} → ℝ, c₀ = fun k => c 0 k.val := ⟨_, rfl⟩
    have hc₀ : ∀ (y : ι → ℝ) (k : {i // p i}), c y k.val = c₀ k := by
      intro y k
      rw [hc₀_def]
      refine hc k.val y 0 fun l hl => ?_
      have hk : k.val = i₀ := Eq.mp (congrFun hp k.val) k.property
      exact absurd (hl.trans_le (hk ▸ hi₀ l)) (lt_irrefl l)
    -- the causal shear on the remaining coordinates, parametrised by the minimal one
    obtain ⟨c', hc'_def⟩ : ∃ c' : ({i // p i} → ℝ) → ({i // ¬p i} → ℝ) → {i // ¬p i} → ℝ,
        c' = fun a b k => c (e.symm (a, b)) k.val := ⟨_, rfl⟩
    have hc' : ∀ a, IsCausal (c' a) := by
      intro a k b b' hbb'
      rw [hc'_def]
      refine hc k.val _ _ fun l hl => ?_
      rw [hsymm, hsymm]
      by_cases h : p l
      · simp [h]
      · simp only [h, dite_false]
        exact hbb' ⟨l, h⟩ hl
    have hmc' : ∀ a, Measurable (c' a) := by
      intro a
      rw [hc'_def]
      exact measurable_pi_iff.2 fun k =>
        (measurable_pi_apply k.val).comp (hm.comp (e.symm.measurable.comp measurable_prodMk_left))
    have hcard' : Fintype.card {i // ¬p i} = m := by
      subst hp
      simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      rfl
    have hV' : MeasurePreserving
        (fun q : ({i // p i} → ℝ) × ({i // ¬p i} → ℝ) => (c₀ + q.1, q.2 + c' q.1 q.2))
        ((Measure.pi fun _ : {i // p i} => (volume : Measure ℝ)).prod
          (Measure.pi fun _ : {i // ¬p i} => (volume : Measure ℝ)))
        ((Measure.pi fun _ : {i // p i} => (volume : Measure ℝ)).prod
          (Measure.pi fun _ : {i // ¬p i} => (volume : Measure ℝ))) := by
      refine MeasurePreserving.skew_product (f := fun a => c₀ + a)
        (measurePreserving_add_left (Measure.pi fun _ : {i // p i} => (volume : Measure ℝ)) c₀)
        (g := fun a b => b + c' a b) ?_
        (Filter.Eventually.of_forall fun a => (ih hcard' (c' a) (hc' a) (hmc' a)).map_eq)
      change Measurable fun q : ({i // p i} → ℝ) × ({i // ¬p i} → ℝ) => q.2 + c' q.1 q.2
      rw [hc'_def]
      exact measurable_snd.add (measurable_pi_iff.2 fun k =>
        (measurable_pi_apply k.val).comp (hm.comp e.symm.measurable))
    have hcomp : (fun y : ι → ℝ => y + c y) =
        e.symm ∘ (fun q : ({i // p i} → ℝ) × ({i // ¬p i} → ℝ) =>
          (c₀ + q.1, q.2 + c' q.1 q.2)) ∘ e := by
      funext y
      funext l
      simp only [Function.comp_apply, hsymm, happ, Pi.add_apply]
      by_cases h : p l
      · simp only [h, dite_true]
        rw [hc₀ y ⟨l, h⟩]
        exact add_comm _ _
      · simp only [h, dite_false, hc'_def]
        rw [← happ y, MeasurableEquiv.symm_apply_apply]
    rw [hcomp]
    exact (MeasurePreserving.symm e he).comp (hV'.comp he)

variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem measurePreserving_add_causal {c : (ι → ℝ) → ι → ℝ} (hc : IsCausal c)
    (hm : Measurable c) :
    MeasurePreserving (fun y => y + c y) (volume : Measure (ι → ℝ)) volume := by
  rw [volume_pi]
  exact measurePreserving_add_causal_aux (Fintype.card ι) rfl c hc hm

/-- The **causal shear** as a measurable equivalence: `ε ↦ T ε`, where `T ε` is the unique
solution of `y = ε + c y`; its inverse is `y ↦ y − c y`. -/
def shearEquiv (c : (ι → ℝ) → ι → ℝ) (hc : IsCausal c) (hm : Measurable c) :
    (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun ε := causalFix (fun z => ε + c z) 0
  invFun y := y - c y
  left_inv ε := by
    have h := (hc.add_left ε).causalFix_fixed 0
    exact (eq_sub_of_add_eq h).symm
  right_inv y := by
    refine ((hc.add_left (y - c y)).eq_causalFix ?_ 0).symm
    simp
  measurable_toFun :=
    measurable_causalFix (u := fun ε z => ε + c z) (measurable_fst.add (hm.comp measurable_snd)) 0
  measurable_invFun := measurable_id.sub hm

variable {c : (ι → ℝ) → ι → ℝ} (hc : IsCausal c) (hm : Measurable c)
include hc hm

theorem shearEquiv_apply (ε : ι → ℝ) :
    shearEquiv c hc hm ε = causalFix (fun z => ε + c z) 0 := rfl

theorem shearEquiv_symm_apply (y : ι → ℝ) : (shearEquiv c hc hm).symm y = y - c y := rfl

/-- `T ε` solves `y = ε + c y`. -/
theorem add_shearEquiv (ε : ι → ℝ) : ε + c (shearEquiv c hc hm ε) = shearEquiv c hc hm ε :=
  (hc.add_left ε).causalFix_fixed 0

theorem shearEquiv_sub (ε : ι → ℝ) : shearEquiv c hc hm ε - c (shearEquiv c hc hm ε) = ε :=
  (shearEquiv c hc hm).symm_apply_apply ε

/-- Any solution of `y = ε + c y` is `T ε`. -/
theorem eq_shearEquiv {ε y : ι → ℝ} (hy : ε + c y = y) : y = shearEquiv c hc hm ε :=
  (hc.add_left ε).eq_causalFix hy 0

theorem measurePreserving_shearEquiv :
    MeasurePreserving (shearEquiv c hc hm) (volume : Measure (ι → ℝ)) volume := by
  have h : MeasurePreserving (shearEquiv c hc hm).symm (volume : Measure (ι → ℝ)) volume := by
    have := measurePreserving_add_causal (c := fun y => -(c y)) hc.neg hm.neg
    convert this using 1
    funext y
    exact sub_eq_add_neg _ _
  simpa using MeasurePreserving.symm _ h

/-- Change of variables along the causal shear. -/
theorem lintegral_shearEquiv {G : (ι → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ε, G (shearEquiv c hc hm ε) = ∫⁻ y, G y :=
  (measurePreserving_shearEquiv hc hm).lintegral_comp hG

end Shear

/-! ### The product Gaussian law as a density -/

section GaussianPi

variable {ι : Type} [Fintype ι]

/-- `⊗ᵢ 𝒩(0, v)` is Lebesgue measure on `ι → ℝ` with density `∏ᵢ φ_v(yᵢ)`. -/
theorem pi_gaussianReal_eq_withDensity {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun _ : ι => gaussianReal 0 v) =
      (volume : Measure (ι → ℝ)).withDensity fun y => ∏ i, gaussianPDF 0 v (y i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [volume_pi, withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : ∀ y : ι → ℝ, (Set.pi Set.univ s).indicator (fun y => ∏ i, gaussianPDF 0 v (y i)) y =
      ∏ i, (s i).indicator (gaussianPDF 0 v) (y i) := by
    intro y
    by_cases hy : y ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨i, -, hi⟩ : ∃ i ∈ Set.univ, y i ∉ s i := by simpa [Set.mem_pi] using hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hnn : ∀ i t, 0 ≤ (s i).indicator (gaussianPDFReal 0 v) t := fun i t =>
    Set.indicator_nonneg (fun t _ => gaussianPDFReal_nonneg _ _ _) _
  have hg : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 v)) := fun i =>
    (integrable_gaussianPDFReal 0 v).indicator (hs i)
  have hofReal : ∀ i t, (s i).indicator (gaussianPDF 0 v) t =
      ENNReal.ofReal ((s i).indicator (gaussianPDFReal 0 v) t) := by
    intro i t
    simp only [gaussianPDF, Set.indicator]
    split_ifs <;> simp
  have hprod : ∀ y : ι → ℝ, ∏ i, (s i).indicator (gaussianPDF 0 v) (y i) =
      ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 v) (y i)) := by
    intro y
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hnn i _]
    exact Finset.prod_congr rfl fun i _ => hofReal i _
  simp_rw [h1, hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun i => hg i)
      (Filter.Eventually.of_forall fun y => Finset.prod_nonneg fun i _ => hnn i _),
    integral_fintype_prod_eq_prod (fun i t => (s i).indicator (gaussianPDFReal 0 v) t),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hg i) (Filter.Eventually.of_forall (hnn i)),
    gaussianReal_apply 0 hv, ← lintegral_indicator (hs i)]
  congr 1
  funext t
  exact (hofReal i t).symm

end GaussianPi

/-! ### Independence as a product law -/

section Indep

variable {Ω Γ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `ξ ⟂ g` then `𝔼 Φ(ξ, g) = 𝔼 ∫ Φ(ξ, e) d(law g)(e)`. -/
theorem lintegral_comp_indepFun {ξ : Ω → Γ} {g : Ω → E} (hξ : Measurable ξ) (hg : Measurable g)
    (hind : IndepFun ξ g P) {Φ : Γ × E → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (ξ ω, g ω) ∂P = ∫⁻ ω, ∫⁻ e, Φ (ξ ω, e) ∂(P.map g) ∂P := by
  have h1 : ∫⁻ ω, Φ (ξ ω, g ω) ∂P = ∫⁻ p, Φ p ∂(P.map fun ω => (ξ ω, g ω)) :=
    (lintegral_map hΦ (hξ.prodMk hg)).symm
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hξ.aemeasurable hg.aemeasurable).1 hind,
    lintegral_prod _ hΦ.aemeasurable, lintegral_map hΦ.lintegral_prod_right' hξ]

end Indep

end GP

end
