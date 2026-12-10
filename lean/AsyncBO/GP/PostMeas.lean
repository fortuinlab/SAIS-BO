import AsyncBO.GP.Kernel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Measurability of the posterior quantities in the design

On a general (non-finite) search space the posterior mean `μ_A(x)` and variance `σ²_A(x)` must
be shown to be measurable functions of the design `A`, the observations and the point `x`.
Everything is built from the kernel (assumed jointly measurable), finite sums and products, and
the matrix inverse `(K_A + η² I)⁻¹ = det⁻¹ • adjugate`, whose entries are polynomials in the
entries divided by the determinant.
-/

open MeasureTheory Matrix

noncomputable section

namespace GP

section MatrixMeas

variable {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurable_det {M : α → Matrix ι ι ℝ} (hM : ∀ i j, Measurable fun a => M a i j) :
    Measurable fun a => (M a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM (σ i) i).const_mul _

theorem measurable_adjugate_apply {M : α → Matrix ι ι ℝ} (hM : ∀ i j, Measurable fun a => M a i j)
    (i j : ι) : Measurable fun a => (M a).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine measurable_det fun k l => ?_
  simp_rw [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]
    exact measurable_const
  · simp only [h, ite_false]
    exact hM k l

theorem measurable_inv_apply {M : α → Matrix ι ι ℝ} (hM : ∀ i j, Measurable fun a => M a i j)
    (i j : ι) : Measurable fun a => (M a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact (measurable_det hM).inv.mul (measurable_adjugate_apply hM i j)

omit [DecidableEq ι] in
theorem measurable_dotProduct_mulVec {c : α → ι → ℝ} {M : α → Matrix ι ι ℝ} {v : α → ι → ℝ}
    (hc : ∀ i, Measurable fun a => c a i) (hM : ∀ i j, Measurable fun a => M a i j)
    (hv : ∀ i, Measurable fun a => v a i) :
    Measurable fun a => c a ⬝ᵥ M a *ᵥ v a := by
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun i _ =>
    (hc i).mul (Finset.measurable_sum _ fun j _ => (hM i j).mul (hv j))

end MatrixMeas

section PosteriorMeas

variable {α : Type*} [MeasurableSpace α] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_kernelMatrix_apply (hkm : Measurable fun p : X × X => k p.1 p.2)
    {A : α → ι → X} (hA : Measurable A) (i j : ι) :
    Measurable fun a => kernelMatrix k (A a) i j := by
  simp only [kernelMatrix, Matrix.of_apply]
  exact hkm.comp (((measurable_pi_apply i).comp hA).prodMk ((measurable_pi_apply j).comp hA))

omit [Fintype ι] in
theorem measurable_gram_apply (hkm : Measurable fun p : X × X => k p.1 p.2)
    {A : α → ι → X} (hA : Measurable A) (η : ℝ) (i j : ι) :
    Measurable fun a => gram k (A a) η i j := by
  simp only [gram, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  exact (measurable_kernelMatrix_apply hkm hA i j).add measurable_const

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_crossVec_apply (hkm : Measurable fun p : X × X => k p.1 p.2)
    {A : α → ι → X} (hA : Measurable A) {x : α → X} (hx : Measurable x) (i : ι) :
    Measurable fun a => crossVec k (A a) (x a) i := by
  simp only [crossVec]
  exact hkm.comp (((measurable_pi_apply i).comp hA).prodMk hx)

/-- The posterior mean is a measurable function of the design, the observations and the point. -/
theorem measurable_postMean (hkm : Measurable fun p : X × X => k p.1 p.2)
    {A : α → ι → X} (hA : Measurable A) (η : ℝ) {v : α → ι → ℝ} (hv : Measurable v)
    {x : α → X} (hx : Measurable x) :
    Measurable fun a => postMean k (A a) η (v a) (x a) := by
  simp only [postMean]
  exact measurable_dotProduct_mulVec (fun i => measurable_crossVec_apply hkm hA hx i)
    (fun i j => measurable_inv_apply (fun i j => measurable_gram_apply hkm hA η i j) i j)
    fun i => (measurable_pi_apply i).comp hv

/-- The posterior variance is a measurable function of the design and the point. -/
theorem measurable_postVar (hkm : Measurable fun p : X × X => k p.1 p.2)
    {A : α → ι → X} (hA : Measurable A) (η : ℝ) {x : α → X} (hx : Measurable x) :
    Measurable fun a => postVar k (A a) η (x a) := by
  simp only [postVar]
  exact (hkm.comp (hx.prodMk hx)).sub
    (measurable_dotProduct_mulVec (fun i => measurable_crossVec_apply hkm hA hx i)
      (fun i j => measurable_inv_apply (fun i j => measurable_gram_apply hkm hA η i j) i j)
      fun i => measurable_crossVec_apply hkm hA hx i)

end PosteriorMeas

end GP
