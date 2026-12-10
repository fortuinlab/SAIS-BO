import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian-process posterior: kernel algebra

Rung 0 of the formalisation of the bound on the Bayes simple regret of
asynchronous UCB.  Everything in this file is finite-dimensional linear algebra
over `ℝ`; there is no measure theory.

Given a kernel `k : X → X → ℝ`, finitely many locations `A : ι → X`, and a noise
standard deviation `η > 0`, we define the noisy Gram matrix `G = K_A + η² I`,
the posterior mean `μ_A(x) = k_{xA} G⁻¹ y` and the posterior variance
`σ²_A(x) = k(x,x) − k_{xA} G⁻¹ k_{Ax}`, and prove

* `postVar_le_diag`: `σ²_A(x) ≤ k(x,x)`;
* `postVar_le_quad` / `quad_optWeights`: the variational characterisation
  `σ²_A(x) = min_w [k(x,x) − 2 wᵀ k_{Ax} + wᵀ G w]`, attained at `w = G⁻¹ k_{Ax}`;
* `postVar_sumElim_le`: adding locations never increases the posterior variance;
* `det_gram_sumElim_unit`: `det G_{A ∪ {x}} = det G_A · (σ²_A(x) + η²)`.
-/

open Matrix

noncomputable section

namespace GP

variable {X : Type*}

/-- The kernel matrix `K i j = k (A i) (A j)` of the locations `A`. -/
def kernelMatrix (k : X → X → ℝ) {ι : Type} (A : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i j => k (A i) (A j)

/-- A kernel is positive semidefinite if all of its finite kernel matrices are. -/
def IsPSDKernel (k : X → X → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : ι → X), (kernelMatrix k A).PosSemidef

@[simp] theorem kernelMatrix_apply (k : X → X → ℝ) {ι : Type} (A : ι → X) (i j : ι) :
    kernelMatrix k A i j = k (A i) (A j) := rfl

/-- A PSD kernel is symmetric. -/
theorem IsPSDKernel.symm {k : X → X → ℝ} (hk : IsPSDKernel k) (x y : X) : k x y = k y x := by
  have h := (hk ![x, y]).isHermitian.apply 0 1
  simpa using h.symm

section Posterior

variable (k : X → X → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → X) (η : ℝ)

/-- The noisy Gram matrix `K_A + η² I`. -/
def gram : Matrix ι ι ℝ := kernelMatrix k A + η ^ 2 • (1 : Matrix ι ι ℝ)

/-- The cross-covariance vector `(k (A i) x)_i` between the locations and `x`. -/
def crossVec (x : X) : ι → ℝ := fun i => k (A i) x

/-- Posterior mean at `x` from observations `y` at `A` (zero prior mean). -/
def postMean (y : ι → ℝ) (x : X) : ℝ :=
  crossVec k A x ⬝ᵥ (gram k A η)⁻¹ *ᵥ y

/-- Posterior variance at `x` given observations at `A`. -/
def postVar (x : X) : ℝ :=
  k x x - crossVec k A x ⬝ᵥ (gram k A η)⁻¹ *ᵥ crossVec k A x

/-- The quadratic `q_A(w) = k(x,x) − 2 wᵀ k_{Ax} + wᵀ G w`; its minimum is `σ²_A(x)`. -/
def quad (x : X) (w : ι → ℝ) : ℝ :=
  k x x - 2 * (w ⬝ᵥ crossVec k A x) + w ⬝ᵥ gram k A η *ᵥ w

/-- The minimiser `w* = G⁻¹ k_{Ax}` of `quad`. -/
def optWeights (x : X) : ι → ℝ := (gram k A η)⁻¹ *ᵥ crossVec k A x

variable {k A η}

/-! ### The Gram matrix is positive definite -/

theorem gram_posSemidef (hk : IsPSDKernel k) : (gram k A η).PosSemidef := by
  unfold gram
  exact (hk A).add (Matrix.PosSemidef.smul Matrix.PosSemidef.one (sq_nonneg η))

theorem gram_posDef (hk : IsPSDKernel k) (hη : 0 < η) : (gram k A η).PosDef := by
  unfold gram
  exact Matrix.PosDef.posSemidef_add (hk A)
    (Matrix.PosDef.smul Matrix.PosDef.one (by positivity))

theorem gram_isUnit_det (hk : IsPSDKernel k) (hη : 0 < η) : IsUnit (gram k A η).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (gram_posDef hk hη).isUnit

theorem gram_transpose (hk : IsPSDKernel k) : (gram k A η)ᵀ = gram k A η := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (gram_posSemidef hk).isHermitian.eq

theorem gram_inv_transpose (hk : IsPSDKernel k) : ((gram k A η)⁻¹)ᵀ = (gram k A η)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, gram_transpose hk]

theorem gram_mulVec_inv_mulVec (hk : IsPSDKernel k) (hη : 0 < η) (v : ι → ℝ) :
    gram k A η *ᵥ ((gram k A η)⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (gram_isUnit_det hk hη), Matrix.one_mulVec]

/-- `vᵀ G w = (G v)ᵀ w`, by symmetry of `G`. -/
theorem dotProduct_gram_mulVec (hk : IsPSDKernel k) (v w : ι → ℝ) :
    v ⬝ᵥ gram k A η *ᵥ w = (gram k A η *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, gram_transpose hk]

/-! ### Posterior variance is at most the prior variance -/

theorem postVar_le_diag (hk : IsPSDKernel k) (hη : 0 < η) (x : X) :
    postVar k A η x ≤ k x x := by
  have h := (gram_posDef (A := A) hk hη).inv.posSemidef.dotProduct_mulVec_nonneg (crossVec k A x)
  rw [star_trivial] at h
  unfold postVar
  linarith

/-! ### Variational characterisation (completing the square) -/

theorem quad_sub_postVar (hk : IsPSDKernel k) (hη : 0 < η) (x : X) (w : ι → ℝ) :
    quad k A η x w - postVar k A η x
      = (w - optWeights k A η x) ⬝ᵥ gram k A η *ᵥ (w - optWeights k A η x) := by
  have h1 : gram k A η *ᵥ optWeights k A η x = crossVec k A x :=
    gram_mulVec_inv_mulVec hk hη _
  have h2 : optWeights k A η x ⬝ᵥ gram k A η *ᵥ w = crossVec k A x ⬝ᵥ w := by
    rw [dotProduct_gram_mulVec hk, h1]
  have h3 : w ⬝ᵥ gram k A η *ᵥ optWeights k A η x = w ⬝ᵥ crossVec k A x := by
    rw [h1]
  have h4 : optWeights k A η x ⬝ᵥ gram k A η *ᵥ optWeights k A η x
      = crossVec k A x ⬝ᵥ optWeights k A η x := by
    rw [dotProduct_gram_mulVec hk, h1]
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, h2, h3, h4,
    dotProduct_comm (crossVec k A x) w]
  simp only [quad, postVar, optWeights]
  ring

theorem postVar_le_quad (hk : IsPSDKernel k) (hη : 0 < η) (x : X) (w : ι → ℝ) :
    postVar k A η x ≤ quad k A η x w := by
  have h := (gram_posDef (A := A) hk hη).posSemidef.dotProduct_mulVec_nonneg
    (w - optWeights k A η x)
  rw [star_trivial] at h
  have := quad_sub_postVar (A := A) hk hη x w
  linarith

theorem quad_optWeights (hk : IsPSDKernel k) (hη : 0 < η) (x : X) :
    quad k A η x (optWeights k A η x) = postVar k A η x := by
  have := quad_sub_postVar (A := A) hk hη x (optWeights k A η x)
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero] at this
  linarith

/-! ### Adding locations never increases the posterior variance -/

section Monotone

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem crossVec_sumElim (B : κ → X) (x : X) :
    crossVec k (Sum.elim A B) x = Sum.elim (crossVec k A x) (crossVec k B x) := by
  ext i; cases i <;> rfl

omit [Fintype ι] [Fintype κ] in
/-- The Gram matrix of `A ⊕ B` in block form. -/
theorem gram_sumElim (B : κ → X) :
    gram k (Sum.elim A B) η =
      Matrix.fromBlocks (gram k A η) (Matrix.of fun i j => k (A i) (B j))
        (Matrix.of fun j i => k (B j) (A i)) (gram k B η) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [gram, Matrix.one_apply]

omit [Fintype ι] [Fintype κ] in
theorem gram_sumElim_toBlocks₁₁ (B : κ → X) :
    (gram k (Sum.elim A B) η).toBlocks₁₁ = gram k A η := by
  rw [gram_sumElim]; exact Matrix.toBlocks_fromBlocks₁₁ _ _ _ _

omit [DecidableEq ι] [DecidableEq κ] in
/-- A quadratic form evaluated on `(w, 0)` only sees the top-left block. -/
theorem sumElim_zero_dotProduct_mulVec (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (w : ι → ℝ) :
    Sum.elim w 0 ⬝ᵥ M *ᵥ Sum.elim w 0 = w ⬝ᵥ M.toBlocks₁₁ *ᵥ w := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [Matrix.fromBlocks_mulVec]
  simp

theorem quad_sumElim_zero (B : κ → X) (x : X) (w : ι → ℝ) :
    quad k (Sum.elim A B) η x (Sum.elim w 0) = quad k A η x w := by
  simp only [quad, crossVec_sumElim, sumElim_zero_dotProduct_mulVec, gram_sumElim_toBlocks₁₁,
    sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]

/-- Conditioning on more locations never increases the posterior variance. -/
theorem postVar_sumElim_le (hk : IsPSDKernel k) (hη : 0 < η) (B : κ → X) (x : X) :
    postVar k (Sum.elim A B) η x ≤ postVar k A η x :=
  calc postVar k (Sum.elim A B) η x
      ≤ quad k (Sum.elim A B) η x (Sum.elim (optWeights k A η x) 0) :=
        postVar_le_quad hk hη x _
    _ = quad k A η x (optWeights k A η x) := quad_sumElim_zero B x _
    _ = postVar k A η x := quad_optWeights hk hη x

end Monotone

/-! ### Determinant recursion -/

/-- Adding one location `x₀` multiplies the Gram determinant by `σ²_A(x₀) + η²`. -/
theorem det_gram_sumElim_unit (hk : IsPSDKernel k) (hη : 0 < η) (x₀ : X) :
    (gram k (Sum.elim A fun _ : Unit => x₀) η).det
      = (gram k A η).det * (postVar k A η x₀ + η ^ 2) := by
  have : Invertible (gram k A η) := Matrix.invertibleOfIsUnitDet _ (gram_isUnit_det hk hη)
  rw [gram_sumElim, Matrix.det_fromBlocks₁₁, Matrix.det_unique (n := Unit),
    Matrix.invOf_eq_nonsing_inv]
  congr 1
  have hD : gram k (fun _ : Unit => x₀) η default default = k x₀ x₀ + η ^ 2 := by
    simp [gram]
  have hCB : ((Matrix.of fun (_ : Unit) i => k x₀ (A i)) * (gram k A η)⁻¹ *
      (Matrix.of fun i (_ : Unit) => k (A i) x₀)) default default
      = crossVec k A x₀ ⬝ᵥ (gram k A η)⁻¹ *ᵥ crossVec k A x₀ := by
    rw [Matrix.dotProduct_mulVec]
    simp only [Matrix.mul_apply, Matrix.of_apply, vecMul, dotProduct, crossVec, hk.symm x₀]
  rw [Matrix.sub_apply, hD, hCB]
  unfold postVar
  ring

end Posterior

/-! ### Iterated determinant recursion along a sequence of locations -/

section Sequential

variable (k : X → X → ℝ) (η : ℝ)

/-- The sequential posterior variance `σ²_{j-1}(x_j)`: the posterior variance at `x j` given
the earlier locations `x 0, …, x (j-1)`. -/
def seqPostVar {n : ℕ} (x : Fin n → X) (j : Fin n) : ℝ :=
  postVar k (fun i : Fin j.val => x (Fin.castLE j.isLt.le i)) η (x j)

variable {k η}

@[simp] theorem seqPostVar_castSucc {n : ℕ} (x : Fin (n + 1) → X) (j : Fin n) :
    seqPostVar k η x j.castSucc = seqPostVar k η (Fin.init x) j := rfl

theorem seqPostVar_last {n : ℕ} (x : Fin (n + 1) → X) :
    seqPostVar k η x (Fin.last n) = postVar k (Fin.init x) η (x (Fin.last n)) := rfl

/-- `Fin n ⊕ Unit ≃ Fin (n + 1)`, sending `inl i ↦ i.castSucc` and `inr () ↦ Fin.last n`. -/
def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finOneEquiv.symm).trans finSumFinEquiv

theorem comp_finSumUnitEquiv {n : ℕ} (x : Fin (n + 1) → X) :
    x ∘ finSumUnitEquiv n = Sum.elim (Fin.init x) (fun _ => x (Fin.last n)) := by
  funext i
  rcases i with i | ⟨⟩ <;> rfl

/-- Reindexing the locations reindexes the Gram matrix. -/
theorem gram_comp_equiv {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (A : ι → X)
    (e : ι' ≃ ι) : gram k (A ∘ e) η = (gram k A η).submatrix e e := by
  ext i j
  simp [gram, Matrix.one_apply]

/-- `det (K_n + η² I) = ∏_j (σ²_{j-1}(x_j) + η²)` along any sequence of locations
`x : Fin n → X`.  This is the engine of the information-gain bound (Lemma 7). -/
theorem det_gram_eq_prod (hk : IsPSDKernel k) (hη : 0 < η) {n : ℕ} (x : Fin n → X) :
    (gram k x η).det = ∏ j : Fin n, (seqPostVar k η x j + η ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [seqPostVar_castSucc, seqPostVar_last]
    rw [← ih (Fin.init x), ← Matrix.det_submatrix_equiv_self (finSumUnitEquiv n),
      ← gram_comp_equiv, comp_finSumUnitEquiv, det_gram_sumElim_unit hk hη]

end Sequential

end GP

end
