import AsyncBO.GP.Kernel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Posterior kernel, staged conditioning and information gain

Rung 3a of the formalisation: the two matrix lemmas of Kandasamy et al. (2018) that the regret
bound imports, Lemma 7 (sum of posterior variances vs. information gain) and Lemma 10 (posterior
variance with missing observations).  Everything here is finite-dimensional linear algebra.

* `postKernel k A η` is the posterior kernel `k_A(x,x') = k(x,x') − k_{xA} G_A⁻¹ k_{Ax'}`.
  It is again a PSD kernel (`postKernel_isPSD`, by the Schur-complement criterion), and
  conditioning is *staged*: `postKernel k (A ⊕ B) η = postKernel (postKernel k A η) B η`
  (`postKernel_sumElim`, via the block inverse of `[[G_A, K_AB], [K_BA, G_B]]`).
* `infoGain k A η = ½ log det(I + η⁻² K_A)` is the information gain `I(f; y_A)` of Srinivas et
  al. (2010); `condInfoGain k η A B = infoGain (postKernel k A η) B η` is `I(f; y_B | y_A)`.
* **Lemma 7** (`sum_seqPostVar_le_infoGain`): `∑_j σ²_{j-1}(x_j) ≤ 2 I(f; y_x) / log(1 + η⁻²)`,
  from the determinant recursion `det_gram_eq_prod` of rung 0 and Bernoulli's inequality.
* **Lemma 10** (`postVar_le_exp_condInfoGain_mul`, `postVar_subset_le_mul`):
  `σ²_A(x) ≤ exp(2 I(f; y_B | y_A)) σ²_{A ∪ B}(x)`, so that under the paper's assumption (34),
  `IsInfoGainBound k η q ξ`, missing fewer than `q` observations costs at most a factor `ξ`.
  The proof is by induction along `B`, one location at a time, using staged conditioning and
  the one-point inequality `k(x,x) ≤ (1 + η⁻² k(b,b)) σ²_{b}(x)`, which is the Cauchy–Schwarz
  inequality `k(b,x)² ≤ k(x,x) k(b,b)` in disguise.
-/

open Matrix

noncomputable section

namespace GP

variable {X : Type*}

/-! ### Block systems with a symmetric top-left block -/

section Block

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq n] in
/-- `uᵀ A⁻¹ (B z) = (Bᵀ A⁻¹ u)ᵀ z` for symmetric `A`. -/
theorem dotProduct_inv_mulVec_mulVec (A : Matrix m m ℝ) (hA : Aᵀ = A) (B : Matrix m n ℝ)
    (u : m → ℝ) (z : n → ℝ) :
    u ⬝ᵥ A⁻¹ *ᵥ (B *ᵥ z) = (Bᵀ *ᵥ (A⁻¹ *ᵥ u)) ⬝ᵥ z := by
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
    ← Matrix.vecMul_transpose A⁻¹ u, Matrix.transpose_nonsing_inv, hA]

/-- Solving the block system `[[A, B], [Bᵀ, D]] z = (u, w)` via the Schur complement
`S = D − Bᵀ A⁻¹ B`: `z = (A⁻¹ u − A⁻¹ B r, r)` with `r = S⁻¹ (w − Bᵀ A⁻¹ u)`. -/
theorem inv_fromBlocks_mulVec_sumElim (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (hA : IsUnit A.det) (hS : IsUnit (D - Bᵀ * A⁻¹ * B).det)
    (hM : IsUnit (fromBlocks A B Bᵀ D).det) (u : m → ℝ) (w : n → ℝ) :
    (fromBlocks A B Bᵀ D)⁻¹ *ᵥ Sum.elim u w =
      Sum.elim (A⁻¹ *ᵥ u - A⁻¹ *ᵥ (B *ᵥ ((D - Bᵀ * A⁻¹ * B)⁻¹ *ᵥ (w - Bᵀ *ᵥ (A⁻¹ *ᵥ u)))))
        ((D - Bᵀ * A⁻¹ * B)⁻¹ *ᵥ (w - Bᵀ *ᵥ (A⁻¹ *ᵥ u))) := by
  set S := D - Bᵀ * A⁻¹ * B with hSdef
  set p := A⁻¹ *ᵥ u with hp
  set r := S⁻¹ *ᵥ (w - Bᵀ *ᵥ p) with hr
  clear_value S p r
  have hAp : A *ᵥ p = u := by
    rw [hp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  have hSr : S *ᵥ r = w - Bᵀ *ᵥ p := by
    rw [hr, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS, Matrix.one_mulVec]
  have key : fromBlocks A B Bᵀ D *ᵥ Sum.elim (p - A⁻¹ *ᵥ (B *ᵥ r)) r = Sum.elim u w := by
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    · rw [Matrix.mulVec_sub, hAp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA,
        Matrix.one_mulVec]
      abel
    · have h1 : S *ᵥ r = D *ᵥ r - Bᵀ *ᵥ (A⁻¹ *ᵥ (B *ᵥ r)) := by
        rw [hSdef, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_sub]
      calc Bᵀ *ᵥ p - Bᵀ *ᵥ (A⁻¹ *ᵥ (B *ᵥ r)) + D *ᵥ r
          = Bᵀ *ᵥ p + (D *ᵥ r - Bᵀ *ᵥ (A⁻¹ *ᵥ (B *ᵥ r))) := by abel
        _ = w := by rw [← h1, hSr]; abel
  rw [← key, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]

/-- The quadratic form of a symmetric block inverse, in Schur-complement form. -/
theorem sumElim_dotProduct_inv_fromBlocks_mulVec (A : Matrix m m ℝ) (hAt : Aᵀ = A)
    (B : Matrix m n ℝ) (D : Matrix n n ℝ) (hA : IsUnit A.det)
    (hS : IsUnit (D - Bᵀ * A⁻¹ * B).det) (hM : IsUnit (fromBlocks A B Bᵀ D).det)
    (u u' : m → ℝ) (w w' : n → ℝ) :
    Sum.elim u w ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ Sum.elim u' w' =
      u ⬝ᵥ A⁻¹ *ᵥ u' + (w - Bᵀ *ᵥ (A⁻¹ *ᵥ u)) ⬝ᵥ
        (D - Bᵀ * A⁻¹ * B)⁻¹ *ᵥ (w' - Bᵀ *ᵥ (A⁻¹ *ᵥ u')) := by
  rw [inv_fromBlocks_mulVec_sumElim A B D hA hS hM u' w', sumElim_dotProduct_sumElim,
    dotProduct_sub, sub_dotProduct, dotProduct_inv_mulVec_mulVec A hAt]
  ring

end Block

/-! ### The posterior kernel -/

section PostKernel

variable (k : X → X → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → X) (η : ℝ)

/-- The posterior kernel `k_A(x, x') = k(x,x') − k_{xA} G_A⁻¹ k_{Ax'}` after observing at `A`
with noise `η`. -/
def postKernel : X → X → ℝ :=
  fun x x' => k x x' - crossVec k A x ⬝ᵥ (gram k A η)⁻¹ *ᵥ crossVec k A x'

omit [Fintype ι] [DecidableEq ι] in
/-- The cross-kernel matrix `(k (A i) (B j))_{i j}`. -/
def crossMat {κ : Type} (B : κ → X) : Matrix ι κ ℝ := Matrix.of fun i j => k (A i) (B j)

variable {k A η}

theorem postKernel_apply (x x' : X) :
    postKernel k A η x x' = k x x' - crossVec k A x ⬝ᵥ (gram k A η)⁻¹ *ᵥ crossVec k A x' := rfl

theorem postKernel_self (x : X) : postKernel k A η x x = postVar k A η x := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem crossMat_apply {κ : Type} (B : κ → X) (i : ι) (j : κ) :
    crossMat k A B i j = k (A i) (B j) := rfl

section Blocks

variable {κ : Type} [Fintype κ] (B : κ → X)

omit [Fintype ι] [Fintype κ] in
/-- The Gram matrix of `A ⊕ B` in symmetric block form. -/
theorem gram_sumElim_crossMat (hk : IsPSDKernel k) [DecidableEq κ] :
    gram k (Sum.elim A B) η =
      fromBlocks (gram k A η) (crossMat k A B) (crossMat k A B)ᵀ (gram k B η) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [gram, Matrix.one_apply]
  · simp [gram]
  · simp [gram, hk.symm (B i) (A j)]
  · simp [gram, Matrix.one_apply]

omit [Fintype κ] in
/-- The kernel matrix of the posterior kernel is the Schur complement `K_BB − K_BA G⁻¹ K_AB`. -/
theorem kernelMatrix_postKernel :
    kernelMatrix (postKernel k A η) B =
      kernelMatrix k B - (crossMat k A B)ᵀ * (gram k A η)⁻¹ * crossMat k A B := by
  ext j j'
  rw [kernelMatrix_apply, postKernel_apply, Matrix.dotProduct_mulVec, Matrix.sub_apply,
    kernelMatrix_apply]
  congr 1

omit [Fintype κ] in
theorem crossVec_postKernel (x : X) :
    crossVec (postKernel k A η) B x =
      crossVec k B x - (crossMat k A B)ᵀ *ᵥ ((gram k A η)⁻¹ *ᵥ crossVec k A x) := by
  ext j
  change k (B j) x - crossVec k A (B j) ⬝ᵥ (gram k A η)⁻¹ *ᵥ crossVec k A x =
    crossVec k B x j - ((crossMat k A B)ᵀ *ᵥ ((gram k A η)⁻¹ *ᵥ crossVec k A x)) j
  congr 1

omit [Fintype κ] in
theorem gram_postKernel [DecidableEq κ] :
    gram (postKernel k A η) B η =
      gram k B η - (crossMat k A B)ᵀ * (gram k A η)⁻¹ * crossMat k A B := by
  have h := kernelMatrix_postKernel (k := k) (A := A) (η := η) B
  calc gram (postKernel k A η) B η = kernelMatrix (postKernel k A η) B + η ^ 2 • 1 := rfl
    _ = kernelMatrix k B + η ^ 2 • 1 - (crossMat k A B)ᵀ * (gram k A η)⁻¹ * crossMat k A B := by
        rw [h]; abel
    _ = _ := rfl

/-- The block matrix `[[G_A, K_AB], [K_BA, K_BB]]` is positive semidefinite. -/
theorem fromBlocks_gram_crossMat_posSemidef (hk : IsPSDKernel k) :
    (fromBlocks (gram k A η) (crossMat k A B) (crossMat k A B)ᴴ
      (kernelMatrix k B)).PosSemidef := by
  classical
  have : fromBlocks (gram k A η) (crossMat k A B) (crossMat k A B)ᴴ (kernelMatrix k B) =
      kernelMatrix k (Sum.elim A B) +
        Matrix.diagonal (Sum.elim (fun _ : ι => η ^ 2) fun _ : κ => 0) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · by_cases hij : i = j <;> simp [gram, hij]
    · simp
    · simp [hk.symm (A j) (B i)]
    · by_cases hij : i = j <;> simp [hij]
  rw [this]
  exact (hk _).add (Matrix.posSemidef_diagonal_iff.2 (by
    rintro (_ | _)
    · exact sq_nonneg η
    · exact le_rfl))

end Blocks

/-- The posterior kernel is again a PSD kernel (Schur-complement criterion). -/
theorem postKernel_isPSD (hk : IsPSDKernel k) (hη : 0 < η) : IsPSDKernel (postKernel k A η) := by
  intro κ _ B
  classical
  have hG : Invertible (gram k A η) := Matrix.invertibleOfIsUnitDet _ (gram_isUnit_det hk hη)
  have h := (Matrix.PosDef.fromBlocks₁₁ (crossMat k A B) (kernelMatrix k B)
    (gram_posDef hk hη)).1 (fromBlocks_gram_crossMat_posSemidef (A := A) (η := η) B hk)
  rw [kernelMatrix_postKernel, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

/-- The posterior variance is nonnegative. -/
theorem postVar_nonneg (hk : IsPSDKernel k) (hη : 0 < η) (x : X) : 0 ≤ postVar k A η x :=
  (postKernel_isPSD hk hη (fun _ : Unit => x)).diag_nonneg (i := ())

/-- **Staged conditioning**: conditioning on `A ⊕ B` is conditioning on `A`, then on `B`. -/
theorem postKernel_sumElim (hk : IsPSDKernel k) (hη : 0 < η) {κ : Type} [Fintype κ]
    [DecidableEq κ] (B : κ → X) :
    postKernel k (Sum.elim A B) η = postKernel (postKernel k A η) B η := by
  funext x x'
  have hG : IsUnit (gram k A η).det := gram_isUnit_det hk hη
  have hS : IsUnit (gram k B η - (crossMat k A B)ᵀ * (gram k A η)⁻¹ * crossMat k A B).det := by
    rw [← gram_postKernel]; exact gram_isUnit_det (postKernel_isPSD hk hη) hη
  have hM : IsUnit (fromBlocks (gram k A η) (crossMat k A B) (crossMat k A B)ᵀ
      (gram k B η)).det := by
    rw [← gram_sumElim_crossMat B hk]; exact gram_isUnit_det hk hη
  change k x x' - crossVec k (Sum.elim A B) x ⬝ᵥ (gram k (Sum.elim A B) η)⁻¹ *ᵥ
      crossVec k (Sum.elim A B) x' =
    postKernel k A η x x' - crossVec (postKernel k A η) B x ⬝ᵥ
      (gram (postKernel k A η) B η)⁻¹ *ᵥ crossVec (postKernel k A η) B x'
  rw [crossVec_postKernel, crossVec_postKernel, gram_postKernel, postKernel_apply,
    gram_sumElim_crossMat B hk, crossVec_sumElim, crossVec_sumElim,
    sumElim_dotProduct_inv_fromBlocks_mulVec _ (gram_transpose hk) _ _ hG hS hM]
  ring

theorem postVar_sumElim_eq (hk : IsPSDKernel k) (hη : 0 < η) {κ : Type} [Fintype κ]
    [DecidableEq κ] (B : κ → X) (x : X) :
    postVar k (Sum.elim A B) η x = postVar (postKernel k A η) B η x := by
  rw [← postKernel_self, postKernel_sumElim hk hη, postKernel_self]

/-! ### Reindexing -/

omit [Fintype ι] [DecidableEq ι] in
theorem crossVec_comp_equiv {κ : Type} (e : κ ≃ ι) (x : X) :
    crossVec k (A ∘ e) x = crossVec k A x ∘ e := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem kernelMatrix_comp_equiv {κ : Type} (e : κ ≃ ι) :
    kernelMatrix k (A ∘ e) = (kernelMatrix k A).submatrix e e := rfl

theorem postVar_comp_equiv {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (x : X) :
    postVar k (A ∘ e) η x = postVar k A η x := by
  unfold postVar
  rw [crossVec_comp_equiv, gram_comp_equiv, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    comp_equiv_dotProduct_comp_equiv]

theorem postMean_comp_equiv {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (y : ι → ℝ)
    (x : X) : postMean k (A ∘ e) η (y ∘ e) x = postMean k A η y x := by
  unfold postMean
  rw [crossVec_comp_equiv, gram_comp_equiv, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    comp_equiv_dotProduct_comp_equiv]

theorem det_one_add_smul_kernelMatrix_comp_equiv (c : ℝ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) :
    (1 + c • kernelMatrix k (A ∘ e)).det = (1 + c • kernelMatrix k A).det := by
  have : (1 + c • kernelMatrix k A).submatrix e e = 1 + c • kernelMatrix k (A ∘ e) := by
    ext i j
    simp [Matrix.one_apply, kernelMatrix]
  rw [← this, Matrix.det_submatrix_equiv_self]

end PostKernel

/-! ### Information gain -/

section InfoGain

variable {k : X → X → ℝ} {η : ℝ}

/-- The information gain `I(f; y_A) = ½ log det(I + η⁻² K_A)` of observing `f` at `A` through
noise of standard deviation `η`. -/
def infoGain (k : X → X → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → X) (η : ℝ) : ℝ :=
  (1 / 2) * Real.log (1 + (η ^ 2)⁻¹ • kernelMatrix k A).det

/-- The conditional information gain `I(f; y_B | y_A)`: the information gain of `B` under the
posterior kernel given `A`. -/
def condInfoGain (k : X → X → ℝ) (η : ℝ) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : ι → X) (B : κ → X) : ℝ :=
  infoGain (postKernel k A η) B η

/-- `det(I + η⁻² K_x) = ∏_j (1 + η⁻² σ²_{j-1}(x_j))` along a sequence of locations. -/
theorem det_one_add_smul_kernelMatrix (hk : IsPSDKernel k) (hη : 0 < η) {n : ℕ}
    (x : Fin n → X) :
    (1 + (η ^ 2)⁻¹ • kernelMatrix k x).det =
      ∏ j : Fin n, (1 + (η ^ 2)⁻¹ * seqPostVar k η x j) := by
  have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη.ne'
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) + (η ^ 2)⁻¹ • kernelMatrix k x =
      (η ^ 2)⁻¹ • gram k x η := by
    rw [gram, smul_add, smul_smul, inv_mul_cancel₀ hη2, one_smul, add_comm]
  have h2 : ((η ^ 2)⁻¹) ^ n = ∏ _j : Fin n, (η ^ 2)⁻¹ := (Fin.prod_const n _).symm
  rw [h1, Matrix.det_smul, det_gram_eq_prod hk hη, Fintype.card_fin, h2,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_add, inv_mul_cancel₀ hη2, add_comm]

theorem det_one_add_smul_kernelMatrix_pos (hk : IsPSDKernel k) (hη : 0 < η) {κ : Type}
    [Fintype κ] [DecidableEq κ] (B : κ → X) :
    0 < (1 + (η ^ 2)⁻¹ • kernelMatrix k B).det := by
  let e := Fintype.equivFin κ
  rw [← det_one_add_smul_kernelMatrix_comp_equiv (A := B) _ e.symm,
    det_one_add_smul_kernelMatrix hk hη]
  refine Finset.prod_pos fun j _ => ?_
  have h0 : 0 ≤ (η ^ 2)⁻¹ * seqPostVar k η (B ∘ e.symm) j :=
    mul_nonneg (inv_nonneg.2 (sq_nonneg η)) (postVar_nonneg hk hη _)
  linarith

/-- `s ≤ log(1 + c s) / log(1 + c)` for `s ∈ [0, 1]` and `c > 0` (Bernoulli's inequality). -/
theorem le_log_div_log {c s : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ≤ Real.log (1 + c * s) / Real.log (1 + c) := by
  have hlog : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlog]
  have h := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ c) hs0 hs1
  have h1 : 0 < (1 + c) ^ s := Real.rpow_pos_of_pos (by linarith) s
  calc s * Real.log (1 + c) = Real.log ((1 + c) ^ s) := (Real.log_rpow (by linarith) s).symm
    _ ≤ Real.log (1 + c * s) :=
        (Real.log_le_log_iff h1 (by nlinarith)).2 (by linarith)

/-- **Lemma 7** (Kandasamy et al. 2018, after Srinivas et al. 2010, Lemma 5.4): along any
sequence of locations, `∑_j σ²_{j-1}(x_j) ≤ 2 I(f; y_x) / log(1 + η⁻²)`, provided
`k(x,x) ≤ 1`. -/
theorem sum_seqPostVar_le_infoGain (hk : IsPSDKernel k) (hη : 0 < η) (hk1 : ∀ x, k x x ≤ 1)
    {n : ℕ} (x : Fin n → X) :
    ∑ j, seqPostVar k η x j ≤ 2 / Real.log (1 + (η ^ 2)⁻¹) * infoGain k x η := by
  have hc : 0 < (η ^ 2)⁻¹ := by positivity
  have hs : ∀ j, 0 ≤ seqPostVar k η x j ∧ seqPostVar k η x j ≤ 1 := fun j =>
    ⟨postVar_nonneg hk hη _, (postVar_le_diag hk hη _).trans (hk1 _)⟩
  have hpos : ∀ j, 1 + (η ^ 2)⁻¹ * seqPostVar k η x j ≠ 0 := fun j =>
    (by have := mul_nonneg hc.le (hs j).1; linarith :
      (0 : ℝ) < 1 + (η ^ 2)⁻¹ * seqPostVar k η x j).ne'
  calc ∑ j, seqPostVar k η x j
      ≤ ∑ j, Real.log (1 + (η ^ 2)⁻¹ * seqPostVar k η x j) / Real.log (1 + (η ^ 2)⁻¹) :=
        Finset.sum_le_sum fun j _ => le_log_div_log hc (hs j).1 (hs j).2
    _ = (1 / Real.log (1 + (η ^ 2)⁻¹)) *
          Real.log (∏ j, (1 + (η ^ 2)⁻¹ * seqPostVar k η x j)) := by
        rw [Real.log_prod fun j _ => hpos j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 2 / Real.log (1 + (η ^ 2)⁻¹) * infoGain k x η := by
        rw [infoGain, det_one_add_smul_kernelMatrix hk hη]
        ring

end InfoGain

/-! ### Lemma 10: posterior variance with missing observations -/

section Missing

variable {k : X → X → ℝ} {η : ℝ}

/-- The one-point step of Lemma 10: `k(x,x) ≤ (1 + η⁻² k(b,b)) · σ²_{b}(x)`. -/
theorem diag_le_mul_postVar_single (hk : IsPSDKernel k) (hη : 0 < η) (b x : X) :
    k x x ≤ (1 + (η ^ 2)⁻¹ * k b b) * postVar k (fun _ : Unit => b) η x := by
  have hb : 0 ≤ k b b := (hk fun _ : Unit => b).diag_nonneg (i := ())
  have hd : 0 < k b b + η ^ 2 := by have := pow_pos hη 2; linarith
  have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη.ne'
  have hcs : k b x ^ 2 ≤ k x x * k b b := by
    have h := (hk ![x, b]).det_nonneg
    have h2 : kernelMatrix k ![x, b] = !![k x x, k x b; k b x, k b b] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h2, Matrix.det_fin_two_of, hk.symm x b] at h
    nlinarith [h]
  have hvar : postVar k (fun _ : Unit => b) η x = k x x - k b x ^ 2 / (k b b + η ^ 2) := by
    have hw := gram_mulVec_inv_mulVec (A := fun _ : Unit => b) hk hη
      (crossVec k (fun _ : Unit => b) x)
    set w := (gram k (fun _ : Unit => b) η)⁻¹ *ᵥ crossVec k (fun _ : Unit => b) x with hw_def
    have hw' : (k b b + η ^ 2) * w () = k b x := by
      have := congrFun hw ()
      simpa [gram, Matrix.mulVec, dotProduct, crossVec] using this
    have hw'' : w () = k b x / (k b b + η ^ 2) := by
      rw [eq_div_iff hd.ne', mul_comm]; exact hw'
    unfold postVar
    rw [← hw_def]
    simp [dotProduct, crossVec, hw'']
    ring
  rw [hvar]
  have h3 : (1 + (η ^ 2)⁻¹ * k b b) * (k x x - k b x ^ 2 / (k b b + η ^ 2)) - k x x =
      (k x x * k b b - k b x ^ 2) / η ^ 2 := by
    field_simp
    ring
  have h4 : 0 ≤ (k x x * k b b - k b x ^ 2) / η ^ 2 := div_nonneg (by linarith) (sq_nonneg η)
  linarith

/-- Lemma 10 along a sequence: `k(x,x) ≤ ∏_j (1 + η⁻² σ²_{j-1}(b_j)) · σ²_b(x)`. -/
theorem diag_le_prod_mul_postVar (hk : IsPSDKernel k) (hη : 0 < η) {m : ℕ} (b : Fin m → X)
    (x : X) :
    k x x ≤ (∏ j, (1 + (η ^ 2)⁻¹ * seqPostVar k η b j)) * postVar k b η x := by
  induction m with
  | zero => simp [postVar, dotProduct]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [seqPostVar_castSucc, seqPostVar_last]
    have hre : postVar k b η x =
        postVar (postKernel k (Fin.init b) η) (fun _ : Unit => b (Fin.last m)) η x := by
      rw [← postVar_comp_equiv (finSumUnitEquiv m), comp_finSumUnitEquiv, ← postKernel_self,
        postKernel_sumElim (A := Fin.init b) hk hη (fun _ : Unit => b (Fin.last m)),
        postKernel_self]
    rw [hre]
    have hk' : IsPSDKernel (postKernel k (Fin.init b) η) := postKernel_isPSD hk hη
    have hprod : 0 ≤ ∏ j : Fin m, (1 + (η ^ 2)⁻¹ * seqPostVar k η (Fin.init b) j) :=
      Finset.prod_nonneg fun j _ => by
        have h0 : 0 ≤ (η ^ 2)⁻¹ * seqPostVar k η (Fin.init b) j :=
          mul_nonneg (inv_nonneg.2 (sq_nonneg η)) (postVar_nonneg hk hη _)
        linarith
    calc k x x
        ≤ (∏ j : Fin m, (1 + (η ^ 2)⁻¹ * seqPostVar k η (Fin.init b) j)) *
            postVar k (Fin.init b) η x := ih (Fin.init b)
      _ = (∏ j : Fin m, (1 + (η ^ 2)⁻¹ * seqPostVar k η (Fin.init b) j)) *
            postKernel k (Fin.init b) η x x := rfl
      _ ≤ (∏ j : Fin m, (1 + (η ^ 2)⁻¹ * seqPostVar k η (Fin.init b) j)) *
            ((1 + (η ^ 2)⁻¹ * postKernel k (Fin.init b) η (b (Fin.last m)) (b (Fin.last m))) *
              postVar (postKernel k (Fin.init b) η) (fun _ : Unit => b (Fin.last m)) η x) :=
          mul_le_mul_of_nonneg_left (diag_le_mul_postVar_single hk' hη _ _) hprod
      _ = _ := by rw [postKernel_self]; ring

/-- Lemma 10 for an arbitrary finite set of additional locations `B`:
`k(x,x) ≤ det(I + η⁻² K_B) · σ²_B(x)`. -/
theorem diag_le_det_mul_postVar (hk : IsPSDKernel k) (hη : 0 < η) {κ : Type} [Fintype κ]
    [DecidableEq κ] (B : κ → X) (x : X) :
    k x x ≤ (1 + (η ^ 2)⁻¹ • kernelMatrix k B).det * postVar k B η x := by
  let e := Fintype.equivFin κ
  rw [← det_one_add_smul_kernelMatrix_comp_equiv (A := B) _ e.symm,
    ← postVar_comp_equiv (A := B) e.symm x, det_one_add_smul_kernelMatrix hk hη]
  exact diag_le_prod_mul_postVar hk hη _ x

/-- **Lemma 10** (Kandasamy et al. 2018, after Desautels et al. 2014): conditioning on the
additional locations `B` shrinks the posterior variance by at most `exp(2 I(f; y_B | y_A))`. -/
theorem postVar_le_exp_condInfoGain_mul (hk : IsPSDKernel k) (hη : 0 < η) {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : ι → X) {κ : Type} [Fintype κ] [DecidableEq κ] (B : κ → X) (x : X) :
    postVar k A η x ≤
      Real.exp (2 * condInfoGain k η A B) * postVar k (Sum.elim A B) η x := by
  have hk' : IsPSDKernel (postKernel k A η) := postKernel_isPSD hk hη
  have hdet := det_one_add_smul_kernelMatrix_pos hk' hη B
  have hexp : Real.exp (2 * condInfoGain k η A B) =
      (1 + (η ^ 2)⁻¹ • kernelMatrix (postKernel k A η) B).det := by
    have : 2 * condInfoGain k η A B =
        Real.log (1 + (η ^ 2)⁻¹ • kernelMatrix (postKernel k A η) B).det := by
      rw [condInfoGain, infoGain]; ring
    rw [this, Real.exp_log hdet]
  rw [hexp, postVar_sumElim_eq (A := A) hk hη B x]
  exact diag_le_det_mul_postVar hk' hη B x

/-- The paper's assumption (34) on the pending evaluations: the conditional information gain of
fewer than `q` locations, given any data, is at most `½ log ξ`. -/
def IsInfoGainBound (k : X → X → ℝ) (η : ℝ) (q : ℕ) (ξ : ℝ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : ι → X)
    (B : κ → X), Fintype.card κ < q → condInfoGain k η A B ≤ (1 / 2) * Real.log ξ

section Subset

variable {α : Type} [DecidableEq α]

/-- `S ⊕ (T \ S) ≃ T` for finsets `S ⊆ T`. -/
def sumSdiffEquiv {S T : Finset α} (h : S ⊆ T) : ↥S ⊕ ↥(T \ S) ≃ ↥T :=
  Equiv.ofBijective
    (Sum.elim (fun i => ⟨i, h i.property⟩) fun i => ⟨i, (Finset.mem_sdiff.1 i.property).1⟩)
    ⟨Function.Injective.sumElim (fun i j hij => Subtype.ext (by simpa using hij))
      (fun i j hij => Subtype.ext (by simpa using hij))
      (fun i j hij => (Finset.mem_sdiff.1 j.property).2 (by
        have h' : (i : α) = j := by simpa using hij
        exact h' ▸ i.property)),
     fun i => by
      by_cases hi : (i : α) ∈ S
      · exact ⟨Sum.inl ⟨i, hi⟩, Subtype.ext rfl⟩
      · exact ⟨Sum.inr ⟨i, Finset.mem_sdiff.2 ⟨i.property, hi⟩⟩, Subtype.ext rfl⟩⟩

/-- Lemma 10 for nested finsets of observation indices. -/
theorem postVar_subset_le (hk : IsPSDKernel k) (hη : 0 < η) {S T : Finset α} (hST : S ⊆ T)
    (a : α → X) (x : X) :
    postVar k (fun i : ↥S => a i) η x ≤
      Real.exp (2 * condInfoGain k η (fun i : ↥S => a i) fun i : ↥(T \ S) => a i) *
        postVar k (fun i : ↥T => a i) η x := by
  have h := postVar_le_exp_condInfoGain_mul hk hη (fun i : ↥S => a i)
    (fun i : ↥(T \ S) => a i) x
  have hre : postVar k (Sum.elim (fun i : ↥S => a i) fun i : ↥(T \ S) => a i) η x =
      postVar k (fun i : ↥T => a i) η x := by
    rw [← postVar_comp_equiv (sumSdiffEquiv hST) x]
    congr 1
    funext i
    rcases i with i | i <;> rfl
  rwa [hre] at h

/-- **Lemma 10** in the form used in the paper: if `S ⊆ T` and fewer than `q` observations are
missing, then `σ²_S(x) ≤ ξ_q σ²_T(x)` under the assumption `IsInfoGainBound k η q ξ`. -/
theorem postVar_subset_le_mul (hk : IsPSDKernel k) (hη : 0 < η) {q : ℕ} {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ : IsInfoGainBound k η q ξ) {S T : Finset α} (hST : S ⊆ T) (hq : (T \ S).card < q)
    (a : α → X) (x : X) :
    postVar k (fun i : ↥S => a i) η x ≤ ξ * postVar k (fun i : ↥T => a i) η x := by
  refine (postVar_subset_le hk hη hST a x).trans
    (mul_le_mul_of_nonneg_right ?_ (postVar_nonneg hk hη x))
  have h := hξ (fun i : ↥S => a i) (fun i : ↥(T \ S) => a i)
    (by rw [Fintype.card_coe]; exact hq)
  calc Real.exp (2 * condInfoGain k η (fun i : ↥S => a i) fun i : ↥(T \ S) => a i)
      ≤ Real.exp (2 * ((1 / 2) * Real.log ξ)) := Real.exp_le_exp.2 (by linarith)
    _ = ξ := by
        rw [show 2 * ((1 / 2) * Real.log ξ) = Real.log ξ by ring, Real.exp_log hξ0]

end Subset

/-! ### The sequential posterior variance as a finset-indexed one -/

/-- `Fin j ≃ Finset.Iio j` for `j : Fin n`. -/
def finIioEquiv {n : ℕ} (j : Fin n) : Fin j.val ≃ ↥(Finset.Iio j) where
  toFun i := ⟨Fin.castLE j.isLt.le i, Finset.mem_Iio.2 (Fin.lt_def.2 i.isLt)⟩
  invFun i := ⟨(i : Fin n).val, Fin.lt_def.1 (Finset.mem_Iio.1 i.property)⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

/-- `σ²_{j-1}(x_j)` is the posterior variance given the observations indexed by `Iio j`. -/
theorem seqPostVar_eq_postVar_Iio {n : ℕ} (a : Fin n → X) (j : Fin n) :
    seqPostVar k η a j = postVar k (fun i : ↥(Finset.Iio j) => a i) η (a j) := by
  rw [← postVar_comp_equiv (finIioEquiv j) (a j)]
  rfl

end Missing

end GP

end
