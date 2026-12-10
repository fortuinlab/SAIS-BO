import AsyncBO.GP.Gaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The Gaussian-process observation model

Rung 2a of the formalisation.  We introduce the probabilistic model of the paper:

* `IsCenteredGP f k P`: `f : X → Ω → ℝ` is a centred Gaussian process with covariance kernel
  `k`, i.e. `f ~ GP(0, k)`;
* `IsWhiteNoise ε η P`: `ε : ι → Ω → ℝ` is centred jointly Gaussian noise with
  `Cov(ε i, ε j) = η² δᵢⱼ` (iid `𝒩(0, η²)` noise is the standard instance);
* the observations of a design `A : ι → X` are `noisyObs f A ε i = f (A i) + ε i`.

The main result, `IsCenteredGP.isCenteredGaussianPair`, shows that for every fixed design `A`
and test point `x₀`, the pair `(f x₀, noisyObs f A ε)` satisfies the hypothesis
`IsCenteredGaussianPair` of rung 1 with the kernel covariance structure
`Var = k x₀ x₀`, `Cov(f x₀, y) = k_{Ax₀}`, `Cov(y, y) = K_A + η² I`.  Consequently the
posterior-mean and posterior-law statements of rung 1 hold in the model:
`IsCenteredGP.condExp_eq_postMean`, `IsCenteredGP.map_resid`,
`IsCenteredGP.condExp_comp_resid`.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory

noncomputable section

namespace GP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Type*}

/-- `f` is a centred Gaussian process with covariance kernel `k`: `f ~ GP(0, k)`. -/
structure IsCenteredGP (f : X → Ω → ℝ) (k : X → X → ℝ) (P : Measure Ω) : Prop where
  meas : ∀ x, Measurable (f x)
  isGaussianProcess : IsGaussianProcess f P
  mean : ∀ x, P[f x] = 0
  cov : ∀ x y, cov[f x, f y; P] = k x y

/-- `ε` is centred jointly Gaussian noise with `Cov(ε i, ε j) = η² δᵢⱼ`. -/
structure IsWhiteNoise {ι : Type} [DecidableEq ι] (ε : ι → Ω → ℝ) (η : ℝ) (P : Measure Ω) :
    Prop where
  meas : ∀ i, Measurable (ε i)
  hasGaussianLaw : HasGaussianLaw (fun ω i => ε i ω) P
  mean : ∀ i, P[ε i] = 0
  cov : ∀ i j, cov[ε i, ε j; P] = if i = j then η ^ 2 else 0

/-- The noisy observations `y_i = f (A i) + ε i` of the design `A`. -/
def noisyObs (f : X → Ω → ℝ) {ι : Type} (A : ι → X) (ε : ι → Ω → ℝ) : ι → Ω → ℝ :=
  fun i => f (A i) + ε i

/-- The process `f` as a random element of the path space `X → ℝ`. -/
abbrev path (f : X → Ω → ℝ) : Ω → X → ℝ := fun ω x => f x ω

namespace IsCenteredGP

variable {f : X → Ω → ℝ} {k : X → X → ℝ}

theorem hasGaussianLaw_eval (hf : IsCenteredGP f k P) (x : X) : HasGaussianLaw (f x) P :=
  hf.isGaussianProcess.hasGaussianLaw_eval x

theorem isProbabilityMeasure (hf : IsCenteredGP f k P) : IsProbabilityMeasure P :=
  hf.isGaussianProcess.isProbabilityMeasure

theorem memLp_two (hf : IsCenteredGP f k P) (x : X) : MemLp (f x) 2 P :=
  (hf.hasGaussianLaw_eval x).memLp_two

theorem integrable (hf : IsCenteredGP f k P) (x : X) : Integrable (f x) P :=
  (hf.hasGaussianLaw_eval x).integrable

/-- A covariance kernel is symmetric. -/
theorem symm (hf : IsCenteredGP f k P) (x y : X) : k x y = k y x := by
  rw [← hf.cov, covariance_comm, hf.cov]

/-- The finite-dimensional marginal `(f x₀, (f (A i))ᵢ)` is a Gaussian vector. -/
theorem hasGaussianLaw_pair (hf : IsCenteredGP f k P) {ι : Type} [Fintype ι] (x₀ : X)
    (A : ι → X) : HasGaussianLaw (fun ω => (f x₀ ω, fun i => f (A i) ω)) P := by
  have h := (hf.isGaussianProcess.comp_right fun o : Option ι => o.elim x₀ A).hasGaussianLaw
    Finset.univ
  let L : (↥(Finset.univ : Finset (Option ι)) → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
    (ContinuousLinearMap.proj ⟨none, Finset.mem_univ _⟩).prod
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨some i, Finset.mem_univ _⟩)
  have := h.map_fun L
  convert this using 1
  funext ω
  ext <;> simp [L, Finset.restrict]

end IsCenteredGP

namespace IsWhiteNoise

variable {ι : Type} [DecidableEq ι] {ε : ι → Ω → ℝ} {η : ℝ}

theorem hasGaussianLaw_eval (hε : IsWhiteNoise ε η P) (i : ι) : HasGaussianLaw (ε i) P :=
  hε.hasGaussianLaw.eval i

theorem memLp_two (hε : IsWhiteNoise ε η P) (i : ι) : MemLp (ε i) 2 P :=
  (hε.hasGaussianLaw_eval i).memLp_two

theorem integrable (hε : IsWhiteNoise ε η P) (i : ι) : Integrable (ε i) P :=
  (hε.hasGaussianLaw_eval i).integrable

end IsWhiteNoise

section Independence

variable {f : X → Ω → ℝ} {ι : Type} {ε : ι → Ω → ℝ}

/-- If the process is independent of the noise, so is each value `f x` of each `ε i`. -/
theorem indepFun_eval_eval (hind : IndepFun (path f) (obsVec ε) P) (x : X) (i : ι) :
    IndepFun (f x) (ε i) P :=
  hind.comp (measurable_pi_apply x) (measurable_pi_apply i)

theorem indepFun_pair (hind : IndepFun (path f) (obsVec ε) P) (x₀ : X) (A : ι → X) :
    IndepFun (fun ω => (f x₀ ω, fun i => f (A i) ω)) (obsVec ε) P :=
  hind.comp (φ := fun g : X → ℝ => (g x₀, fun i => g (A i))) (ψ := id)
    ((measurable_pi_apply x₀).prodMk (measurable_pi_iff.2 fun i => measurable_pi_apply (A i)))
    measurable_id

end Independence

namespace IsCenteredGP

variable {f : X → Ω → ℝ} {k : X → X → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {ε : ι → Ω → ℝ} {η : ℝ}

/-- **The observation model is a centred Gaussian pair.**  If `f ~ GP(0, k)` is observed
through independent white noise of variance `η²` at the design `A`, then for every `x₀` the
pair `(f x₀, y_A)` is a centred Gaussian pair with `Var(f x₀) = k x₀ x₀`,
`Cov(f x₀, y_A) = k_{Ax₀}` and `Cov(y_A, y_A) = K_A + η² I`. -/
theorem isCenteredGaussianPair (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P)
    (hind : IndepFun (path f) (obsVec ε) P) (A : ι → X) (x₀ : X) :
    IsCenteredGaussianPair (f x₀) (noisyObs f A ε) (k x₀ x₀) (crossVec k A x₀) (gram k A η)
      P where
  meas_Z := hf.meas x₀
  meas_Y i := (hf.meas (A i)).add (hε.meas i)
  hasGaussianLaw := by
    have hjoint := IndepFun.hasGaussianLaw (hf.hasGaussianLaw_pair x₀ A) hε.hasGaussianLaw
      (indepFun_pair hind x₀ A)
    let L : (ℝ × (ι → ℝ)) × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
      ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × (ι → ℝ)) (ι → ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp
            (ContinuousLinearMap.fst ℝ (ℝ × (ι → ℝ)) (ι → ℝ)) +
          ContinuousLinearMap.snd ℝ (ℝ × (ι → ℝ)) (ι → ℝ))
    have := hjoint.map_fun L
    convert this using 1
    funext ω
    ext <;> simp [L, noisyObs, obsVec]
  mean_Z := hf.mean x₀
  mean_Y i := by
    simp only [noisyObs, Pi.add_apply]
    rw [integral_add (hf.integrable (A i)) (hε.integrable i), hf.mean, hε.mean, add_zero]
  cov_ZZ := hf.cov x₀ x₀
  cov_ZY i := by
    have := hf.isProbabilityMeasure
    simp only [noisyObs]
    rw [covariance_add_right (hf.memLp_two x₀) (hf.memLp_two (A i)) (hε.memLp_two i),
      (indepFun_eval_eval hind x₀ i).covariance_eq_zero (hf.memLp_two x₀) (hε.memLp_two i),
      add_zero, hf.cov]
    exact hf.symm x₀ (A i)
  cov_YY i j := by
    have := hf.isProbabilityMeasure
    simp only [noisyObs]
    rw [covariance_add_left (hf.memLp_two (A i)) (hε.memLp_two i)
        ((hf.memLp_two (A j)).add (hε.memLp_two j)),
      covariance_add_right (hf.memLp_two (A i)) (hf.memLp_two (A j)) (hε.memLp_two j),
      covariance_add_right (hε.memLp_two i) (hf.memLp_two (A j)) (hε.memLp_two j),
      (indepFun_eval_eval hind (A i) j).covariance_eq_zero (hf.memLp_two (A i)) (hε.memLp_two j),
      covariance_comm (ε i) (f (A j)),
      (indepFun_eval_eval hind (A j) i).covariance_eq_zero (hf.memLp_two (A j)) (hε.memLp_two i),
      hf.cov, hε.cov]
    simp only [gram, Matrix.add_apply, kernelMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, add_zero, zero_add]
    split_ifs <;> ring

/-! ### The posterior in the observation model -/

variable (hk : IsPSDKernel k) (hη : 0 < η) (hf : IsCenteredGP f k P) (hε : IsWhiteNoise ε η P)
  (hind : IndepFun (path f) (obsVec ε) P) (A : ι → X) (x₀ : X)
include hk hη hf hε hind

/-- **GP posterior mean in the model**: `𝔼[f x₀ | y_A] = μ_A(x₀)` almost surely. -/
theorem condExp_eq_postMean :
    P[f x₀ | obsSigma (noisyObs f A ε)] =ᵐ[P]
      fun ω => postMean k A η (obsVec (noisyObs f A ε) ω) x₀ :=
  gp_condExp_eq_postMean hk hη x₀ (hf.isCenteredGaussianPair hε hind A x₀)

/-- **GP posterior law in the model**: `f x₀ − μ_A(x₀) ~ 𝒩(0, σ²_A(x₀))`. -/
theorem map_resid :
    P.map (resid (f x₀) (gram k A η) (crossVec k A x₀) (noisyObs f A ε))
      = gaussianReal 0 (postVar k A η x₀).toNNReal :=
  gp_map_resid hk hη x₀ (hf.isCenteredGaussianPair hε hind A x₀)

/-- The residual `f x₀ − μ_A(x₀)` is independent of the observations `y_A`. -/
theorem indepFun_resid :
    IndepFun (resid (f x₀) (gram k A η) (crossVec k A x₀) (noisyObs f A ε))
      (obsVec (noisyObs f A ε)) P :=
  gp_indepFun_resid hk hη x₀ (hf.isCenteredGaussianPair hε hind A x₀)

/-- **Conditional law of the residual in the model**: for measurable `φ`,
`𝔼[φ(f x₀ − μ_A(x₀)) | y_A] = ∫ φ d𝒩(0, σ²_A(x₀))`. -/
theorem condExp_comp_resid {φ : ℝ → ℝ} (hφ : Measurable φ) :
    P[φ ∘ resid (f x₀) (gram k A η) (crossVec k A x₀) (noisyObs f A ε) |
        obsSigma (noisyObs f A ε)] =ᵐ[P]
      fun _ => ∫ r, φ r ∂(gaussianReal 0 (postVar k A η x₀).toNNReal) :=
  (hf.isCenteredGaussianPair hε hind A x₀).condExp_comp_resid (gram_isUnit_det hk hη) hφ

end IsCenteredGP

end GP

end
