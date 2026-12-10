# A Lean 4 proof of Theorem 2 of *Standard Acquisition Is Sufficient for Asynchronous Bayesian Optimization*

This directory contains a machine-checked proof, in Lean 4 with Mathlib, of the Bayes simple
regret bound for asynchronous upper confidence bound (UCB) optimisation — Theorem 2 of
[arXiv:2603.13501](https://arxiv.org/abs/2603.13501) (AISTATS 2026), together with the lemmas of
Kandasamy, Krishnamurthy, Schneider and Póczos (AISTATS 2018) that it builds on.

The final theorem is `GP.bayesSimpleRegret_le_ucb_cube_random` in
[`AsyncBO/GP/Schedule.lean`](AsyncBO/GP/Schedule.lean). It depends on no `sorry` and on no axioms
beyond the three standard ones of Lean's classical logic.

## What is proved

Let `f ~ GP(0, k)` on the unit cube `[0,1]^d` with `k(x,x) ≤ 1`, observed through Gaussian noise
of standard deviation `η`. An asynchronous UCB procedure dispatches `n` evaluations; when step `j`
is chosen, the completed steps form the set `S_j` (the *completion schedule*), there are fewer
than `q` pending ones, and `x_j` maximises the UCB `μ_{S_j} + √β_j σ_{S_j}` over the cube. Under
Assumption 8 (Gaussian tails on the partial derivatives of the sample paths) with constants
`a, b`, the paper's `β_j = 4(d+1) log j + 2d log(dab√π)`, and a completion schedule independent of
`f` and the noise, the Bayes simple regret `BSR(n) = E[f(x*) − max_j f(x_j)]` satisfies

```
BSR(n) ≤ (π²/12 + π²/(6√(2π))) / n + √( 2 ξ_q B Ψ_n / (n log(1 + η⁻²)) )
```

where `Ψ_n` bounds the information gain of `n` evaluations, `ξ_q` is the paper's bound (34) on
the information in fewer than `q` pending evaluations, and `B ≥ β_j` for all `j`.

Note the first constant. The paper, following Kandasamy et al., writes `√(2π)/12` for the
contribution of the confidence-bound violations; the correct value of `Σ_j 1/(j² √(2π))` is
`π²/(6√(2π))`. The Lean statement carries the correct constant.

## How to check it yourself

Nothing in the proof has to be taken on trust. The checker is Lean's kernel, the library is
Mathlib at the pinned version, and the whole argument is elaborated from scratch on your machine.

1. Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The file
   `lean-toolchain` pins the exact Lean version, which elan downloads on first use.
2. Clone this repository, enter the `lean/` directory and fetch the prebuilt Mathlib cache (this
   avoids compiling Mathlib, which takes hours):

   ```bash
   cd lean
   lake exe cache get
   ```

3. Build. This elaborates every file and fails on any error or unfilled goal. It also builds
   `Verify.lean`, whose `#guard_msgs` blocks make the build fail unless each main theorem depends
   on exactly `propext`, `Classical.choice` and `Quot.sound`:

   ```bash
   lake build
   ```

4. Optionally, print the axioms of the final theorem by hand:

   ```bash
   printf 'import AsyncBO\n#print axioms GP.bayesSimpleRegret_le_ucb_cube_random\n' > /tmp/Axioms.lean && lake env lean /tmp/Axioms.lean
   ```

   Expected output:

   ```
   'GP.bayesSimpleRegret_le_ucb_cube_random' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

   A `sorry` anywhere in the dependency cone would appear here as `sorryAx`.

The GitHub Actions workflow in `.github/workflows/lean.yml` (at the repository root) runs steps 3
and 4 and a `grep` for `sorry` on every push and pull request that touches this directory.

## What you have to read

A successful build proves that the *statement* follows from its *hypotheses*. It does not prove
that the statement is the paper's Theorem 2; that is a reading exercise, and it needs only the
theorem statement and the definitions it is built from. The proofs (about 5000 lines) never have
to be read.

### Hypotheses of `bayesSimpleRegret_le_ucb_cube_random`

| Lean hypothesis | Meaning | Paper |
| --- | --- | --- |
| `f : Cube d → Ω → ℝ`, `hf : IsCenteredGP f k P` | `f` is a centred Gaussian process with covariance `k` under `P` | `f ~ GP(0, k)` on `𝒳 = [0,1]^d` |
| `hk : IsPSDKernel k`, `hkm` | every Gram matrix of `k` is positive semidefinite; `k` is jointly measurable | `k` is a kernel |
| `hk1 : ∀ x, k x x ≤ 1` | bounded prior variance | `k(x,x) ≤ 1` (Appendix B) |
| `hr : IsRepr f ξ F` | `f(x, ω) = F(x, ξ(ω))` for a measurable `ξ` and jointly measurable `F` | the objective is a random element; take `ξ` to be the sample path |
| `hε : IsWhiteNoise ε η P`, `hη : 0 < η` | `ε₁, …, εₙ` jointly Gaussian, centred, `Cov(εᵢ, εⱼ) = η² δᵢⱼ` | `y = f(x) + ε`, `ε ~ N(0, η²)` i.i.d. |
| `hind : IndepFun ξ (obsVec ε) P` | the noise vector is independent of the objective | implicit in the model |
| `S : Ω → Schedule n`, `hS : ∀ ω, IsSchedule (S ω)` | the random completion schedule: `S ω j ⊆ {i < j}`, monotone in `j` | which evaluations have completed when `x_j` is dispatched |
| `hSm`, `hSind` | `{S = s}` is measurable, and `P({S = s} ∩ {(ξ, ε) ∈ A}) = P(S = s) P((ξ, ε) ∈ A)` for every `s`, `A` | evaluation times, hence the schedule, are independent of `f` and `ε` (not stated explicitly in the paper) |
| `hq : ∀ ω j, (Iio j \ S ω j).card < q` | fewer than `q` evaluations are pending at every step | `q − 1` pending evaluations |
| `hξ : IsInfoGainBound k η q ξq`, `hξ0 : 0 < ξq` | the conditional information gain of fewer than `q` locations, given any data, is at most `½ log ξ_q` | assumption (34) |
| `ρ`, `hρ` | the acquisition rule: `ρ s j` maps the data of the steps `s j` to a location, measurably | the maximiser of `U_j` |
| `hx_eq`, `hy_eq` | `x_j = ρ (S ω) j (x_{S_j}, y_{S_j})` and `y_j = f(x_j) + ε_j` | the asynchronous loop |
| `hucbρ` | `ρ s j` returns a maximiser of `μ_{S_j} + √β_j σ_{S_j}` over the cube | `x_j = argmax U_j` (32)–(33); any tie-breaking |
| `hβ : ∀ j, betaPaper d a b j ≤ β j`, `hB : ∀ j, β j ≤ B` | `β_j ≥ 4(d+1) log(j+1) + 2d log(dab√π)`, bounded by `B` | (36); the paper's `β` is non-decreasing and the bound uses `β_n` |
| `Λ`, `hΛ`, `hΛ0`, `hLip` | `|f(x) − f(x')| ≤ (Σᵢ Λᵢ(ξ)) ‖x − x'‖` for measurable, nonnegative `Λᵢ` of the objective | `Λᵢ = sup_x |∂f/∂xᵢ|`; see `…_cube_of_fderiv` for the version with derivatives |
| `htail : P(J < Λᵢ(ξ)) ≤ a e^{−(J/b)²}`, `ha : 0 ≤ a`, `hb : 0 < b` | Gaussian tails on the Lipschitz constants | Assumption 8 |
| `hab : 1 ≤ d a b √π` | the discretisation has at least one point per coordinate | implicit in the paper's `τ_j^d` grid points |
| `hΨ : ∀ a : Fin n → Cube d, infoGain k a η ≤ Ψ` | `Ψ` bounds `½ log det(I + η⁻² K_A)` over all sequences of `n` locations | `Ψ_n` (35) |
| `hn : 0 < n` | at least one evaluation | |
| (indexing) | steps are `j : Fin n`, i.e. `0, …, n−1`; the paper's `j` is `j + 1` | |

### Definitions

| Lean | File | Paper |
| --- | --- | --- |
| `kernelMatrix`, `gram`, `postMean`, `postVar` | `Kernel.lean` | `K_A`, `K_A + η² I`, `μ_A`, `σ²_A` |
| `IsPSDKernel` | `Kernel.lean` | kernel |
| `IsCenteredGP`, `IsWhiteNoise` | `Model.lean` | the GP model |
| `IsAdaptiveDesign`, `IsSchedule` | `Adaptive.lean`, `Design.lean` | the asynchronous loop with a fixed schedule |
| `infoGain`, `condInfoGain`, `IsInfoGainBound` | `Posterior.lean` | `I(f; y_A)` (mutual information is *defined* as `½ log det(I + η⁻² K_A)`, which is a theorem for Gaussians), (34) |
| `ucb`, `IsUCBDesign` | `Regret.lean` | (32)–(33) |
| `fmax`, `bayesSimpleRegret`, `bayesCumRegret` | `Regret.lean` | `f(x*)`, `BSR(n)` (38), `BCR(n)` (39) |
| `Cube`, `midGrid`, `gridSize`, `gridPts`, `betaPaper` | `Cube.lean` | `[0,1]^d`, the grids `ν_j`, `τ_j`, (36) |
| `IsRepr` | `ObsLaw.lean` | `f` as a function of a random element |
| `Schedule`, `canonX`, `canonY` | `Schedule.lean` | random completion schedule; the design driven by a fixed schedule |

### Where the formal statement differs from the paper's wording

* **Independence of the schedule.** The paper does not state that the completion schedule is
  independent of `f` and `ε`; the Lean theorem assumes it (`hSind`). Without such an assumption
  the result is false (a schedule that looks at `f` can defeat UCB).
* **Grid rounding.** `hab : 1 ≤ dab√π` makes the paper's `τ_j^d` grid points realisable with
  `⌊τ_j⌋₊^d ≤ τ_j^d` midpoints and keeps the Lemma 12 bound `1/(2j²)`.
* **`β` need not be monotone.** Any `β_j` above the paper's value with a common upper bound `B`
  is allowed; the paper's non-decreasing `β` with `B = β_n` is the special case.
* **`Ψ_n` over sequences.** The paper's `Ψ_n` is a supremum over sets of at most `n` points; the
  Lean hypothesis bounds the information gain of every sequence of `n` points, repeats allowed.
  A repeated point adds information, so the Lean `Ψ` may need to be larger than the paper's.
* **The constant.** `π²/(6√(2π))` instead of `√(2π)/12`, see above.
* **No maximiser is constructed.** The theorem holds for any measurable rule `ρ` that returns a
  UCB maximiser; the existence of such a measurable rule is not proved here.
* **Existence of the GP** is a hypothesis, as in the paper.

Nothing else is changed: the proof follows Appendix B of the paper (the decomposition of the
Bayes cumulative regret into A₁ + A₂ + A₃ and the chain (45)–(52)) with Kandasamy et al.'s
Lemmas 7, 10, 12, 13 proved in `Posterior.lean`, `Tail.lean` and `Cube.lean`.

## Layout

The development was built as a ladder of self-contained rungs, each file reusing the previous.

| File | Contents |
| --- | --- |
| `AsyncBO/GP/Kernel.lean` | Gram matrices, posterior mean and variance, their algebra (monotonicity, completing the square, determinant recursion) |
| `AsyncBO/GP/Gaussian.lean` | One-point Gaussian conditioning: conditional expectation and law of the residual |
| `AsyncBO/GP/Model.lean` | The GP model: `IsCenteredGP`, `IsWhiteNoise`; the fixed-design posterior |
| `AsyncBO/GP/Adaptive.lean` | Adaptive designs on a finite search space, conditioning on the realised design |
| `AsyncBO/GP/Posterior.lean` | Posterior kernel, staged conditioning, information gain; Kandasamy Lemmas 7 and 10 |
| `AsyncBO/GP/Tail.lean` | Gaussian tail integral (Kandasamy Lemma 13) |
| `AsyncBO/GP/Regret.lean` | UCB, regret, Theorem 2 on a finite search space |
| `AsyncBO/GP/Causal.lean` | Causal recursions and their fixed points; Gaussian density shear |
| `AsyncBO/GP/ObsLaw.lean` | `f = F ∘ ξ`; likelihood of a fixed design; conditional law of the residual |
| `AsyncBO/GP/PostMeas.lean` | Measurability of determinant, inverse, posterior mean and variance in the design |
| `AsyncBO/GP/Design.lean` | Adaptive designs on a general measurable domain; the master conditional-law lemma |
| `AsyncBO/GP/RegretGeneral.lean` | The regret chain on a general domain with discretisation grids |
| `AsyncBO/GP/Cube.lean` | The unit cube: midpoint grids, Lemma 12 from Assumption 8, the paper's constants; Theorem 2 with a deterministic schedule |
| `AsyncBO/GP/Schedule.lean` | Random completion schedule: conditioning on `{S = s}`; **Theorem 2** |
| `Verify.lean` | Axiom certificate checked by `lake build` |

Lean `v4.37.0-rc2`, Mathlib `v4.37.0-rc2` (see `lean-toolchain` and `lake-manifest.json`). The
Lean sources are independent of the Python code in the rest of the repository.
