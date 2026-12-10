import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian tail bound

Rung 3b: Lemma 13 of Kandasamy et al. (2018).  For `Z ~ 𝒩(0, σ²)` and `a ≥ 0`,

  `𝔼[(Z − a)₊] ≤ σ exp(−a²/(2σ²)) / √(2π)`,

and in particular `𝔼[(Z − √β σ)₊] ≤ σ e^{−β/2} / √(2π)`.  In the paper this is applied
conditionally on the data `𝒟_j`, with `Z = f(x) − μ_{𝒟_j}(x)`, `σ = σ_{𝒟_j}(x)` and the UCB
threshold `√β_j σ_{𝒟_j}(x)`; the conditional law is `IsAdaptiveDesign.condExp_comp_adaptResid`.

The proof: `(r − a)₊ ≤ r · 1_{r > a}`, and `∫_a^∞ r φ_σ(r) dr = σ² φ_σ(a)` since
`r exp(−r²/(2σ²))` has antiderivative `−σ² exp(−r²/(2σ²))`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal

noncomputable section

namespace GP

/-- `∫_a^∞ r exp(−r²/(2v)) dr = v exp(−a²/(2v))` for `v > 0` and `a ≥ 0`. -/
theorem integral_Ioi_mul_exp_neg_sq_div {v : ℝ} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) :
    ∫ r in Set.Ioi a, r * Real.exp (-r ^ 2 / (2 * v)) = v * Real.exp (-a ^ 2 / (2 * v)) := by
  have hv' : v ≠ 0 := hv.ne'
  have hderiv : ∀ r ∈ Set.Ioi a, HasDerivAt (fun r => -v * Real.exp (-r ^ 2 / (2 * v)))
      (r * Real.exp (-r ^ 2 / (2 * v))) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => -r ^ 2 / (2 * v)) (-(2 * r) / (2 * v)) r :=
      (((hasDerivAt_pow 2 r).neg).div_const (2 * v)).congr_deriv (by simp)
    exact ((h1.exp).const_mul (-v)).congr_deriv (by field_simp)
  have hcont : ContinuousWithinAt (fun r => -v * Real.exp (-r ^ 2 / (2 * v))) (Set.Ici a) a :=
    (by fun_prop : Continuous fun r : ℝ => -v * Real.exp (-r ^ 2 / (2 * v))).continuousWithinAt
  have hnonneg : ∀ r ∈ Set.Ioi a, 0 ≤ r * Real.exp (-r ^ 2 / (2 * v)) := fun r hr =>
    mul_nonneg (ha.trans (Set.mem_Ioi.1 hr).le) (Real.exp_pos _).le
  have hlim : Tendsto (fun r => -v * Real.exp (-r ^ 2 / (2 * v))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ 2 / (2 * v)) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (-v)
    rw [mul_zero] at h2
    refine h2.congr fun r => ?_
    simp [Function.comp, neg_div]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim]
  ring

/-- **Gaussian tail bound** (Lemma 13 of Kandasamy et al. 2018): for `Z ~ 𝒩(0, v)` and `a ≥ 0`,
`𝔼[(Z − a)₊] ≤ √v · exp(−a²/(2v)) / √(2π)`. -/
theorem integral_posPart_sub_gaussianReal_le (v : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    ∫ r, max (r - a) 0 ∂(gaussianReal 0 v) ≤
      √(v : ℝ) / √(2 * π) * Real.exp (-a ^ 2 / (2 * v)) := by
  rcases eq_or_ne v 0 with hv | hv
  · subst hv
    rw [gaussianReal_zero_var, integral_dirac]
    simp [max_eq_right (neg_nonpos.2 ha)]
  · have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    rw [integral_gaussianReal_eq_integral_smul hv]
    have hpdf : ∀ r, gaussianPDFReal 0 v r = (√(2 * π * v))⁻¹ * Real.exp (-r ^ 2 / (2 * v)) := by
      intro r
      unfold gaussianPDFReal
      rw [sub_zero]
    have hbound : ∀ r, gaussianPDFReal 0 v r • max (r - a) 0 ≤
        (Set.Ioi a).indicator (fun r => gaussianPDFReal 0 v r * r) r := by
      intro r
      rw [smul_eq_mul, Set.indicator_apply]
      split_ifs with hr
      · exact mul_le_mul_of_nonneg_left
          (max_le (by linarith) (ha.trans (Set.mem_Ioi.1 hr).le)) (gaussianPDFReal_nonneg _ _ _)
      · have hra : r ≤ a := not_lt.1 fun h => hr h
        rw [max_eq_right (sub_nonpos.2 hra), mul_zero]
    have hint : Integrable fun r => gaussianPDFReal 0 v r * r := by
      have h := integrable_mul_exp_neg_mul_sq (b := (2 * (v : ℝ))⁻¹) (by positivity)
      refine (h.const_mul (√(2 * π * v))⁻¹).congr (Filter.Eventually.of_forall fun r => ?_)
      beta_reduce
      rw [hpdf, show -(2 * (v : ℝ))⁻¹ * r ^ 2 = -r ^ 2 / (2 * v) by ring]
      ring
    calc ∫ r, gaussianPDFReal 0 v r • max (r - a) 0
        ≤ ∫ r, (Set.Ioi a).indicator (fun r => gaussianPDFReal 0 v r * r) r :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun r =>
              smul_nonneg (gaussianPDFReal_nonneg _ _ _) (le_max_right _ _))
            (hint.indicator measurableSet_Ioi) (Filter.Eventually.of_forall hbound)
      _ = ∫ r in Set.Ioi a, gaussianPDFReal 0 v r * r := integral_indicator measurableSet_Ioi
      _ = (√(2 * π * v))⁻¹ * ∫ r in Set.Ioi a, r * Real.exp (-r ^ 2 / (2 * v)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
          rw [hpdf]; ring
      _ = (√(2 * π * v))⁻¹ * (v * Real.exp (-a ^ 2 / (2 * v))) := by
          rw [integral_Ioi_mul_exp_neg_sq_div hv' ha]
      _ = √(v : ℝ) / √(2 * π) * Real.exp (-a ^ 2 / (2 * v)) := by
          rw [Real.sqrt_mul (by positivity) (v : ℝ)]
          have h3 : (√(v : ℝ))⁻¹ * (v : ℝ) = √(v : ℝ) := by rw [inv_mul_eq_div, Real.div_sqrt]
          calc (√(2 * π) * √(v : ℝ))⁻¹ * (v * Real.exp (-a ^ 2 / (2 * v)))
              = (√(2 * π))⁻¹ * ((√(v : ℝ))⁻¹ * v) * Real.exp (-a ^ 2 / (2 * v)) := by
                rw [mul_inv]; ring
            _ = √(v : ℝ) / √(2 * π) * Real.exp (-a ^ 2 / (2 * v)) := by rw [h3]; ring

/-- **Lemma 13** in the form used in the paper: for `Z ~ 𝒩(0, σ²)` and `β ≥ 0`,
`𝔼[(Z − √β σ)₊] ≤ σ e^{−β/2} / √(2π)`. -/
theorem integral_posPart_sub_sqrt_mul_gaussianReal_le (v : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ r, max (r - √β * √(v : ℝ)) 0 ∂(gaussianReal 0 v) ≤
      √(v : ℝ) * Real.exp (-β / 2) / √(2 * π) := by
  have h := integral_posPart_sub_gaussianReal_le v (a := √β * √(v : ℝ)) (by positivity)
  refine h.trans (le_of_eq ?_)
  rcases eq_or_ne v 0 with hv | hv
  · subst hv; simp
  · have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    rw [mul_pow, Real.sq_sqrt hβ, Real.sq_sqrt (NNReal.coe_nonneg v),
      show -(β * (v : ℝ)) / (2 * v) = -β / 2 by field_simp]
    ring

end GP

end
