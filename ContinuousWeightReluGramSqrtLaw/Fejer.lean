/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The Fejér density

For `a > 0` the function `fejer a y = (a / 2π) sinc(a y / 2)²` is a probability density whose
transform is the triangle function `tri a`. The file also contains Fourier inversion in the normalisation
`∫ f(b) e^{itb} db` and the integral of an affine function against `e^{ivy}`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Complex
open scoped Real FourierTransform

/-- The exponential `e^{iθ}` of a real number. -/
noncomputable def expI (θ : ℝ) : ℂ := Complex.exp (θ * I)

theorem norm_expI (θ : ℝ) : ‖expI θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem expI_add (x y : ℝ) : expI (x + y) = expI x * expI y := by
  rw [expI, expI, expI, ← Complex.exp_add]; push_cast; ring_nf

theorem expI_zero : expI 0 = 1 := by simp [expI]

theorem continuous_expI : Continuous expI := by unfold expI; fun_prop

theorem conj_expI (x : ℝ) : (starRingEnd ℂ) (expI x) = expI (-x) := by
  rw [expI, ← Complex.exp_conj, expI]; simp

theorem expI_eq (x : ℝ) : expI x = Real.cos x + Real.sin x * I := by
  rw [expI, Complex.exp_mul_I]; push_cast; ring

theorem hasDerivAt_expI_mul (t v : ℝ) :
    HasDerivAt (fun v : ℝ => expI (v * t)) (t * I * expI (v * t)) v := by
  have h1 : HasDerivAt (fun v : ℝ => ((v * t : ℝ) : ℂ) * I) (t * I) v := by
    have := (((hasDerivAt_id v).mul_const t).ofReal_comp).mul_const I
    simpa using this
  have := h1.cexp
  unfold expI
  convert this using 1
  ring

/-- Fourier inversion in the normalisation of the written proof. -/
theorem fourier_inversion {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable fun t : ℝ => ∫ b, f b * expI (b * t)) (b : ℝ) :
    f b = (1 / (2 * π) : ℝ) * ∫ t : ℝ, (∫ b, f b * expI (b * t)) * expI (-(b * t)) := by
  set F : ℝ → ℂ := fun t => ∫ b, f b * expI (b * t) with hFdef
  have h1 : 𝓕 f = fun ξ => F (-(2 * π) * ξ) := by
    ext ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [smul_eq_mul, expI]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have hpi : (-(2 * π) : ℝ) ≠ 0 := by have := Real.pi_pos; linarith
  have h2 : Integrable (𝓕 f) := by rw [h1]; exact hF.comp_mul_left' hpi
  have h3 := congrFun (hc.fourierInv_fourier_eq hf h2) b
  rw [← h3, Real.fourierInv_eq', h1]
  have h4 := Measure.integral_comp_mul_left (fun t => F t * expI (-(b * t))) (-(2 * π))
  rw [show (1 / (2 * π) : ℝ) = |(-(2 * π))⁻¹| by
    rw [abs_inv, abs_neg, abs_of_pos (by positivity), one_div], ← Complex.real_smul, ← h4]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [smul_eq_mul, expI]
  rw [mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast; ring

/-- The antiderivative of an affine function times an exponential. -/
theorem integral_affine_mul_expI (α β : ℝ) {t : ℝ} (ht : t ≠ 0) (p q : ℝ) :
    ∫ v in p..q, ((α + β * v : ℝ) : ℂ) * expI (v * t)
      = (((α + β * q : ℝ) : ℂ) / (t * I) + β / t ^ 2) * expI (q * t)
        - (((α + β * p : ℝ) : ℂ) / (t * I) + β / t ^ 2) * expI (p * t) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hd : ∀ v ∈ Set.uIcc p q, HasDerivAt
      (fun v : ℝ => (((α + β * v : ℝ) : ℂ) / (t * I) + β / t ^ 2) * expI (v * t))
      (((α + β * v : ℝ) : ℂ) * expI (v * t)) v := fun v _ => by
    have h1 : HasDerivAt (fun v : ℝ => ((α + β * v : ℝ) : ℂ)) β v := by
      have := (((hasDerivAt_id v).const_mul β).const_add α).ofReal_comp
      simpa using this
    have h2 := ((h1.div_const ((t : ℂ) * I)).add_const ((β : ℂ) / t ^ 2)).mul
      (hasDerivAt_expI_mul t v)
    convert h2 using 1
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  refine Continuous.intervalIntegrable ?_ _ _
  have := continuous_expI
  fun_prop

/-! ## The square of `sinc` -/

theorem sinc_sq_le (x : ℝ) : Real.sinc x ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : Real.sinc x ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one x)
  have h2 : Real.sinc x ^ 2 * x ^ 2 ≤ 1 := by
    rw [← mul_pow]
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]; exact Real.sin_sq_le_one x
  linarith

theorem integrable_inv_one_add_mul_sq {c : ℝ} (hc : c ≠ 0) :
    Integrable fun y : ℝ => (1 + (c * y) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_mul_left' hc

/-! ## The triangle function and the Fejér density -/

/-- The triangle function `(1 - |v| / a)₊`. -/
noncomputable def tri (a v : ℝ) : ℝ := max 0 (1 - |v| / a)

/-- The Fejér density with parameter `a`. -/
noncomputable def fejer (a y : ℝ) : ℝ := a / (2 * π) * Real.sinc (a * y / 2) ^ 2

theorem tri_nonneg (a v : ℝ) : 0 ≤ tri a v := le_max_left _ _

theorem tri_le_one {a : ℝ} (ha : 0 < a) (v : ℝ) : tri a v ≤ 1 :=
  max_le zero_le_one (by have : 0 ≤ |v| / a := by positivity
                         linarith)

theorem tri_eq_zero {a v : ℝ} (ha : 0 < a) (hv : a ≤ |v|) : tri a v = 0 :=
  max_eq_left (by rw [sub_nonpos, one_le_div ha]; exact hv)

theorem continuous_tri (a : ℝ) : Continuous (tri a) := by unfold tri; fun_prop

theorem integrable_tri {a : ℝ} (ha : 0 < a) : Integrable (tri a) := by
  refine (continuous_tri a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a)) ?_)
  intro v hv
  by_contra h
  refine hv (tri_eq_zero ha ?_)
  by_contra h'
  exact h (abs_le.1 (not_le.1 h').le)

theorem fejer_nonneg {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 ≤ fejer a y := by
  unfold fejer; positivity

theorem continuous_fejer (a : ℝ) : Continuous (fejer a) := by
  unfold fejer
  have := Real.continuous_sinc
  fun_prop

theorem integrable_fejer {a : ℝ} (ha : 0 < a) : Integrable (fejer a) := by
  refine Integrable.mono' (((integrable_inv_one_add_mul_sq (c := a / 2)
    (by positivity)).const_mul 2).const_mul (a / (2 * π)))
    (continuous_fejer a).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (fejer_nonneg ha y), fejer]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := sinc_sq_le (a * y / 2)
  rw [show a * y / 2 = a / 2 * y by ring] at this ⊢
  exact this

theorem integral_tri_mul_expI {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ v, (tri a v : ℂ) * expI (v * y) = (2 * π * fejer a y : ℝ) := by
  have hc : Continuous fun v => (tri a v : ℂ) * expI (v * y) := by
    have h1 := continuous_expI
    have h2 := continuous_tri a
    fun_prop
  have h0 : ∫ v, (tri a v : ℂ) * expI (v * y) = ∫ v in (-a)..a, (tri a v : ℂ) * expI (v * y) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [tri_eq_zero ha, ofReal_zero, zero_mul]
    by_contra h
    exact hv ⟨(abs_lt.1 (not_le.1 h)).1, (abs_lt.1 (not_le.1 h)).2.le⟩
  have h1 : ∫ v in (-a)..0, (tri a v : ℂ) * expI (v * y)
      = ∫ v in (-a)..0, ((1 + a⁻¹ * v : ℝ) : ℂ) * expI (v * y) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith)] at hv
    have h2 : -v / a ≤ 1 := by rw [div_le_one ha]; linarith [hv.1]
    simp only [tri, abs_of_nonpos hv.2]
    rw [max_eq_right (by linarith)]
    congr 3; ring
  have h2 : ∫ v in (0 : ℝ)..a, (tri a v : ℂ) * expI (v * y)
      = ∫ v in (0 : ℝ)..a, ((1 + (-a⁻¹) * v : ℝ) : ℂ) * expI (v * y) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le ha.le] at hv
    have h2 : v / a ≤ 1 := by rw [div_le_one ha]; exact hv.2
    simp only [tri, abs_of_nonneg hv.1]
    rw [max_eq_right (by linarith)]
    congr 3; ring
  rw [h0, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h1, h2]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, expI_zero, mul_one, fejer, zero_div, Real.sinc_zero]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, ← ofReal_add]
    congr 1
    have h3 : ∀ c p q : ℝ, ∫ v in p..q, (1 + c * v) = (q - p) + c * ((q ^ 2 - p ^ 2) / 2) := by
      intro c p q
      rw [intervalIntegral.integral_add (by simp) (by
        exact (continuous_const.mul continuous_id).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_id]
      simp
    rw [h3, h3]
    have := Real.pi_pos
    field_simp
    ring
  · have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    rw [integral_affine_mul_expI _ _ hy, integral_affine_mul_expI _ _ hy]
    have h4 : (1 : ℝ) + a⁻¹ * -a = 0 := by field_simp; ring
    have h5 : (1 : ℝ) + -a⁻¹ * a = 0 := by field_simp; ring
    have h6 : 2 * π * fejer a y = 2 * (1 - Real.cos (a * y)) / (a * y ^ 2) := by
      have h7 : a * y / 2 ≠ 0 := by positivity
      rw [fejer, Real.sinc_of_ne_zero h7, div_pow, Real.sin_sq_eq_half_sub,
        show 2 * (a * y / 2) = a * y by ring]
      have := Real.pi_pos
      field_simp
    rw [h4, h5, h6, expI_eq (-a * y), expI_eq (a * y)]
    simp only [zero_mul, expI_zero, mul_zero, add_zero]
    rw [show -a * y = -(a * y) by ring, Real.cos_neg, Real.sin_neg]
    push_cast
    field_simp
    ring

theorem fejer_mul_expI {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (fejer a y : ℂ) = (1 / (2 * π) : ℝ) * ∫ v, (tri a v : ℂ) * expI (v * y) := by
  rw [integral_tri_mul_expI ha, ← ofReal_mul]
  congr 1
  have := Real.pi_pos
  field_simp

/-- The transform of the Fejér density, from Fourier inversion for the triangle function. -/
theorem integral_fejer_mul_expI {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ∫ y, (fejer a y : ℂ) * expI (-(v * y)) = tri a v := by
  have h1 := fourier_inversion (f := fun v => (tri a v : ℂ))
    (continuous_ofReal.comp (continuous_tri a)) (integrable_tri ha).ofReal
    (by
      simp_rw [integral_tri_mul_expI ha]
      exact ((integrable_fejer ha).const_mul (2 * π)).ofReal) v
  simp_rw [integral_tri_mul_expI ha] at h1
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← mul_assoc, ← ofReal_mul]
  congr 2
  have := Real.pi_pos
  field_simp

theorem integral_fejer {a : ℝ} (ha : 0 < a) : ∫ y, fejer a y = 1 := by
  have h1 := integral_fejer_mul_expI ha 0
  simp only [zero_mul, neg_zero, expI_zero, mul_one] at h1
  rw [integral_complex_ofReal] at h1
  have h2 : tri a 0 = 1 := by simp [tri]
  rw [h2] at h1
  exact_mod_cast h1

end ContinuousWeightReluGramSqrtLaw
