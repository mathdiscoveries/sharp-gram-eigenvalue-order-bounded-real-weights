/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Fourier

/-!
# A random bias turns the squared Walsh coefficient into a quadratic form

Let `a > 0` and `τ > 0`, let `w ∈ [-1, 1]^n` be a fixed weight vector and `T` a set with at least two
elements. Take the bias as a sum of two independent variables with Fejér densities of parameters `a`
and `τ`. The mean square of the Walsh coefficient `H_T` is at least a quadratic form in the
frequencies `t, s ∈ [τ, 3τ]`, whose kernel contains the triangle function `tri a (t - s)`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Complex
open scoped BigOperators Real

/-! ## The probability measure with a Fejér density -/

/-- The probability measure on `ℝ` with density `fejer a`. -/
noncomputable def fejerMeasure (a : ℝ) : Measure ℝ :=
  volume.withDensity fun y => ENNReal.ofReal (fejer a y)

theorem fejerMeasure_prob {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (fejerMeasure a) := by
  refine ⟨?_⟩
  rw [fejerMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_fejer ha)
      (ae_of_all _ (fejer_nonneg ha)), integral_fejer ha, ENNReal.ofReal_one]

theorem integral_fejerMeasure {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) :
    ∫ y, f y ∂fejerMeasure a = ∫ y, (fejer a y : ℂ) * f y := by
  rw [fejerMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_fejer a).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (fejer_nonneg ha y), real_smul]

/-- The Cauchy–Schwarz step (3.1) of the written proof. -/
theorem sq_norm_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℂ} (h2 : MemLp X 2 μ) :
    ‖∫ ω, X ω ∂μ‖ ^ 2 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  have hn := h2.norm
  have h1 : Integrable (fun ω => ‖X ω‖) μ := hn.integrable one_le_two
  have hs : Integrable (fun ω => ‖X ω‖ ^ 2) μ := hn.integrable_sq
  set m := ∫ ω, ‖X ω‖ ∂μ with hm
  have h3 : 0 ≤ ∫ ω, (‖X ω‖ - m) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have h4 : ∫ ω, (‖X ω‖ - m) ^ 2 ∂μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) - m ^ 2 := by
    have h5 : ∀ ω, (‖X ω‖ - m) ^ 2 = ‖X ω‖ ^ 2 - (2 * m * ‖X ω‖ - m ^ 2) := fun ω => by ring
    have h6 : Integrable (fun ω => 2 * m * ‖X ω‖ - m ^ 2) μ :=
      (h1.const_mul _).sub (integrable_const _)
    simp_rw [h5]
    rw [integral_sub hs h6,
      integral_sub (h1.const_mul _) (integrable_const _), integral_const_mul, ← hm]
    simp; ring
  have h6 : ‖∫ ω, X ω ∂μ‖ ≤ m := norm_integral_le_integral_norm _
  have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  linarith

variable {n : ℕ}

/-! ## The filtered coefficient -/

/-- The function under the integral on the right of (3.2) in the written proof, without the
exponential. -/
noncomputable def band (τ : ℝ) (w : Fin n → ℝ) (T : Finset (Fin n)) (t : ℝ) : ℝ :=
  tri τ (t - 2 * τ) * kern w T t

theorem integrable_band {τ : ℝ} (hτ : 0 < τ) {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1)
    {T : Finset (Fin n)} (hT : 2 ≤ T.card) : Integrable (band τ w T) := by
  refine (integrable_kern hw hT).bdd_mul (c := 1) ?_ (ae_of_all _ fun t => ?_)
  · exact ((continuous_tri τ).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (tri_nonneg _ _)]
    exact tri_le_one hτ _

/-- Identity (3.2) of the written proof. -/
theorem integral_filtered {τ : ℝ} (hτ : 0 < τ) {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1)
    {T : Finset (Fin n)} (hT : 2 ≤ T.card) (b : ℝ) :
    ∫ y, (fejer τ y : ℂ) * (expI (2 * τ * y) * walsh (relu (b + y)) w T)
      = -(I ^ T.card / (2 * π)) * ∫ t, (band τ w T t : ℂ) * expI (-(t * b)) := by
  have hce := continuous_expI
  have hcw := continuous_walsh_relu w T
  have hct := continuous_tri τ
  have h1 : ∀ y : ℝ, (fejer τ y : ℂ) * (expI (2 * τ * y) * walsh (relu (b + y)) w T)
      = ∫ v, (1 / (2 * π) : ℝ) * ((tri τ v : ℂ)
          * ((walsh (relu (b + y)) w T : ℂ) * expI (y * (v + 2 * τ)))) := fun y => by
    rw [fejer_mul_expI hτ, integral_const_mul, mul_assoc, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [show y * (v + 2 * τ) = v * y + 2 * τ * y by ring, expI_add]
    ring
  have hWi : Integrable fun y => (walsh (relu (b + y)) w T : ℂ) :=
    ((integrable_walsh_relu hw hT).comp_add_left b).ofReal
  have hint : Integrable (Function.uncurry fun (y v : ℝ) => ((1 / (2 * π) : ℝ) : ℂ)
      * ((tri τ v : ℂ) * ((walsh (relu (b + y)) w T : ℂ) * expI (y * (v + 2 * τ)))))
      (volume.prod volume) := by
    have h3 := (hWi.mul_prod (integrable_tri hτ).ofReal).mul_bdd (c := 1)
      (g := fun p : ℝ × ℝ => expI (p.1 * (p.2 + 2 * τ)))
      (show Continuous fun p : ℝ × ℝ => expI (p.1 * (p.2 + 2 * τ)) by
        fun_prop).aestronglyMeasurable (ae_of_all _ fun p => by rw [norm_expI])
    refine (h3.const_mul ((1 / (2 * π) : ℝ) : ℂ)).congr (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry]
    rw [mul_comm (walsh (relu (b + p.1)) w T : ℂ), mul_assoc]
    rfl
  simp_rw [h1]
  rw [integral_integral_swap hint]
  have h4 : ∀ᵐ v : ℝ ∂volume, ∫ y, ((1 / (2 * π) : ℝ) : ℂ)
      * ((tri τ v : ℂ) * ((walsh (relu (b + y)) w T : ℂ) * expI (y * (v + 2 * τ))))
      = -(I ^ T.card / (2 * π)) * ((band τ w T (v + 2 * τ) : ℂ)
          * expI (-((v + 2 * τ) * b))) := by
    have : ∀ᵐ v : ℝ ∂volume, v ≠ -(2 * τ) := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with v hv
    have ht : v + 2 * τ ≠ 0 := fun h => hv (by linarith)
    rw [integral_const_mul, integral_const_mul]
    have h5 := integral_add_left_eq_self (μ := volume)
      (fun y => (walsh (relu y) w T : ℂ) * expI (y * (v + 2 * τ) - b * (v + 2 * τ))) b
    have h6 : ∀ y : ℝ, (b + y) * (v + 2 * τ) - b * (v + 2 * τ) = y * (v + 2 * τ) :=
      fun y => by ring
    simp_rw [h6] at h5
    rw [h5]
    simp_rw [sub_eq_add_neg, expI_add, ← mul_assoc]
    rw [integral_mul_const, integral_walsh_relu_mul_expI hw hT ht, band, add_sub_cancel_right,
      mul_comm b]
    push_cast
    ring
  rw [integral_congr_ae h4, integral_const_mul,
    integral_add_right_eq_self (fun t => (band τ w T t : ℂ) * expI (-(t * b))) (2 * τ)]

/-! ## The quadratic form -/

/-- The average over the first part of the bias, for an integrable `G`. -/
theorem integral_fejer_sq {a : ℝ} (ha : 0 < a) {G : ℝ → ℝ} (hG : Integrable G) :
    ∫ b, ‖∫ t, (G t : ℂ) * expI (-(t * b))‖ ^ 2 ∂fejerMeasure a
      = ∫ p : ℝ × ℝ, G p.1 * G p.2 * tri a (p.1 - p.2) := by
  have hce := continuous_expI
  have hp := fejerMeasure_prob ha
  have h1 : ∀ b : ℝ, ((‖∫ t, (G t : ℂ) * expI (-(t * b))‖ ^ 2 : ℝ) : ℂ)
      = ∫ p : ℝ × ℝ, ((G p.1 : ℂ) * G p.2) * expI (-((p.1 - p.2) * b)) := fun b => by
    rw [ofReal_pow, ← Complex.mul_conj', ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [map_mul, conj_ofReal, conj_expI]
    rw [show -((p.1 - p.2) * b) = -(p.1 * b) + -(-(p.2 * b)) by ring, expI_add]
    ring
  have hint : Integrable (Function.uncurry fun (b : ℝ) (p : ℝ × ℝ) =>
      ((G p.1 : ℂ) * G p.2) * expI (-((p.1 - p.2) * b)))
      ((fejerMeasure a).prod (volume.prod volume)) := by
    have h3 : Integrable (fun q : ℝ × ℝ × ℝ => (G q.2.1 : ℂ) * G q.2.2)
        ((fejerMeasure a).prod (volume.prod volume)) :=
      Integrable.comp_snd (f := fun p : ℝ × ℝ => (G p.1 : ℂ) * G p.2)
        (hG.ofReal.mul_prod hG.ofReal) (fejerMeasure a)
    exact h3.mul_bdd (c := 1) (g := fun q : ℝ × ℝ × ℝ => expI (-((q.2.1 - q.2.2) * q.1)))
      (show Continuous fun q : ℝ × ℝ × ℝ => expI (-((q.2.1 - q.2.2) * q.1)) by
        fun_prop).aestronglyMeasurable (ae_of_all _ fun p => by rw [norm_expI])
  have h2 : ((∫ b, ‖∫ t, (G t : ℂ) * expI (-(t * b))‖ ^ 2 ∂fejerMeasure a : ℝ) : ℂ)
      = ((∫ p : ℝ × ℝ, G p.1 * G p.2 * tri a (p.1 - p.2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    simp_rw [h1]
    have h4 := integral_integral_swap hint
    rw [← Measure.volume_eq_prod] at h4
    rw [h4]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [integral_const_mul, integral_fejerMeasure ha, integral_fejer_mul_expI ha]
    push_cast
    ring
  exact_mod_cast h2

/-- The mean square of a Walsh coefficient under the random bias, for fixed weights. -/
theorem quadratic_le_integral_walsh_sq {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) {w : Fin n → ℝ}
    (hw : ∀ i, |w i| ≤ 1) {T : Finset (Fin n)} (hT : 2 ≤ T.card) :
    (4 * π ^ 2)⁻¹ * ∫ p : ℝ × ℝ, band τ w T p.1 * band τ w T p.2 * tri a (p.1 - p.2)
      ≤ ∫ q : ℝ × ℝ, walsh (relu (q.1 + q.2)) w T ^ 2
          ∂(fejerMeasure a).prod (fejerMeasure τ) := by
  have hpa := fejerMeasure_prob ha
  have hpt := fejerMeasure_prob hτ
  have hce := continuous_expI
  have hcw := continuous_walsh_relu w T
  have hbd := fun b => abs_walsh_relu_le' hw b hT
  have hi : Integrable (fun q : ℝ × ℝ => walsh (relu (q.1 + q.2)) w T ^ 2)
      ((fejerMeasure a).prod (fejerMeasure τ)) := by
    refine Integrable.of_bound (C := (2 * n) ^ 2) ((hcw.comp
      (continuous_fst.add continuous_snd)).pow 2).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd _) 2
  rw [integral_prod _ hi, ← integral_fejer_sq ha (integrable_band hτ hw hT), ← integral_const_mul]
  have h1 : ∀ b : ℝ, (4 * π ^ 2)⁻¹ * ‖∫ t, (band τ w T t : ℂ) * expI (-(t * b))‖ ^ 2
      ≤ ∫ y, walsh (relu (b + y)) w T ^ 2 ∂fejerMeasure τ := fun b => by
    have h2 : MemLp (fun y : ℝ => expI (2 * τ * y) * walsh (relu (b + y)) w T) 2
        (fejerMeasure τ) := by
      refine MemLp.of_bound ((hce.comp (continuous_const.mul continuous_id)).mul
        (continuous_ofReal.comp (hcw.comp
          (continuous_const.add continuous_id)))).aestronglyMeasurable (2 * n)
        (ae_of_all _ fun y => ?_)
      rw [norm_mul, norm_expI, one_mul, norm_real]
      exact hbd _
    have h3 := sq_norm_integral_le h2
    rw [integral_fejerMeasure hτ, integral_filtered hτ hw hT, norm_mul, mul_pow] at h3
    have h4 : ‖-(I ^ T.card / (2 * π : ℂ))‖ = (2 * π)⁻¹ := by
      rw [norm_neg, norm_div, norm_pow, norm_I, one_pow, one_div, norm_mul, norm_real]
      simp [abs_of_pos Real.pi_pos]
    rw [h4] at h3
    calc _ = (2 * π)⁻¹ ^ 2 * ‖∫ t, (band τ w T t : ℂ) * expI (-(t * b))‖ ^ 2 := by
          congr 1; rw [inv_pow]; ring
      _ ≤ _ := h3
      _ = _ := integral_congr_ae (ae_of_all _ fun y => by
          simp only [norm_mul, norm_expI, one_mul, norm_real, Real.norm_eq_abs, sq_abs])
  refine integral_mono ?_ hi.integral_prod_left h1
  refine Integrable.const_mul ?_ _
  have h5 : Continuous fun b : ℝ => ∫ t, (band τ w T t : ℂ) * expI (-(t * b)) := by
    refine continuous_of_dominated (bound := fun t => ‖band τ w T t‖) (fun b => ?_)
      (fun b => ae_of_all _ fun t => ?_) (integrable_band hτ hw hT).norm
      (ae_of_all _ fun t => by fun_prop)
    · exact (integrable_band hτ hw hT).ofReal.aestronglyMeasurable.mul
        (show Continuous fun t : ℝ => expI (-(t * b)) by fun_prop).aestronglyMeasurable
    · rw [norm_mul, norm_expI, mul_one, norm_real]
  refine Integrable.of_bound (C := (∫ t, ‖band τ w T t‖) ^ 2)
    (h5.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun b => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans
    (le_of_eq ?_)) 2
  exact integral_congr_ae (ae_of_all _ fun t => by
    simp only [norm_mul, norm_expI, mul_one, norm_real])

end ContinuousWeightReluGramSqrtLaw
