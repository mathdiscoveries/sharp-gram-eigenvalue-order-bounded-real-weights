/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Reduction
public import ContinuousWeightReluGramSqrtLaw.Fejer
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Fourier formula for the Walsh coefficients of a ReLU unit

Let `w ∈ [-1, 1]^n` be a weight vector and `T` a set with at least two elements. The Walsh
coefficient `H_T(b)` of the unit with bias `b` is a continuous function of `b` that vanishes for
`|b| ≥ n`. For every real `t ≠ 0` its transform at `t` is `-i^|T| t⁻² P_T(t)`, where `P_T(t)` is a
product of sines and cosines.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Complex
open scoped BigOperators Real

variable {n : ℕ}

/-- The product `P_T(t) = ∏_{i ∈ T} sin(w_i t) ∏_{i ∉ T} cos(w_i t)`. -/
noncomputable def trigProd (w : Fin n → ℝ) (T : Finset (Fin n)) (t : ℝ) : ℝ :=
  ∏ i, if i ∈ T then Real.sin (w i * t) else Real.cos (w i * t)

theorem continuous_trigProd (w : Fin n → ℝ) (T : Finset (Fin n)) :
    Continuous (trigProd w T) := by
  unfold trigProd
  refine continuous_finsetProd _ fun i _ => ?_
  split_ifs <;> fun_prop

theorem abs_trigProd_le_one (w : Fin n → ℝ) (T : Finset (Fin n)) (t : ℝ) :
    |trigProd w T t| ≤ 1 := by
  rw [trigProd, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  split_ifs
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

theorem abs_trigProd_le_pow {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) (T : Finset (Fin n)) (t : ℝ) :
    |trigProd w T t| ≤ |t| ^ T.card := by
  rw [trigProd, Finset.abs_prod]
  calc ∏ i, |if i ∈ T then Real.sin (w i * t) else Real.cos (w i * t)|
      ≤ ∏ i, if i ∈ T then |t| else 1 := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        split_ifs
        · refine Real.abs_sin_le_abs.trans ?_
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hw i)
        · exact Real.abs_cos_le_one _
    _ = |t| ^ T.card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem trigProd_neg (w : Fin n → ℝ) (T : Finset (Fin n)) (t : ℝ) :
    trigProd w T (-t) = (-1) ^ T.card * trigProd w T t := by
  have h1 : ∀ i, (if i ∈ T then Real.sin (w i * -t) else Real.cos (w i * -t))
      = (if i ∈ T then (-1 : ℝ) else 1)
        * if i ∈ T then Real.sin (w i * t) else Real.cos (w i * t) := fun i => by
    split_ifs
    · rw [mul_neg, Real.sin_neg]; ring
    · rw [mul_neg, Real.cos_neg]; ring
  rw [trigProd, Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, trigProd]

/-- The kernel `t⁻² P_T(t)`; its value at `t = 0` is `0`. -/
noncomputable def kern (w : Fin n → ℝ) (T : Finset (Fin n)) (t : ℝ) : ℝ :=
  (t ^ 2)⁻¹ * trigProd w T t

theorem measurable_kern (w : Fin n → ℝ) (T : Finset (Fin n)) : Measurable (kern w T) :=
  (measurable_id.pow_const 2).inv.mul (continuous_trigProd w T).measurable

theorem abs_kern_le {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) (t : ℝ) : |kern w T t| ≤ 2 * (1 + t ^ 2)⁻¹ := by
  by_cases ht : t = 0
  · subst ht; simp [kern]
  have h0 : 0 < t ^ 2 := by positivity
  rw [kern, abs_mul, abs_of_pos (inv_pos.2 h0), ← div_eq_mul_inv, inv_mul_eq_div,
    div_le_div_iff₀ h0 (by positivity)]
  have h1 := abs_trigProd_le_one w T t
  have h2 : |trigProd w T t| ≤ t ^ 2 := by
    rcases le_total |t| 1 with h | h
    · rw [← sq_abs]
      exact (abs_trigProd_le_pow hw T t).trans (pow_le_pow_of_le_one (abs_nonneg _) h hT)
    · refine h1.trans ?_
      rw [← sq_abs]; exact one_le_pow₀ h
  nlinarith [abs_nonneg (trigProd w T t)]

theorem integrable_kern {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) : Integrable (kern w T) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul 2)
    (measurable_kern w T).aestronglyMeasurable (ae_of_all _ (abs_kern_le hw hT))

/-! ## The transform -/

/-- The transform of the signed measure that puts mass `χ_T(x) / 2^n` at `⟨w, x⟩`. -/
theorem sum_chi_mul_expI (w : Fin n → ℝ) (T : Finset (Fin n)) (t : ℝ) :
    (2 ^ n : ℂ)⁻¹ * ∑ x : Cube n, (chi T x : ℂ) * expI (dot w x * t)
      = I ^ T.card * trigProd w T t := by
  have h1 : ∀ x : Cube n, (chi T x : ℂ) * expI (dot w x * t)
      = ∏ i, (if i ∈ T then (sgn (x i) : ℂ) else 1) * expI (w i * sgn (x i) * t) := fun x => by
    rw [Finset.prod_mul_distrib, chi_eq_prod_ite, ofReal_prod]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · simp only [expI, ← Complex.exp_sum, dot]
      congr 1
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [h1]
  rw [sum_cube_prod fun i b => (if i ∈ T then (sgn b : ℂ) else 1) * expI (w i * sgn b * t)]
  have h2 : ∀ i, (if i ∈ T then (sgn true : ℂ) else 1) * expI (w i * sgn true * t)
      + (if i ∈ T then (sgn false : ℂ) else 1) * expI (w i * sgn false * t)
      = 2 * ((if i ∈ T then I else 1)
        * ((if i ∈ T then Real.sin (w i * t) else Real.cos (w i * t) : ℝ) : ℂ)) := fun i => by
    have h3 : w i * sgn true * t = w i * t := by simp [sgn]
    have h4 : w i * sgn false * t = -(w i * t) := by simp [sgn]
    rw [h3, h4, expI_eq, expI_eq, Real.cos_neg, Real.sin_neg]
    split_ifs
    · simp only [sgn]; push_cast; ring_nf
    · push_cast; ring
  simp_rw [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const, trigProd, ofReal_prod]
  simp

theorem continuous_walsh_relu (w : Fin n → ℝ) (T : Finset (Fin n)) :
    Continuous fun b => walsh (relu b) w T := by
  unfold walsh relu
  fun_prop

theorem walsh_relu_eq_zero {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) {b : ℝ} (hb : (n : ℝ) ≤ |b|) : walsh (relu b) w T = 0 := by
  rcases le_abs.1 hb with h | h
  · exact walsh_relu_of_ge hw h T
  · exact walsh_relu_of_le hw (by linarith) hT

theorem integrable_walsh_relu {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) : Integrable fun b => walsh (relu b) w T := by
  refine (continuous_walsh_relu w T).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(n : ℝ)) (b := n)) ?_)
  intro b hb
  by_contra h
  refine hb (walsh_relu_eq_zero hw hT ?_)
  by_contra h'
  exact h (abs_le.1 (not_le.1 h').le)

/-- The computation of the transform in Lemma 1 of the written proof. -/
theorem integral_walsh_relu_mul_expI {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) {t : ℝ} (ht : t ≠ 0) :
    ∫ b, (walsh (relu b) w T : ℂ) * expI (b * t) = -(I ^ T.card * kern w T t) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0 : ∫ b, (walsh (relu b) w T : ℂ) * expI (b * t)
      = ∫ b in (-(n : ℝ))..n, (walsh (relu b) w T : ℂ) * expI (b * t) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb => ?_).symm
    rw [walsh_relu_eq_zero hw hT, ofReal_zero, zero_mul]
    by_contra h
    exact hb ⟨(abs_lt.1 (not_le.1 h)).1, (abs_lt.1 (not_le.1 h)).2.le⟩
  have hc : ∀ u : ℝ, Continuous fun b : ℝ => (relu b u : ℂ) * expI (b * t) := fun u => by
    have := continuous_expI
    unfold relu
    fun_prop
  have h1 : ∀ x : Cube n, ∫ b in (-(n : ℝ))..n, (relu b (dot w x) : ℂ) * expI (b * t)
      = -(expI (dot w x * t) / t ^ 2) + (expI (-n * t) * (1 / t ^ 2 - n / (t * I)))
        + dot w x * (-(expI (-n * t) / (t * I))) := fun x => by
    have hx := abs_le.1 (abs_dot_le hw x)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := dot w x)
      ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
    have h2 : ∫ b in (-(n : ℝ))..dot w x, (relu b (dot w x) : ℂ) * expI (b * t)
        = ∫ b in (-(n : ℝ))..dot w x, ((dot w x + (-1) * b : ℝ) : ℂ) * expI (b * t) := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [Set.uIcc_of_le hx.1] at hb
      simp only [relu]
      rw [max_eq_right (sub_nonneg.2 hb.2)]
      congr 2; ring
    have h3 : ∫ b in dot w x..n, (relu b (dot w x) : ℂ) * expI (b * t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun b hb => ?_]
      · simp
      · rw [Set.uIcc_of_le hx.2] at hb
        simp only [relu]
        rw [max_eq_left (sub_nonpos.2 hb.1)]; simp
    rw [h2, h3, add_zero, integral_affine_mul_expI _ _ ht]
    push_cast
    field_simp
    ring
  have h4 : ∫ b in (-(n : ℝ))..n, (walsh (relu b) w T : ℂ) * expI (b * t)
      = (2 ^ n : ℂ)⁻¹ * ∑ x : Cube n, (chi T x : ℂ)
          * ∫ b in (-(n : ℝ))..n, (relu b (dot w x) : ℂ) * expI (b * t) := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (f := fun (x : Cube n) (b : ℝ) =>
        (chi T x : ℂ) * ((relu b (dot w x) : ℂ) * expI (b * t))) fun x _ =>
      ((continuous_const.mul (hc _)).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun b _ => ?_
    simp only [walsh_eq_chi]
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  have hT0 : T ≠ ∅ := by rintro rfl; simp at hT
  have hT1 : ∀ i, {i} ≠ T := by rintro i rfl; simp at hT
  have h5 : ∑ x : Cube n, (chi T x : ℂ) = 0 := by exact_mod_cast sum_chi hT0
  have h6 : ∑ x : Cube n, (chi T x : ℂ) * dot w x = 0 := by
    have := sum_dot_mul_chi w T
    simp only [hT1, ite_false, Finset.sum_const_zero] at this
    rw [Finset.sum_congr rfl fun x _ => mul_comm _ _]
    exact_mod_cast this
  rw [h0, h4]
  simp_rw [h1, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [h5, h6]
  simp only [zero_mul, add_zero]
  have h7 := sum_chi_mul_expI w T t
  have h8 : ∑ x : Cube n, (chi T x : ℂ) * -(expI (dot w x * t) / t ^ 2)
      = -(((t : ℂ) ^ 2)⁻¹ * ∑ x : Cube n, (chi T x : ℂ) * expI (dot w x * t)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h8, kern]
  push_cast
  linear_combination (-((t : ℂ) ^ 2)⁻¹) * h7

/-- Lemma 1 of the written proof. -/
theorem walsh_relu_fourier {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) (b : ℝ) :
    (walsh (relu b) w T : ℂ)
      = -(I ^ T.card / (2 * π)) * ∫ t, (kern w T t : ℂ) * expI (-(b * t)) := by
  have hae : (fun t : ℝ => ∫ b, (walsh (relu b) w T : ℂ) * expI (b * t))
      =ᵐ[volume] fun t => -(I ^ T.card * kern w T t) := by
    have : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with t ht using integral_walsh_relu_mul_expI hw hT ht
  have h1 := fourier_inversion (f := fun b => (walsh (relu b) w T : ℂ))
    (continuous_ofReal.comp (continuous_walsh_relu w T)) (integrable_walsh_relu hw hT).ofReal
    (((integrable_kern hw hT).ofReal.const_mul _).neg.congr hae.symm) b
  rw [h1, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae] with t ht
  rw [ht]
  push_cast
  ring

/-- The triangle inequality turns the whole-line formula into an upper bound using only
positive frequencies for the split in Section 5. -/
theorem abs_walsh_relu_le_integral {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) (b : ℝ) :
    |walsh (relu b) w T| ≤ π⁻¹ * ‖∫ t in Set.Ioi 0, (kern w T t : ℂ) * expI (-(b * t))‖ := by
  have hi : ∀ c : ℝ, Integrable fun t => (kern w T t : ℂ) * expI (c * t) := fun c => by
    refine (integrable_kern hw hT).ofReal.mul_bdd (c := 1) ?_ (ae_of_all _ fun t => ?_)
    · have := continuous_expI
      exact (show Continuous fun t => expI (c * t) by fun_prop).aestronglyMeasurable
    · rw [norm_expI]
  have hi' : Integrable fun t => (kern w T t : ℂ) * expI (-(b * t)) := by
    simpa only [neg_mul] using hi (-b)
  have h1 : ‖∫ t in Set.Iic 0, (kern w T t : ℂ) * expI (-(b * t))‖
      = ‖∫ t in Set.Ioi 0, (kern w T t : ℂ) * expI (-(b * t))‖ := by
    have h2 := integral_comp_neg_Ioi 0 fun t => (kern w T t : ℂ) * expI (-(b * t))
    rw [neg_zero] at h2
    rw [← h2]
    have h3 : ∀ t : ℝ, (kern w T (-t) : ℂ) * expI (-(b * -t))
        = (-1) ^ T.card * (starRingEnd ℂ) ((kern w T t : ℂ) * expI (-(b * t))) := fun t => by
      rw [map_mul, conj_expI, conj_ofReal, kern, trigProd_neg, kern, neg_sq]
      push_cast
      ring_nf
    simp_rw [h3]
    rw [integral_const_mul, integral_conj, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, RCLike.norm_conj]
  have h4 : |walsh (relu b) w T| = ‖(walsh (relu b) w T : ℂ)‖ := by
    rw [norm_real, Real.norm_eq_abs]
  rw [h4, walsh_relu_fourier hw hT, norm_mul, ← intervalIntegral.integral_Iic_add_Ioi
    hi'.integrableOn hi'.integrableOn (b := 0)]
  have h5 : ‖-(I ^ T.card / (2 * π : ℂ))‖ = (2 * π)⁻¹ := by
    rw [norm_neg, norm_div, norm_pow, norm_I, one_pow, one_div, norm_mul, norm_real]
    simp [abs_of_pos Real.pi_pos]
  rw [h5]
  have h6 := norm_add_le (∫ t in Set.Iic 0, (kern w T t : ℂ) * expI (-(b * t)))
    (∫ t in Set.Ioi 0, (kern w T t : ℂ) * expI (-(b * t)))
  rw [h1] at h6
  refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
  have := Real.pi_pos
  field_simp
  ring

end ContinuousWeightReluGramSqrtLaw
