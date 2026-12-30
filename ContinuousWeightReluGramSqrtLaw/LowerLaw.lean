/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Lower

/-!
# Part (a): the law that attains the lower bound

The mixture of the two parts, its bias truncated to `[-n, n]`, and the explicit constant
`3 · 10⁻⁸`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory
open scoped BigOperators Real

variable {n : ℕ}

/-- The bias that replaces `b` when `|b| > n`. -/
noncomputable def cutBias (n : ℕ) (b : ℝ) : ℝ := if |b| ≤ n then b else n

theorem abs_cutBias_le (b : ℝ) : |cutBias n b| ≤ n := by
  unfold cutBias
  split_ifs with h
  · exact h
  · simp

theorem measurable_cutBias : Measurable (cutBias n) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    measurable_const

theorem walsh_cutBias {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) (b : ℝ) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) : walsh (relu (cutBias n b)) w T = walsh (relu b) w T := by
  unfold cutBias
  split_ifs with h
  · rfl
  · rw [walsh_relu_eq_zero hw hT (le_abs_self _), walsh_relu_eq_zero hw hT (not_le.1 h).le]

/-- Degrees `0` and `1`: the unit with bias `-n` and unit weights. -/
theorem one_le_walsh_affine_part (hn : 2 ≤ n) {T : Finset (Fin n)} (hT : T.card < 2) :
    1 ≤ walsh (relu (-n)) (fun _ : Fin n => 1) T ^ 2 := by
  have h0 : walsh (relu (-n)) (fun _ : Fin n => 1) T
      = (2 ^ n : ℝ)⁻¹ * (n * ∑ x : Cube n, chi T x
          + ∑ x : Cube n, dot (fun _ => 1) x * chi T x) := by
    rw [walsh_congr (g' := fun u => n + u) (fun x => ?_)]
    · rw [walsh_eq_chi]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    · have := abs_dot_le (w := fun _ : Fin n => (1 : ℝ)) (fun i => by simp) x
      rw [relu, max_eq_right (by linarith [neg_le_of_abs_le this])]
      ring
  have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
  rcases Finset.eq_empty_or_nonempty T with rfl | hT'
  · have h3 : ∀ i : Fin n, ({i} : Finset (Fin n)) ≠ ∅ := fun i => Finset.singleton_ne_empty i
    rw [h0, sum_dot_mul_chi]
    simp only [chi_empty, h3, ite_false, Finset.sum_const_zero, add_zero]
    have h4 : ∑ _x : Cube n, (1 : ℝ) = 2 ^ n := by simp
    rw [h4, mul_comm (n : ℝ), inv_mul_cancel_left₀ h2]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · have h1 : T.card = 1 := by have := hT'.card_pos; omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    rw [h0, sum_chi (Finset.singleton_ne_empty i), sum_dot_mul_chi]
    simp only [mul_zero, zero_add, Finset.singleton_inj, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [inv_mul_cancel₀ h2, one_pow]

/-- The mixture, for a weight law and parameters that meet the needs of `integral_walsh_sq_ge`. -/
theorem exists_lower_of_law (hn : 2 ≤ n) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ w ∂ρ, |w| ≤ 1) {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (haτ : a ≤ τ / 2)
    (h1 : ∀ v : ℝ, |v| ≤ a → 1 - 1 / (2 * n) ≤ ∫ w, Real.cos (v * w) ∂ρ)
    (h2 : ∀ u : ℝ, 2 * τ ≤ |u| → |∫ w, Real.cos (u * w) ∂ρ| ≤ 1 / (4 * n)) {L : ℝ} (hL1 : L ≤ 1)
    (hL : L ≤ 1 / 2 * ((4 * π ^ 2)⁻¹ * (1 / 4 * (4 / (625 * τ ^ 4)) * (τ * a / 2)))) :
    ∃ lam ∈ smallestEigenvalues (boundedReluUnits n) n, L ≤ lam := by
  have hpa := fejerMeasure_prob ha
  have hpt := fejerMeasure_prob hτ
  have hcoin := coin_prob
  set P0 : Measure ((Fin n → ℝ) × ℝ × ℝ) :=
    (Measure.pi fun _ => ρ).prod ((fejerMeasure a).prod (fejerMeasure τ)) with hP0
  set w : Bool × (Fin n → ℝ) × ℝ × ℝ → Fin n → ℝ :=
    fun p i => if p.1 = true then 1 else clip (p.2.1 i) with hw
  set b : Bool × (Fin n → ℝ) × ℝ × ℝ → ℝ :=
    fun p => if p.1 = true then -(n : ℝ) else cutBias n (p.2.2.1 + p.2.2.2) with hb
  have hset : MeasurableSet {p : Bool × (Fin n → ℝ) × ℝ × ℝ | p.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  have hwm : Measurable w := by
    refine measurable_pi_iff.2 fun i => Measurable.ite hset measurable_const ?_
    exact continuous_clip.measurable.comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hbm : Measurable b := by
    refine Measurable.ite hset measurable_const (measurable_cutBias.comp ?_)
    exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).add
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hw1 : ∀ p i, |w p i| ≤ 1 := fun p i => by
    simp only [hw]; split_ifs
    · simp
    · exact abs_clip_le _
  have hb1 : ∀ p, |b p| ≤ n := fun p => by
    simp only [hb]; split_ifs
    · simp
    · exact abs_cutBias_le _
  refine exists_mem_smallestEigenvalues (coin.prod P0) hwm hw1 hbm hb1 L fun T => ?_
  have hi : Integrable (fun p => walsh (relu (b p)) (w p) T ^ 2) (coin.prod P0) := by
    refine Integrable.of_bound (C := (2 * n) ^ 2)
      ((measurable_walsh_relu hwm hbm T).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_walsh_relu_le (hw1 p) (hb1 p) T) 2
  have h3 : ∫ p, walsh (relu (b p)) (w p) T ^ 2 ∂coin.prod P0
      = (walsh (relu (-n)) (fun _ : Fin n => 1) T ^ 2
        + ∫ q, walsh (relu (cutBias n (q.2.1 + q.2.2))) (fun i => clip (q.1 i)) T ^ 2 ∂P0)
          / 2 := by
    rw [integral_prod _ hi, integral_coin]
    simp [hw, hb]
  have h4 : 0 ≤ ∫ q, walsh (relu (cutBias n (q.2.1 + q.2.2))) (fun i => clip (q.1 i)) T ^ 2 ∂P0 :=
    integral_nonneg fun q => sq_nonneg _
  have h5 : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [h3]
  by_cases hT : 2 ≤ T.card
  · have h6 := integral_walsh_sq_ge hn hρ ha hτ haτ h1 h2 hT
    have h7 : ∫ q, walsh (relu (cutBias n (q.2.1 + q.2.2))) (fun i => clip (q.1 i)) T ^ 2 ∂P0
        = ∫ q, walsh (relu (q.2.1 + q.2.2)) (fun i => clip (q.1 i)) T ^ 2 ∂P0 :=
      integral_congr_ae (ae_of_all _ fun q => by
        simp only [walsh_cutBias (fun i => abs_clip_le (q.1 i)) _ hT])
    rw [h7]
    have h8 : 0 ≤ (2 : ℝ) ^ n * walsh (relu (-n)) (fun _ : Fin n => 1) T ^ 2 := by positivity
    calc L ≤ _ := hL
      _ ≤ 1 / 2 * (2 ^ n * ∫ q, walsh (relu (q.2.1 + q.2.2)) (fun i => clip (q.1 i)) T ^ 2 ∂P0) :=
          mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ ≤ _ := by linarith
  · have h6 := one_le_walsh_affine_part hn (not_le.1 hT)
    calc L ≤ 1 := hL1
      _ ≤ 2 ^ n * (1 / 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Part (a) of the theorem, as the existence of a law. -/
theorem exists_lower (hn : 2 ≤ n) :
    ∃ lam ∈ smallestEigenvalues (boundedReluUnits n) n,
      3 * 10 ^ (-8 : ℤ) / (√n * ((⌈Real.log n⌉₊ : ℝ) + 8) ^ 2) ≤ lam := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set r : ℝ := (⌈Real.log n⌉₊ : ℝ) + 8 with hr
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hr9 : 9 ≤ r := by
    have : (1 : ℝ) ≤ ⌈Real.log n⌉₊ := by exact_mod_cast Nat.ceil_pos.2 hlog
    linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨ρ, hp, hρ, hvar, hcos⟩ := exists_weight_law hr9
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have hs0 : 0 < √(n : ℝ) := by linarith
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hexp : 4 * Real.exp (-r) ≤ 1 / (4 * n) := by
    have h1 : (n : ℝ) * 16 ≤ Real.exp r := by
      rw [hr, Real.exp_add]
      have h2 : (n : ℝ) ≤ Real.exp ⌈Real.log n⌉₊ := by
        calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn0).symm
          _ ≤ _ := Real.exp_le_exp.2 (Nat.le_ceil _)
      have h3 : (16 : ℝ) ≤ Real.exp 8 := by
        have h4 := Real.add_one_le_exp (4 : ℝ)
        rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]
        nlinarith
      exact mul_le_mul h2 h3 (by norm_num) (Real.exp_pos _).le
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have hw2 : Integrable (fun w : ℝ => w ^ 2) ρ := by
    refine Integrable.of_bound (C := 1) (continuous_pow 2).aestronglyMeasurable ?_
    filter_upwards [hρ] with w hw
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hw
  refine exists_lower_of_law (a := r / (4 * √n)) (τ := 4 * r) hn hρ (by positivity)
    (by positivity) ?_ (fun v hv => ?_) (fun u hu => ?_) ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have h1 : v ^ 2 ≤ r ^ 2 / (16 * n) := by
      calc v ^ 2 = |v| ^ 2 := (sq_abs v).symm
        _ ≤ (r / (4 * √n)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
        _ = r ^ 2 / (16 * n) := by rw [div_pow, mul_pow, hsq]; norm_num
    have h2 : ∫ w, (1 - v ^ 2 / 2 * w ^ 2) ∂ρ ≤ ∫ w, Real.cos (v * w) ∂ρ := by
      refine integral_mono ((integrable_const _).sub (hw2.const_mul _))
        (Integrable.of_bound (C := 1) (show Continuous fun w => Real.cos (v * w) by
          fun_prop).aestronglyMeasurable (ae_of_all _ fun w => Real.abs_cos_le_one _)) fun w => ?_
      have := Real.one_sub_sq_div_two_le_cos (x := v * w)
      simp only
      calc 1 - v ^ 2 / 2 * w ^ 2 = 1 - (v * w) ^ 2 / 2 := by ring
        _ ≤ _ := this
    rw [integral_sub (integrable_const _) (hw2.const_mul _), integral_const_mul] at h2
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
    refine le_trans ?_ h2
    have h3 : v ^ 2 / 2 * ∫ w, w ^ 2 ∂ρ ≤ r ^ 2 / (16 * n) / 2 * (16 / r ^ 2) := by
      refine mul_le_mul (by linarith) hvar (integral_nonneg fun w => sq_nonneg w) (by positivity)
    have h4 : r ^ 2 / (16 * n) / 2 * (16 / r ^ 2) = 1 / (2 * n) := by field_simp
    linarith
  · exact (hcos u (by linarith)).trans hexp
  · rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ √n * r ^ 2 := one_le_mul_of_one_le_of_one_le hs1
      (one_le_pow₀ (by linarith))
    norm_num
    linarith
  · have h1 : 1 / 2 * ((4 * π ^ 2)⁻¹ * (1 / 4 * (4 / (625 * (4 * r) ^ 4))
        * (4 * r * (r / (4 * √n)) / 2))) = 1 / (2560000 * π ^ 2) / (√n * r ^ 2) := by
      have := Real.pi_pos
      field_simp
      norm_num
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by have := Real.pi_pos; positivity)]
    have h2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    norm_num
    linarith

end ContinuousWeightReluGramSqrtLaw
