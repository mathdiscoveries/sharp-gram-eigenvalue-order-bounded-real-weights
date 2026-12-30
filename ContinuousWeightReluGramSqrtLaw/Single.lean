/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.MainSet

/-!
# The bound for one neuron

Inequality (5.1) of the written proof, for one ReLU unit, from the four ranges of the Fourier
integral; then part (c) of the theorem, for every activation of the class **A**.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory
open scoped BigOperators Real

variable {n : ℕ}

theorem two_le_card_of_mem_window (hn : 16 ≤ n) (hs : √(n : ℝ) ≤ n / 8) {T : Finset (Fin n)}
    (hT : T ∈ window n) : 2 ≤ T.card := by
  have h1 := neg_le_of_abs_le (mem_window.1 hT)
  have h2 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (2 : ℝ) ≤ T.card := by linarith
  exact_mod_cast h3

/-- The integral over `(0, ∞)` splits into the four ranges. -/
theorem sq_walsh_relu_le {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) (b M : ℝ) :
    walsh (relu b) w T ^ 2 ≤ (π ^ 2)⁻¹ *
      (2 * ‖∫ t in mainSet w ∩ Set.Iic M, (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2
        + 6 * (‖∫ t in Set.Ioc (0 : ℝ) (1 / 4), (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2
          + ‖∫ t in Set.Ioi (1 / 4) \ mainSet w, (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2
          + ‖∫ t in mainSet w ∩ Set.Ioi M, (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2)) := by
  set f : ℝ → ℂ := fun t => (kern w T t : ℂ) * expI (-(b * t)) with hf
  have hfi : Integrable f := by
    have hce := continuous_expI
    have h1 : Integrable (fun t => (kern w T t : ℂ)) := (integrable_kern hw hT).ofReal
    exact h1.mul_bdd (c := 1)
      (show Continuous fun t => expI (-(b * t)) by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun t => (norm_expI _).le)
  have hm := measurableSet_mainSet w
  have hsub : mainSet w ⊆ Set.Ioi (1 / 4) := fun t ht => ht.1
  have h1 : ∫ t in Set.Ioi (0 : ℝ), f t = (∫ t in Set.Ioc (0 : ℝ) (1 / 4), f t)
      + ((∫ t in mainSet w ∩ Set.Iic M, f t) + (∫ t in mainSet w ∩ Set.Ioi M, f t)
        + ∫ t in Set.Ioi (1 / 4) \ mainSet w, f t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 4),
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hfi.integrableOn
        hfi.integrableOn]
    congr 1
    rw [← setIntegral_union (Set.disjoint_left.2 fun t h h' =>
        absurd (Set.mem_Iic.1 h.2) (not_le.2 h'.2)) (hm.inter measurableSet_Ioi)
        hfi.integrableOn hfi.integrableOn, ← Set.inter_union_distrib_left, Set.Iic_union_Ioi,
      Set.inter_univ, ← setIntegral_union Set.disjoint_sdiff_right
        (measurableSet_Ioi.diff hm) hfi.integrableOn hfi.integrableOn,
      Set.union_sdiff_cancel hsub]
  have h2 := abs_walsh_relu_le_integral hw hT b
  rw [show (∫ t in Set.Ioi (0 : ℝ), (kern w T t : ℂ) * expI (-(b * t)))
    = ∫ t in Set.Ioi (0 : ℝ), f t from rfl, h1] at h2
  generalize (∫ t in Set.Ioc (0 : ℝ) (1 / 4), f t) = A at h2 ⊢
  generalize (∫ t in mainSet w ∩ Set.Iic M, f t) = B at h2 ⊢
  generalize (∫ t in mainSet w ∩ Set.Ioi M, f t) = C at h2 ⊢
  generalize (∫ t in Set.Ioi (1 / 4) \ mainSet w, f t) = D at h2 ⊢
  have h3 : ‖A + (B + C + D)‖ ≤ ‖A‖ + (‖B‖ + ‖C‖ + ‖D‖) := by
    have h4 := norm_add_le A (B + C + D)
    have h5 := norm_add_le (B + C) D
    have h6 := norm_add_le B C
    linarith
  have hπ : 0 ≤ π⁻¹ := inv_nonneg.2 Real.pi_pos.le
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 hπ)
  calc walsh (relu b) w T ^ 2 = |walsh (relu b) w T| ^ 2 := (sq_abs _).symm
    _ ≤ (π⁻¹ * (‖A‖ + (‖B‖ + ‖C‖ + ‖D‖))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
    _ = (π ^ 2)⁻¹ * (‖A‖ + (‖B‖ + ‖C‖ + ‖D‖)) ^ 2 := by rw [mul_pow, inv_pow]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sq_nonneg (‖B‖ - (‖A‖ + ‖C‖ + ‖D‖)), sq_nonneg (‖A‖ - ‖C‖),
          sq_nonneg (‖A‖ - ‖D‖), sq_nonneg (‖C‖ - ‖D‖)]

/-- The constant of the multiplier. -/
theorem mult_const_le : 16 / 15 * Real.exp (1 / 32) ≤ 1.11 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 32) (by norm_num [abs_le])
  have h2 := (abs_le.1 h1).2
  norm_num at h2 ⊢
  linarith

/-- The sum of the squares over one part of the main set, once `energy` is bounded. -/
theorem sum_part_le (hn : 0 < n) (w : Fin n → ℝ) {G : Set ℝ} (hG : MeasurableSet G)
    (hG1 : G ⊆ mainSet w) (b : ℝ) {q : ℝ} (hq : 0 ≤ q) (hE : energy w G ≤ ENNReal.ofReal q) :
    ∑ T ∈ window n, ‖∫ t in G, (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2 ≤ 1.11 * q := by
  have h1 := sum_window_le hn w hG (fun t ht => (hG1 ht).1) b (F := window n)
    fun T hT => mem_window.1 hT
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul (p := 1.11) (by norm_num)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal mult_const_le) hE

/-- Inequality (5.1). -/
theorem sum_window_walsh_relu_le {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {ℓ : ℝ} (hℓ : 100 ≤ ℓ)
    (hnℓ : (n : ℝ) = Real.exp ℓ) (b : ℝ) :
    ∑ T ∈ window n, walsh (relu b) w T ^ 2 ≤ 3 / 4 * 10 ^ 8 / (√n * ℓ ^ 2) := by
  have hℓ0 : 0 < ℓ := by linarith
  have h0 : (0 : ℝ) < n := by rw [hnℓ]; exact Real.exp_pos _
  have hn : 0 < n := by exact_mod_cast h0
  have hlog : Real.log n = ℓ := by rw [hnℓ, Real.log_exp]
  have hsq : √(n : ℝ) = Real.exp (ℓ / 2) := by rw [hnℓ, Real.exp_half]
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 h0
  have hsn : √(n : ℝ) * √n = n := Real.mul_self_sqrt h0.le
  have hs8 : 8 ≤ √(n : ℝ) := by rw [hsq]; linarith [Real.add_one_le_exp (ℓ / 2)]
  have hs : √(n : ℝ) ≤ n / 8 := by nlinarith
  have hn16 : 16 ≤ n := by
    have : (16 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  set X := (√n * ℓ ^ 2)⁻¹ with hX
  have hX0 : 0 < X := by positivity
  -- small terms
  have hp := pow_five_le_exp hℓ
  have hℓ5 : 512 * ℓ ≤ 512 * ℓ ^ 5 := by
    have : ℓ ^ 1 ≤ ℓ ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hℓ52 : 512 * ℓ ^ 2 ≤ 512 * ℓ ^ 5 := by
    have : ℓ ^ 2 ≤ ℓ ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hexp3 : Real.exp (ℓ / 3) ≤ n := by rw [hnℓ]; exact Real.exp_le_exp.2 (by linarith)
  have hℓn : ℓ ≤ n := by linarith
  have hsm : ∀ y, y ≤ -(4 * ℓ) → Real.exp y ≤ X / 512 := fun y hy => by
    calc Real.exp y ≤ Real.exp (-(ℓ / 2) + -(ℓ / 3)) := Real.exp_le_exp.2 (by linarith)
      _ = (√n)⁻¹ * (Real.exp (ℓ / 3))⁻¹ := by rw [Real.exp_add, Real.exp_neg, Real.exp_neg, hsq]
      _ ≤ (√n)⁻¹ * (512 * ℓ ^ 2)⁻¹ := by
          gcongr
          linarith
      _ = X / 512 := by rw [hX]; field_simp
  have hgoal : 3 / 4 * 10 ^ 8 / (√n * ℓ ^ 2) = 75000000 * X := by
    rw [hX, div_eq_mul_inv]; norm_num
  rw [hgoal]
  by_cases hw0 : w = 0
  · refine (Finset.sum_eq_zero fun T hT => ?_).trans_le (by positivity)
    have h2 := two_le_card_of_mem_window hn16 hs hT
    rw [walsh_congr (g' := fun u => relu b 0 + 0 * u) (fun x => ?_), walsh_affine _ _ _ h2]
    · ring
    · simp [hw0, dot]
  · have hms := meanSq_pos hn hw0
    set σ := √(meanSq w) with hσdef
    have hσ : 0 < σ := Real.sqrt_pos.2 hms
    have hσw : σ ^ 2 = meanSq w := Real.sq_sqrt hms.le
    have hσ1 : σ ≤ 1 := by
      refine Real.sqrt_le_one.2 ?_
      rw [meanSq, inv_mul_le_iff₀ h0, mul_one]
      calc ∑ i, w i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hw i)
        _ = n := by simp
    have hm := measurableSet_mainSet w
    have h1 := sum_low_le hw hn16 hs b
    have h2 := sum_off_le hn w (by linarith) hℓn b
      (G := Set.Ioi (1 / 4) \ mainSet w) (measurableSet_Ioi.diff hm) Set.sdiff_subset
      fun t ht => by
        by_contra h
        exact ht.2 ⟨ht.1, by rw [hlog]; exact not_lt.1 h⟩
    have h3 := sum_part_le hn w (hm.inter measurableSet_Iic) Set.inter_subset_left b
      (by positivity) (energy_main_near_le hn hw hσ hσ1 hσw hℓ hnℓ)
    have h4 := sum_part_le hn w (hm.inter measurableSet_Ioi) Set.inter_subset_left b
      (by positivity) (energy_main_far_le hn hw hσ hσw hℓ hnℓ)
    have h5 := Finset.sum_le_sum fun T (hT : T ∈ window n) =>
      sq_walsh_relu_le hw (two_le_card_of_mem_window hn16 hs hT) b (ℓ ^ 2)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib] at h5
    have h6 := hsm (-(n / 4)) (by linarith)
    have h7 := hsm (-(5 * ℓ)) (by linarith)
    have h8 := hsm (-(4 * ℓ)) le_rfl
    rw [div_eq_mul_inv, ← hX] at h3 h4
    refine h5.trans ?_
    have hπ : 9.8 ≤ π ^ 2 := by nlinarith [Real.pi_gt_d2]
    rw [inv_mul_le_iff₀ (by positivity)]
    have h9 : 9.8 * (75000000 * X) ≤ π ^ 2 * (75000000 * X) :=
      mul_le_mul_of_nonneg_right hπ (by positivity)
    refine le_trans ?_ h9
    linarith

/-- Part (c) of the theorem. -/
theorem sum_window_walsh_le {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) (hn : Real.exp 100 ≤ n)
    {g : ℝ → ℝ} (hg : g ∈ unitClass) :
    ∑ T ∈ window n, walsh g w T ^ 2 ≤ 3 / 4 * 10 ^ 8 / (√n * Real.log n ^ 2) := by
  have h0 : (0 : ℝ) < n := (Real.exp_pos _).trans_le hn
  have hℓ : 100 ≤ Real.log n := (Real.le_log_iff_exp_le h0).2 hn
  have h1 : (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log h0).symm
  have h65 : (101 : ℝ) ≤ n := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hsn : √(n : ℝ) * √n = n := Real.mul_self_sqrt h0.le
  have hs8 : 8 ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hs : √(n : ℝ) ≤ n / 8 := by
    have : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hn16 : 16 ≤ n := by
    have : (16 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  exact sum_walsh_sq_le hg w (fun T hT => two_le_card_of_mem_window hn16 hs hT)
    fun b => sum_window_walsh_relu_le hw hℓ h1 b

end ContinuousWeightReluGramSqrtLaw
