/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import ContinuousWeightReluGramSqrtLaw.Kernel

/-!
# The frequencies outside the main set

Section 5.1 of the written proof: the part of the Fourier integral over `t ≤ 1 / 4`, and the part
over the `t > 1 / 4` at which `|ψ(2 t)|` is not small. At such a `t` the squares `P_T(t)²` of the
degrees in the window have a small sum, by a bound for an exponential generating function.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Complex
open scoped BigOperators Real

variable {n : ℕ}

/-- The coordinate subsets `T` whose cardinalities lie within `√n` of `n / 2`. -/
noncomputable def window (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun T => |(T.card : ℝ) - n / 2| ≤ √n

theorem mem_window {T : Finset (Fin n)} : T ∈ window n ↔ |(T.card : ℝ) - n / 2| ≤ √n := by
  simp [window]

/-! ## Integrals of inverse powers -/

theorem lintegral_inv_pow_Ioi {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal ((t ^ (k + 2))⁻¹)
      = ENNReal.ofReal (((k + 1) * a ^ (k + 1))⁻¹) := by
  have h1 : (-((k : ℝ) + 2)) < -1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h2 : ∀ t ∈ Set.Ioi a, (t ^ (k + 2))⁻¹ = t ^ (-((k : ℝ) + 2)) := fun t ht => by
    have ht0 : 0 < t := ha.trans ht
    rw [Real.rpow_neg ht0.le, ← Real.rpow_natCast]
    push_cast; rfl
  have h3 := integral_Ioi_rpow_of_lt h1 ha
  have h4 := integrableOn_Ioi_rpow_of_lt h1 ha
  rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [h2 t ht],
    ← ofReal_integral_eq_lintegral_ofReal h4 ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun t ht => Real.rpow_nonneg (ha.trans ht).le _)), h3]
  congr 1
  have h5 : (-((k : ℝ) + 2) + 1) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h5, Real.rpow_neg ha.le, Real.rpow_natCast, neg_div_neg_eq, mul_inv]
  push_cast
  rw [div_eq_mul_inv, mul_comm]

/-! ## Small frequencies -/

theorem norm_integral_low_le {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) (b : ℝ) :
    ‖∫ t in Set.Ioc (0 : ℝ) (1 / 4), (kern w T t : ℂ) * expI (-(b * t))‖
      ≤ 4 * (1 / 4) ^ T.card := by
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (0 : ℝ) (1 / 4))
    (f := fun t => (kern w T t : ℂ) * expI (-(b * t))) (C := (1 / 4) ^ (T.card - 2))
    (by simp) (fun t ht => by
      have ht0 : 0 < t := ht.1
      rw [norm_mul, norm_expI, mul_one, Complex.norm_real, Real.norm_eq_abs, kern, abs_mul,
        abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
      refine (abs_trigProd_le_pow hw T t).trans ?_
      rw [abs_of_pos ht0]
      calc t ^ T.card = t ^ 2 * t ^ (T.card - 2) := by rw [← pow_add]; congr 1; omega
        _ ≤ t ^ 2 * (1 / 4) ^ (T.card - 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht.2 _) (by positivity))
  refine h1.trans_eq ?_
  have h2 : (1 / 4 : ℝ) ^ T.card = (1 / 4) ^ 2 * (1 / 4) ^ (T.card - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [h2, Real.volume_real_Ioc_of_le (by norm_num)]
  ring

/-- The first range of Section 5.1. -/
theorem sum_low_le {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) (hn : 16 ≤ n)
    (hs : √(n : ℝ) ≤ n / 8) (b : ℝ) :
    ∑ T ∈ window n, ‖∫ t in Set.Ioc (0 : ℝ) (1 / 4), (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2
      ≤ 16 * Real.exp (-(n / 4)) := by
  have hc : ∀ T ∈ window n, 3 * n ≤ 8 * T.card := fun T hT => by
    have h1 := neg_le_of_abs_le (mem_window.1 hT)
    have : (3 : ℝ) * n ≤ 8 * T.card := by linarith
    exact_mod_cast this
  have h1 : ∀ T ∈ window n,
      ‖∫ t in Set.Ioc (0 : ℝ) (1 / 4), (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2
        ≤ 16 * Real.exp (-(3 * n / 2 * Real.log 2)) := fun T hT => by
    have h2 := hc T hT
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_low_le hw (by omega) b) 2).trans ?_
    have h3 : (4 * (1 / 4 : ℝ) ^ T.card) ^ 2 = 16 * Real.exp (-(4 * T.card * Real.log 2)) := by
      have h4 : (1 / 4 : ℝ) = Real.exp (-(2 * Real.log 2)) := by
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
      rw [mul_pow, h4, ← pow_mul, ← Real.exp_nat_mul]
      norm_num
      ring
    rw [h3]
    have h5 : (3 : ℝ) * n ≤ 8 * T.card := by exact_mod_cast h2
    have h6 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    nlinarith
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  have h2 : ((window n).card : ℝ) ≤ Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have := Finset.card_le_univ (window n)
    rw [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  rw [nsmul_eq_mul]
  calc ((window n).card : ℝ) * (16 * Real.exp (-(3 * n / 2 * Real.log 2)))
      ≤ Real.exp (n * Real.log 2) * (16 * Real.exp (-(3 * n / 2 * Real.log 2))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 16 * Real.exp (-(n / 2 * Real.log 2)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ 16 * Real.exp (-(n / 4)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        have := Real.log_two_gt_d9
        have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

/-! ## Frequencies at which the transform is not small -/

theorem cosh_add_mul_sinh_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Real.cosh x + y * Real.sinh x ≤ Real.exp (x * y + 2 * x ^ 2) := by
  have h1 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)
  have h2 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg]))
  rw [neg_sq] at h2
  have h3 : Real.cosh x ≤ 1 + x ^ 2 := by rw [Real.cosh_eq]; linarith
  have h4 : |Real.sinh x - x| ≤ x ^ 2 := by
    rw [Real.sinh_eq, abs_le]; constructor <;> linarith
  have h5 : y * (Real.sinh x - x) ≤ x ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |y| * |Real.sinh x - x| ≤ 1 * x ^ 2 :=
          mul_le_mul hy h4 (abs_nonneg _) (by norm_num)
      _ = x ^ 2 := one_mul _
  linarith [Real.add_one_le_exp (x * y + 2 * x ^ 2)]

/-- The exponential generating function of the squares `P_T(t)²`. -/
theorem sum_exp_mul_trigProd_sq_le (hn : 0 < n) (w : Fin n → ℝ) (t : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    ∑ T : Finset (Fin n), Real.exp (x * (2 * T.card - n)) * trigProd w T t ^ 2
      ≤ Real.exp (-(x * (n * psi w (2 * t))) + 2 * n * x ^ 2) := by
  have h1 : ∀ T : Finset (Fin n), Real.exp (x * (2 * T.card - n)) * trigProd w T t ^ 2
      = ∏ i, (if i ∈ T then Real.exp x * Real.sin (w i * t) ^ 2
          else Real.exp (-x) * Real.cos (w i * t) ^ 2) := fun T => by
    have h2 : Real.exp (x * (2 * T.card - n))
        = ∏ i : Fin n, Real.exp (-x) * if i ∈ T then Real.exp (2 * x) else 1 := by
      rw [Finset.prod_mul_distrib, prod_ite_const, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [h2, trigProd, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [← Real.exp_add]; ring_nf
    · ring
  simp_rw [h1]
  rw [sum_prod_ite]
  have h3 : ∀ i, Real.exp x * Real.sin (w i * t) ^ 2 + Real.exp (-x) * Real.cos (w i * t) ^ 2
      ≤ Real.exp (x * -Real.cos (w i * (2 * t)) + 2 * x ^ 2) := fun i => by
    refine le_trans (le_of_eq ?_) (cosh_add_mul_sinh_le hx (y := -Real.cos (w i * (2 * t)))
      (by rw [abs_neg]; exact Real.abs_cos_le_one _))
    rw [show w i * (2 * t) = 2 * (w i * t) by ring, Real.cos_two_mul, Real.cosh_eq, Real.sinh_eq]
    have := Real.sin_sq_add_cos_sq (w i * t)
    linear_combination Real.exp x * this
  refine (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => h3 i).trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  have h0 : (n : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, psi,
    mul_inv_cancel_left₀ h0]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The bound that replaces Hoeffding's inequality. -/
theorem sum_window_trigProd_sq_le (hn : 0 < n) (w : Fin n → ℝ) {t ℓ : ℝ} (hℓ : 4 ≤ ℓ)
    (hℓn : ℓ ≤ n) (ht : 8 * √(ℓ / n) < |psi w (2 * t)|) :
    ∑ T ∈ window n, trigProd w T t ^ 2 ≤ Real.exp (-(5 * ℓ)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ0 : 0 < ℓ := by linarith
  set y := √(ℓ / n) with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 (by positivity)
  have hy1 : y ≤ 1 := Real.sqrt_le_one.2 ((div_le_one h0).2 hℓn)
  have hy2 : n * y ^ 2 = ℓ := by rw [hy, Real.sq_sqrt (by positivity)]; field_simp
  have hyn : y * √n = √ℓ := by
    rw [hy, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have hsl : 2 * √ℓ ≤ ℓ := by
    have h1 : 2 ≤ √ℓ := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
      exact Real.sqrt_le_sqrt hℓ
    nlinarith [Real.sq_sqrt hℓ0.le]
  obtain ⟨x, hxy, hx⟩ : ∃ x : ℝ, |x| = y ∧ x * psi w (2 * t) = y * |psi w (2 * t)| := by
    rcases le_total 0 (psi w (2 * t)) with h | h
    · exact ⟨y, abs_of_pos hy0, by rw [abs_of_nonneg h]⟩
    · exact ⟨-y, by rw [abs_neg, abs_of_pos hy0], by rw [abs_of_nonpos h]; ring⟩
  have h1 := sum_exp_mul_trigProd_sq_le hn w t (x := x) (hxy.le.trans hy1)
  have h2 : ∀ T ∈ window n, Real.exp (-(2 * √ℓ)) * trigProd w T t ^ 2
      ≤ Real.exp (x * (2 * T.card - n)) * trigProd w T t ^ 2 := fun T hT => by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have h3 : |x * (2 * T.card - n)| ≤ 2 * √ℓ := by
      rw [show x * (2 * T.card - n) = 2 * (x * ((T.card : ℝ) - n / 2)) by ring, abs_mul, abs_mul,
        hxy, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← hyn]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mem_window.1 hT) hy0.le) (by norm_num)
    exact neg_le_of_abs_le h3
  have h4 := (Finset.sum_le_sum h2).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun T _ _ => by positivity).trans h1)
  rw [← Finset.mul_sum] at h4
  have h5 : -(x * (n * psi w (2 * t))) + 2 * n * x ^ 2 ≤ -(6 * ℓ) := by
    have h6 : x ^ 2 = y ^ 2 := by rw [← sq_abs, hxy]
    have h7 : y * (8 * y) ≤ y * |psi w (2 * t)| := mul_le_mul_of_nonneg_left ht.le hy0.le
    have h8 := mul_le_mul_of_nonneg_left h7 h0.le
    calc -(x * (n * psi w (2 * t))) + 2 * n * x ^ 2
        = -(n * (y * |psi w (2 * t)|)) + 2 * (n * y ^ 2) := by rw [h6, ← hx]; ring
      _ ≤ -(6 * ℓ) := by nlinarith
  calc ∑ T ∈ window n, trigProd w T t ^ 2
      = Real.exp (2 * √ℓ) * (Real.exp (-(2 * √ℓ)) * ∑ T ∈ window n, trigProd w T t ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (2 * √ℓ) * Real.exp (-(6 * ℓ)) :=
        mul_le_mul_of_nonneg_left (h4.trans (Real.exp_le_exp.2 h5)) (Real.exp_pos _).le
    _ = Real.exp (2 * √ℓ - 6 * ℓ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The second range of Section 5.1. -/
theorem sum_off_le (hn : 0 < n) (w : Fin n → ℝ) {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hℓn : ℓ ≤ n) (b : ℝ)
    {G : Set ℝ} (hG : MeasurableSet G) (hG1 : G ⊆ Set.Ioi (1 / 4))
    (hG2 : ∀ t ∈ G, 8 * √(ℓ / n) < |psi w (2 * t)|) :
    ∑ T ∈ window n, ‖∫ t in G, (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2
      ≤ 16 * Real.exp (-(5 * ℓ)) := by
  have h1 := sum_sq_norm_integral_le w hG hG1 b (window n) (c := fun _ => 1) fun _ => zero_le_one
  simp only [one_mul] at h1
  have h2 : ∀ t ∈ G, ∀ s ∈ G, |∑ T ∈ window n, trigProd w T t * trigProd w T s|
      ≤ Real.exp (-(5 * ℓ)) := fun t ht s hs => by
    have h3 := sum_window_trigProd_sq_le hn w hℓ hℓn (hG2 t ht)
    have h4 := sum_window_trigProd_sq_le hn w hℓ hℓn (hG2 s hs)
    refine abs_le_of_sq_le_sq ?_ (Real.exp_pos _).le
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [sq (Real.exp _)]
    exact mul_le_mul h3 h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  have h5 : ∫⁻ t in G, ENNReal.ofReal ((t ^ 2)⁻¹) ≤ ENNReal.ofReal 4 := by
    refine (lintegral_mono_set hG1).trans ?_
    have := lintegral_inv_pow_Ioi (a := 1 / 4) (by norm_num) 0
    simp only [zero_add] at this
    rw [this]
    norm_num
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine h1.trans ?_
  calc _ ≤ ∫⁻ t in G, ∫⁻ s in G, ENNReal.ofReal ((t ^ 2)⁻¹) * (ENNReal.ofReal ((s ^ 2)⁻¹)
          * ENNReal.ofReal (Real.exp (-(5 * ℓ)))) :=
        setLIntegral_mono' hG fun t ht => setLIntegral_mono' hG fun s hs => by
          gcongr; exact h2 t ht s hs
    _ = (∫⁻ t in G, ENNReal.ofReal ((t ^ 2)⁻¹)) * ((∫⁻ s in G, ENNReal.ofReal ((s ^ 2)⁻¹))
          * ENNReal.ofReal (Real.exp (-(5 * ℓ)))) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        have hne : ∫⁻ s in G, ENNReal.ofReal ((s ^ 2)⁻¹) * ENNReal.ofReal (Real.exp (-(5 * ℓ)))
            ≠ ⊤ := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_ne_top (h5.trans_lt ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top
        rw [← lintegral_mul_const' _ _ hne]
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal 4 * ENNReal.ofReal (Real.exp (-(5 * ℓ)))) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

end ContinuousWeightReluGramSqrtLaw
