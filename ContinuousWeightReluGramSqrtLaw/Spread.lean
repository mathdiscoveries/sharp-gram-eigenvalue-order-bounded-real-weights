/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The spread function of a weight vector

For a weight vector `w` the written proof uses the transform `ψ(u) = n⁻¹ ∑ cos (w_i u)` of its
empirical measure, the second moment `σ² = n⁻¹ ∑ w_i²` and `D(v) = 2 n⁻¹ ∑ sin² (w_i v)`, which is
`1 - ψ(2 v)`. This module holds their elementary properties and the bound for the integral of
`exp (-n D / 4)` over an interval of length `1`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory
open scoped BigOperators Real

variable {n : ℕ}

/-- The transform `ψ(u) = n⁻¹ ∑ i, cos (w i * u)` of the empirical measure of the weights. -/
noncomputable def psi (w : Fin n → ℝ) (u : ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i, Real.cos (w i * u)

/-- The spread function `D(v) = 2 n⁻¹ ∑ i, sin² (w i * v)`. -/
noncomputable def dev (w : Fin n → ℝ) (v : ℝ) : ℝ := 2 * ((n : ℝ)⁻¹ * ∑ i, Real.sin (w i * v) ^ 2)

/-- The mean square `σ² = n⁻¹ ∑ i, w i ^ 2` of the weights. -/
noncomputable def meanSq (w : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i, w i ^ 2

theorem continuous_psi (w : Fin n → ℝ) : Continuous (psi w) := by unfold psi; fun_prop

theorem continuous_dev (w : Fin n → ℝ) : Continuous (dev w) := by unfold dev; fun_prop

theorem dev_nonneg (w : Fin n → ℝ) (v : ℝ) : 0 ≤ dev w v := by unfold dev; positivity

theorem dev_zero (w : Fin n → ℝ) : dev w 0 = 0 := by simp [dev]

theorem dev_neg (w : Fin n → ℝ) (v : ℝ) : dev w (-v) = dev w v := by simp [dev]

theorem psi_zero (hn : 0 < n) (w : Fin n → ℝ) : psi w 0 = 1 := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp [psi, this]

theorem abs_psi_le_one (w : Fin n → ℝ) (u : ℝ) : |psi w u| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [psi]
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [psi, abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0, mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |Real.cos (w i * u)| ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Real.abs_cos_le_one _
    _ = n := by simp

theorem dev_eq (hn : 0 < n) (w : Fin n → ℝ) (v : ℝ) : dev w v = 1 - psi w (2 * v) := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : ∀ i, Real.cos (w i * (2 * v)) = 1 - 2 * Real.sin (w i * v) ^ 2 := fun i => by
    rw [show w i * (2 * v) = 2 * (w i * v) by ring, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq
      (w i * v)]
    ring
  simp_rw [psi, dev, h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  generalize ∑ i, Real.sin (w i * v) ^ 2 = X
  field_simp
  ring

/-- Sums in place of single terms: the shape in which Lemma 5 is used. -/
theorem dev_le_of_forall {w : Fin n → ℝ} {v a b x y : ℝ}
    (h : ∀ i, Real.sin (w i * v) ^ 2 ≤ a * Real.sin (w i * x) ^ 2 + b * Real.sin (w i * y) ^ 2) :
    dev w v ≤ a * dev w x + b * dev w y := by
  have h1 : ∑ i, Real.sin (w i * v) ^ 2
      ≤ a * ∑ i, Real.sin (w i * x) ^ 2 + b * ∑ i, Real.sin (w i * y) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h i
  have h2 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  unfold dev
  linarith

/-- Lemma 5 (i), for a difference. -/
theorem dev_sub_le (w : Fin n → ℝ) (x y : ℝ) : dev w (x - y) ≤ 2 * dev w x + 2 * dev w y := by
  refine dev_le_of_forall fun i => ?_
  rw [mul_sub, Real.sin_sub]
  set a := w i * x
  set b := w i * y
  have h1 : (Real.sin a * Real.cos b) ^ 2 ≤ Real.sin a ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
  have h2 : (Real.cos a * Real.sin b) ^ 2 ≤ Real.sin b ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.cos_sq_le_one _)
  nlinarith [sq_nonneg (Real.sin a * Real.cos b + Real.cos a * Real.sin b)]

theorem abs_sin_nat_mul_le (j : ℕ) (x : ℝ) : |Real.sin (j * x)| ≤ j * |Real.sin x| := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg (Real.sin (j * x)))
    have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (j * x)) (abs_nonneg (Real.sin x))
    linarith

/-- Lemma 5 (i), for a multiple. -/
theorem dev_nat_mul_le (w : Fin n → ℝ) (j : ℕ) (v : ℝ) : dev w (j * v) ≤ j ^ 2 * dev w v := by
  have := dev_le_of_forall (w := w) (v := j * v) (a := (j : ℝ) ^ 2) (b := 0) (x := v) (y := 0)
    fun i => by
      rw [zero_mul, add_zero, show w i * (j * v) = j * (w i * v) by ring, ← sq_abs,
        ← sq_abs (Real.sin (w i * v)), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_nat_mul_le j _) 2
  linarith

/-- Lemma 5 (ii). -/
theorem meanSq_mul_sq_le_dev {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {v : ℝ} (hv : |v| ≤ 1) :
    meanSq w * v ^ 2 ≤ dev w v := by
  have h1 : ∀ i, w i ^ 2 * v ^ 2 ≤ 2 * Real.sin (w i * v) ^ 2 := fun i => by
    set y := |w i * v| with hy
    have hy1 : y ≤ 1 := by
      rw [hy, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw i)).trans hv
    have hy0 : 0 ≤ y := abs_nonneg _
    have h2 : 5 / 6 * y ≤ Real.sin y := by
      rcases hy0.eq_or_lt with h | h
      · rw [← h]; simp
      · have h3 := Real.sin_gt_sub_cube h
        nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy1), pow_le_one₀ (n := 2) hy0 hy1,
          mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hy0 hy1) hy0]
    have h4 : Real.sin (w i * v) ^ 2 = Real.sin y ^ 2 := by
      rw [hy]
      rcases abs_cases (w i * v) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      rw [Real.sin_neg, neg_sq]
    have h5 : w i ^ 2 * v ^ 2 = y ^ 2 := by rw [hy, sq_abs, mul_pow]
    rw [h4, h5]
    nlinarith
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [← Finset.sum_mul, ← Finset.mul_sum] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
  unfold dev meanSq
  linarith

/-- The computation before (5.2). -/
theorem dev_le_meanSq (w : Fin n → ℝ) (v : ℝ) : dev w v ≤ 2 * (meanSq w * v ^ 2) := by
  have h1 : ∑ i, Real.sin (w i * v) ^ 2 ≤ (∑ i, w i ^ 2) * v ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow, ← sq_abs, ← sq_abs (w i * v)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
  unfold dev meanSq
  linarith

/-- Lemma 5 (iii), squared. -/
theorem sq_psi_sub_le (w : Fin n → ℝ) (t s : ℝ) :
    (psi w (2 * t) - psi w (2 * s)) ^ 2 ≤ 2 * dev w (t - s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [psi, dev]
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ i, Real.cos (w i * (2 * t)) - Real.cos (w i * (2 * s))
      = -2 * Real.sin (w i * (t + s)) * Real.sin (w i * (t - s)) := fun i => by
    rw [Real.cos_sub_cos]; ring_nf
  have h2 : psi w (2 * t) - psi w (2 * s)
      = (n : ℝ)⁻¹ * ∑ i, -2 * Real.sin (w i * (t + s)) * Real.sin (w i * (t - s)) := by
    simp_rw [← h1, Finset.sum_sub_distrib, psi]; ring
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => -2 * Real.sin (w i * (t + s)) * Real.sin (w i * (t - s)))
  have h4 : ∑ i, (-2 * Real.sin (w i * (t + s)) * Real.sin (w i * (t - s))) ^ 2
      ≤ 4 * ∑ i, Real.sin (w i * (t - s)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (Real.sin_sq_le_one (w i * (t + s)))
      (sq_nonneg (Real.sin (w i * (t - s))))
    nlinarith
  rw [Finset.card_univ, Fintype.card_fin] at h3
  rw [h2, mul_pow, dev]
  calc (n : ℝ)⁻¹ ^ 2 * _ ≤ (n : ℝ)⁻¹ ^ 2 * (n * (4 * ∑ i, Real.sin (w i * (t - s)) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h4 h0.le
    _ = _ := by
      generalize ∑ i, Real.sin (w i * (t - s)) ^ 2 = X
      field_simp
      ring

theorem meanSq_pos (hn : 0 < n) {w : Fin n → ℝ} (hw : w ≠ 0) : 0 < meanSq w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine mul_pos (inv_pos.2 h0) ?_
  refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
  exact sq_pos_of_ne_zero hi

/-- The bound that replaces Lemma 6: on an interval of length `1` the spread function lies above a
parabola whose vertex is its minimiser there. -/
theorem lintegral_exp_dev_le (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) (hσw : σ ^ 2 = meanSq w) (a : ℝ) :
    ∫⁻ v in Set.Icc a (a + 1), ENNReal.ofReal (Real.exp (-(n * dev w v / 4)))
      ≤ ENNReal.ofReal (4 * √π / (σ * √n)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := a) (b := a + 1)).exists_isMinOn
    (Set.nonempty_Icc.2 (by linarith)) (continuous_dev w).continuousOn
  have h1 : ∀ v ∈ Set.Icc a (a + 1), Real.exp (-(n * dev w v / 4))
      ≤ Real.exp (-(n * σ ^ 2 / 16) * (v - m) ^ 2) := fun v hv => by
    refine Real.exp_le_exp.2 ?_
    have h2 := meanSq_mul_sq_le_dev hw (v := v - m)
      (abs_le.2 ⟨by linarith [hv.1, hm.2], by linarith [hv.2, hm.1]⟩)
    have h3 := dev_sub_le w v m
    have h4 : dev w m ≤ dev w v := hmin hv
    rw [← hσw] at h2
    have h5 : n * (σ ^ 2 * (v - m) ^ 2) ≤ n * (4 * dev w v) :=
      mul_le_mul_of_nonneg_left (by linarith) h0.le
    linarith
  have hb : 0 < n * σ ^ 2 / 16 := by positivity
  calc ∫⁻ v in Set.Icc a (a + 1), ENNReal.ofReal (Real.exp (-(n * dev w v / 4)))
      ≤ ∫⁻ v in Set.Icc a (a + 1), ENNReal.ofReal (Real.exp (-(n * σ ^ 2 / 16) * (v - m) ^ 2)) :=
        setLIntegral_mono' measurableSet_Icc fun v hv => ENNReal.ofReal_le_ofReal (h1 v hv)
    _ ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (-(n * σ ^ 2 / 16) * (v - m) ^ 2)) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ v, Real.exp (-(n * σ ^ 2 / 16) * (v - m) ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb).comp_sub_right m)
          (ae_of_all _ fun v => (Real.exp_pos _).le)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [integral_sub_right_eq_self (fun v => Real.exp (-(n * σ ^ 2 / 16) * v ^ 2)) m,
          integral_gaussian]
        rw [show π / (n * σ ^ 2 / 16) = (4 / σ) ^ 2 * (π / n) by field_simp; norm_num,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_div' _ h0.le]
        field_simp

end ContinuousWeightReluGramSqrtLaw
