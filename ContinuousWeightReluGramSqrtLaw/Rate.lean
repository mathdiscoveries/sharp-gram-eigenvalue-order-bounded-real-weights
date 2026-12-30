/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The rate of a sequence of order `n^(-1/2) (log n)^(-2)`

Section 6 of the written proof: a sequence that lies between `c / (√n (log n)²)` and
`C / (√n (log n)²)` for every `n ≥ 2`, with `c > 0`, has the form `n^(-1/2) (log n)^(-2 + o(1))` and the form `n^(-1/2 + o(1))`, and it is `o(n^(-1/2))`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open Filter
open scoped Topology

/-- No logarithm of a natural number is `1`. -/
theorem log_natCast_ne_one {n : ℕ} (hn : 2 ≤ n) : Real.log n ≠ 1 := fun h => by
  have h0 : (0 : ℝ) < n := by positivity
  have h1 : (n : ℝ) = Real.exp 1 := by rw [← h, Real.exp_log h0]
  have h2 := Real.exp_one_gt_two
  have h3 := Real.exp_one_lt_three
  rw [← h1] at h2 h3
  have h4 : 2 < n := by exact_mod_cast h2
  have h5 : n < 3 := by exact_mod_cast h3
  omega

theorem rate_of_order {B : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hB : ∀ n : ℕ, 2 ≤ n → c / (√n * Real.log n ^ 2) ≤ B n ∧ B n ≤ C / (√n * Real.log n ^ 2)) :
    (∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n : ℕ, 2 ≤ n →
      B n = (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.log n ^ (-2 + e n)) ∧
    (∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n : ℕ, 2 ≤ n →
      B n = (n : ℝ) ^ (-(1 / 2) + d n)) ∧
    Tendsto (fun n : ℕ => √n * B n) atTop (𝓝 0) := by
  set y : ℕ → ℝ := fun n => √n * Real.log n ^ 2 * B n with hy
  have hlogpos : ∀ n : ℕ, 2 ≤ n → 0 < Real.log n := fun n hn =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqpos : ∀ n : ℕ, 2 ≤ n → 0 < √(n : ℝ) := fun n hn =>
    Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have hy1 : ∀ n : ℕ, 2 ≤ n → c ≤ y n ∧ y n ≤ C := fun n hn => by
    have h1 := hlogpos n hn
    have h2 := hsqpos n hn
    have h3 : 0 < √(n : ℝ) * Real.log n ^ 2 := by positivity
    obtain ⟨h4, h5⟩ := hB n hn
    rw [div_le_iff₀ h3] at h4
    rw [le_div_iff₀ h3] at h5
    constructor <;> simp only [hy] <;> linarith
  have hy0 : ∀ n : ℕ, 2 ≤ n → 0 < y n := fun n hn => hc.trans_le (hy1 n hn).1
  have hBy : ∀ n : ℕ, 2 ≤ n → B n = (n : ℝ) ^ (-(1 / 2) : ℝ) * (y n * (Real.log n ^ 2)⁻¹) :=
    fun n hn => by
      have h1 := hlogpos n hn
      have h2 := hsqpos n hn
      rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
      simp only [hy]
      field_simp
  set A := max |Real.log c| |Real.log C| with hA
  have hly : ∀ n : ℕ, 2 ≤ n → |Real.log (y n)| ≤ A := fun n hn => by
    have h1 := Real.log_le_log hc (hy1 n hn).1
    have h2 := Real.log_le_log (hy0 n hn) (hy1 n hn).2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|]
    · linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hsmall : ∀ {f : ℕ → ℝ}, Tendsto f atTop atTop →
      Tendsto (fun n => Real.log (y n) / f n) atTop (𝓝 0) := fun {f} hf => by
    have h1 : Tendsto (fun n => A / f n) atTop (𝓝 0) := hf.const_div_atTop A
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 2, hf.eventually_gt_atTop 0] with n hn hfn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hfn]
    exact div_le_div_of_nonneg_right (hly n hn) hfn.le
  refine ⟨⟨fun n => Real.log (y n) / Real.log (Real.log n), hsmall hloglog, fun n hn => ?_⟩,
    ⟨fun n => Real.log (y n) / Real.log n - 2 * (Real.log (Real.log n) / Real.log n), ?_,
      fun n hn => ?_⟩, ?_⟩
  · have h1 := hlogpos n hn
    have h2 : Real.log (Real.log n) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one h1 (log_natCast_ne_one hn)
    rw [hBy n hn, Real.rpow_add h1, Real.rpow_neg h1.le, mul_comm (y n)]
    congr 2
    · norm_cast
    · rw [Real.rpow_def_of_pos h1, mul_div_cancel₀ _ h2, Real.exp_log (hy0 n hn)]
  · have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 := (hsmall hlog).sub ((h1.comp hlog).const_mul 2)
    simpa [Function.comp_def] using h2
  · have h1 := hlogpos n hn
    have h0 : (0 : ℝ) < n := by positivity
    rw [hBy n hn, Real.rpow_add h0]
    congr 1
    rw [Real.rpow_def_of_pos h0, mul_sub, mul_div_cancel₀ _ h1.ne',
      show Real.log n * (2 * (Real.log (Real.log n) / Real.log n)) = 2 * Real.log (Real.log n) by
        field_simp, Real.exp_sub, Real.exp_log (hy0 n hn), two_mul, Real.exp_add,
      Real.exp_log h1, div_eq_mul_inv, sq]
  · have h1 : Tendsto (fun n : ℕ => C / Real.log n ^ 2) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (two_ne_zero)).comp hlog).const_div_atTop C
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h2 := hlogpos n hn
      refine mul_nonneg (Real.sqrt_nonneg _) (le_trans ?_ (hB n hn).1)
      positivity
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h2 := hlogpos n hn
      rw [le_div_iff₀ (by positivity)]
      have := (hy1 n hn).2
      simp only [hy] at this
      linarith

end ContinuousWeightReluGramSqrtLaw
