/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Optimum
public import ContinuousWeightReluGramSqrtLaw.Rate
public import ContinuousWeightReluGramSqrtLaw.Scaling

/-!
# The square-root law for the smallest eigenvalue

The main statements: the order `1 / (√n (log n)²)` of the optimum for every `n ≥ 2`, the explicit
lower and upper bounds, the bound for a single neuron, and the three limit forms. The statements
agree word for word with those in `Challenge.lean`, which also states `gramMatrix_spectrum` and
`relu_mem_unitClass`; these two are proved in `Basic.lean`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Filter
open scoped BigOperators Topology

/-- **The main theorem.** There are absolute constants `0 < c < C` such that, for every `n ≥ 2`, the
largest smallest eigenvalue of the population Gram matrix on the sign cube lies between
`c / (√n (log n)²)` and `C / (√n (log n)²)`. This holds for each of the three classes of
activations: ReLU units with bias `|b| ≤ n`, all ReLU units, and the class **A**. The three optima
increase in this order, so the chain below bounds each of them from both sides. The set of values
for the class **A** is bounded above, and it contains the other two sets, so all three suprema are
finite. -/
theorem gram_optimum_order :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
      BddAbove (smallestEigenvalues unitClass n) ∧
      c / (√n * Real.log n ^ 2) ≤ gramOptimum (boundedReluUnits n) n ∧
      gramOptimum (boundedReluUnits n) n ≤ gramOptimum reluUnits n ∧
      gramOptimum reluUnits n ≤ gramOptimum unitClass n ∧
      gramOptimum unitClass n ≤ C / (√n * Real.log n ^ 2) := by
  refine ⟨3 / 225 * 10 ^ (-8 : ℤ), 10 ^ 8 + 2 ^ ⌈Real.exp 100⌉₊ * (2 * ⌈Real.exp 100⌉₊) ^ 2
      * (√⌈Real.exp 100⌉₊ * Real.log ⌈Real.exp 100⌉₊ ^ 2), by norm_num, ?_, fun n hn => ?_⟩
  · have h1 : (0 : ℝ) ≤ 2 ^ ⌈Real.exp 100⌉₊ * (2 * ⌈Real.exp 100⌉₊) ^ 2
      * (√⌈Real.exp 100⌉₊ * Real.log ⌈Real.exp 100⌉₊ ^ 2) := by positivity
    have h2 : (3 / 225 * 10 ^ (-8 : ℤ) : ℝ) < 10 ^ 8 := by norm_num
    linarith
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn1
  have hl2 := Real.log_two_gt_d9
  have hl0 : 0 < Real.log n := by linarith
  refine ⟨bddAbove_smallestEigenvalues hn, ?_, gramOptimum_mono (boundedReluUnits_subset n)
    reluUnits_subset subset_rfl hn, gramOptimum_mono reluUnits_subset subset_rfl
    (boundedReluUnits_subset n) hn, ?_⟩
  · refine le_trans ?_ (le_gramOptimum_bounded hn)
    have h1 : (⌈Real.log n⌉₊ : ℝ) + 8 ≤ 15 * Real.log n := by
      have := Nat.ceil_lt_add_one hl0.le
      linarith
    have h2 : ((⌈Real.log n⌉₊ : ℝ) + 8) ^ 2 ≤ (15 * Real.log n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc 3 / 225 * 10 ^ (-8 : ℤ) / (√n * Real.log n ^ 2)
        = 3 * 10 ^ (-8 : ℤ) / (√n * (15 * Real.log n) ^ 2) := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left h2 hs.le)
  · rcases le_total (Real.exp 100) n with h | h
    · refine (gramOptimum_le_of_exp_le h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact le_add_of_nonneg_right (by positivity)
    · have h1 : n ≤ ⌈Real.exp 100⌉₊ := by exact_mod_cast h.trans (Nat.le_ceil _)
      have h1' : (n : ℝ) ≤ ⌈Real.exp 100⌉₊ := by exact_mod_cast h1
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have h2 : (2 : ℝ) ^ n ≤ 2 ^ ⌈Real.exp 100⌉₊ := pow_le_pow_right₀ (by norm_num) h1
      have h3 : Real.log n ≤ Real.log ⌈Real.exp 100⌉₊ := Real.log_le_log (by linarith) h1'
      have h4 : √(n : ℝ) ≤ √⌈Real.exp 100⌉₊ := Real.sqrt_le_sqrt h1'
      have h5 := gramOptimum_unitClass_le hn
      refine mul_le_mul (h5.trans ?_) ?_ (by positivity) (by positivity)
      · gcongr
      · gcongr

/-- **Part (a), the lower bound.** For every `n ≥ 2`,
`B_n ≥ B_n^ReLU ≥ 3 · 10⁻⁸ / (√n (⌈ln n⌉ + 8)²)`. Here `⌈ln n⌉` is the ceiling as a natural
number, which is the integer ceiling because `ln n ≥ 0`. Both suprema are over sets that are bounded
above, by `gram_optimum_order`. -/
theorem gram_optimum_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    3 * 10 ^ (-8 : ℤ) / (√n * ((⌈Real.log n⌉₊ : ℝ) + 8) ^ 2)
        ≤ gramOptimum (boundedReluUnits n) n ∧
      gramOptimum (boundedReluUnits n) n ≤ gramOptimum unitClass n := by
  exact ⟨le_gramOptimum_bounded hn, gramOptimum_mono
    ((boundedReluUnits_subset n).trans reluUnits_subset) subset_rfl subset_rfl hn⟩

/-- **Part (b), the upper bound.** For every `n ≥ e^100`, `B_n ≤ 10⁸ / (√n (ln n)²)`, where `B_n` is
the supremum over laws satisfying `IsNeuronLaw unitClass P w g`. By `gram_optimum_order` this supremum
is over a set that is bounded above, so the bound holds for the Gram matrix of every such law. -/
theorem gram_optimum_upper_bound (n : ℕ) (hn : Real.exp 100 ≤ n) :
    gramOptimum unitClass n ≤ 10 ^ 8 / (√n * Real.log n ^ 2) := by
  exact gramOptimum_le_of_exp_le hn

/-- **Part (c), the bound for a single neuron.** For every `n ≥ e^100`, every weight vector
`w ∈ [-1, 1]^n` and every `g` in the class **A**, the squares of the Walsh coefficients `ĝ_w(T)`
over the sets `T` with `| |T| - n/2 | ≤ √n` add up to at most `(3/4) · 10⁸ / (√n (ln n)²)`. -/
theorem single_neuron_bound (n : ℕ) (hn : Real.exp 100 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (g : ℝ → ℝ) (hg : g ∈ unitClass) :
    ∑ T : Finset (Fin n) with |(T.card : ℝ) - n / 2| ≤ √n, walsh g w T ^ 2
      ≤ 3 / 4 * 10 ^ 8 / (√n * Real.log n ^ 2) := by
  exact sum_window_walsh_le hw hn hg

/-- **The conjectured law and its two weaker forms.** Let `B n` be the optimum for the class **A**,
for all ReLU units, or for the ReLU units with bias `|b| ≤ n`. Then

1. `B n = n^(-1/2) (log n)^(-2 + e n)` for all `n ≥ 2`, with `e n → 0`;
2. `B n = n^(-1/2 + d n)` for all `n ≥ 2`, with `d n → 0`;
3. `√n * B n → 0`.

The first is the self-posed conjecture `B_n = n^(-1/2) (log n)^(-2 + o(1))`. -/
theorem gram_optimum_rate (U : ℕ → Set (ℝ → ℝ))
    (hU : (U = fun _ => unitClass) ∨ (U = fun _ => reluUnits) ∨ U = boundedReluUnits) :
    (∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n : ℕ, 2 ≤ n →
      gramOptimum (U n) n = (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.log n ^ (-2 + e n)) ∧
    (∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n : ℕ, 2 ≤ n →
      gramOptimum (U n) n = (n : ℝ) ^ (-(1 / 2) + d n)) ∧
    Tendsto (fun n : ℕ => √n * gramOptimum (U n) n) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, _, h⟩ := gram_optimum_order
  refine rate_of_order (B := fun n => gramOptimum (U n) n) hc (C := C) fun n hn => ?_
  obtain ⟨_, h1, h2, h3, h4⟩ := h n hn
  rcases hU with rfl | rfl | rfl
  · exact ⟨h1.trans (h2.trans h3), h4⟩
  · exact ⟨h1.trans h2, h3.trans h4⟩
  · exact ⟨h1, h2.trans (h3.trans h4)⟩

end ContinuousWeightReluGramSqrtLaw
