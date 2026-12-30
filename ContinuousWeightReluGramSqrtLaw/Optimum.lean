/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.RingTheory.Polynomial.Bernstein
public import ContinuousWeightReluGramSqrtLaw.LowerLaw
public import ContinuousWeightReluGramSqrtLaw.Single

/-!
# From one neuron to the optimum

The number of sets in the window, the average over them, and the finiteness of the optimum for
every `n ≥ 2`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory
open scoped BigOperators Real

variable {n : ℕ}

/-! ## The size of the window -/

/-- The variance of the size of a uniform random subset. -/
theorem sum_sq_card_sub (n : ℕ) :
    ∑ T : Finset (Fin n), ((T.card : ℝ) - n / 2) ^ 2 = (2 : ℝ) ^ n * ((n : ℝ) / 4) := by
  have h1 := congrArg (Polynomial.eval (1 / 2 : ℝ)) (bernsteinPolynomial.variance ℝ n)
  rw [Polynomial.eval_finsetSum] at h1
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one, nsmul_eq_mul] at h1
  have h2 := Finset.sum_powerset_apply_card (fun k : ℕ => ((k : ℝ) - n / 2) ^ 2)
    (x := (Finset.univ : Finset (Fin n)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h2
  rw [h2]
  have h3 : ∀ k ∈ Finset.range (n + 1), n.choose k • ((k : ℝ) - n / 2) ^ 2
      = 2 ^ n * ((n * (1 / 2) - (k : ℝ)) ^ 2
        * ((n.choose k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (n - k))) := fun k hk => by
    have h4 : ((1 : ℝ) / 2) ^ k * (1 - 1 / 2) ^ (n - k) = (1 / 2) ^ n := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add]
      congr 1
      have := Finset.mem_range.1 hk
      omega
    rw [mul_assoc (n.choose k : ℝ), h4, nsmul_eq_mul, one_div, inv_pow]
    have : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, h1]
  ring

/-- Chebyshev's inequality for the size of a uniform random subset. -/
theorem card_window_ge (hn : 0 < n) : 3 / 4 * 2 ^ n ≤ ((window n).card : ℝ) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ T ∈ (window n)ᶜ, (n : ℝ) ≤ ∑ T : Finset (Fin n), ((T.card : ℝ) - n / 2) ^ 2 := by
    refine (Finset.sum_le_sum fun T hT => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun T _ _ => sq_nonneg _)
    have h2 : √(n : ℝ) < |(T.card : ℝ) - n / 2| := by
      rw [Finset.mem_compl, mem_window, not_le] at hT; exact hT
    rw [← sq_abs]
    calc (n : ℝ) = √n ^ 2 := (Real.sq_sqrt h0.le).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2.le 2
  rw [sum_sq_card_sub, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_finset,
    Fintype.card_fin] at h1
  have h3 : (window n).card ≤ 2 ^ n := by
    simpa [Fintype.card_finset] using Finset.card_le_univ (window n)
  rw [Nat.cast_sub h3] at h1
  push_cast at h1
  have h4 : (2 ^ n - ((window n).card : ℝ)) * n ≤ 2 ^ n / 4 * n := by linarith
  have h5 := le_of_mul_le_mul_right h4 h0
  linarith

/-! ## Averages over sets of degrees -/

/-- The form in which Lemma 3 of the written proof, first part, is used for a family `F` of sets: an
almost sure bound `B` for the sum of the squared coefficients replaces the sum of their means. -/
theorem IsNeuronLaw.card_mul_minEigenvalue_le {U : Set (ℝ → ℝ)} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {w : Ω → Fin n → ℝ} {g : Ω → ℝ → ℝ} (h : IsNeuronLaw U P w g)
    (F : Finset (Finset (Fin n))) {B : ℝ}
    (hB : ∀ᵐ ω ∂P, ∑ T ∈ F, walsh (g ω) (w ω) T ^ 2 ≤ B) :
    F.card * minEigenvalue (gramMatrix P w g) ≤ 2 ^ n * B := by
  have hp := h.prob
  have h1 : ∑ _T ∈ F, minEigenvalue (gramMatrix P w g)
      ≤ ∑ T ∈ F, 2 ^ n * ∫ ω, walsh (g ω) (w ω) T ^ 2 ∂P :=
    Finset.sum_le_sum fun T _ => h.minEigenvalue_le T
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← integral_finsetSum _ fun T _ => h.integrable_walsh_sq T] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∫ ω, ∑ T ∈ F, walsh (g ω) (w ω) T ^ 2 ∂P ≤ ∫ _ω, B ∂P :=
        integral_mono_ae (integrable_finsetSum _ fun T _ => h.integrable_walsh_sq T)
          (integrable_const _) hB
    _ = B := by simp

theorem IsNeuronLaw.mono {U V : Set (ℝ → ℝ)} (hUV : U ⊆ V) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {w : Ω → Fin n → ℝ} {g : Ω → ℝ → ℝ} (h : IsNeuronLaw U P w g) :
    IsNeuronLaw V P w g :=
  ⟨h.prob, h.meas, h.weight_le, h.unit_mem.mono fun _ hω => hUV hω, h.memLp⟩

theorem smallestEigenvalues_mono {U V : Set (ℝ → ℝ)} (hUV : U ⊆ V) (n : ℕ) :
    smallestEigenvalues U n ⊆ smallestEigenvalues V n := by
  rintro lam ⟨Ω, _, P, w, g, h, rfl⟩
  exact ⟨Ω, _, P, w, g, h.mono hUV, rfl⟩

theorem boundedReluUnits_subset (n : ℕ) : boundedReluUnits n ⊆ reluUnits := by
  rintro g ⟨b, _, rfl⟩
  exact ⟨b, rfl⟩

theorem reluUnits_subset : reluUnits ⊆ unitClass := by
  rintro g ⟨b, rfl⟩
  exact relu_mem_unitClass b

/-! ## Finiteness for every `n ≥ 2` -/

/-- The crude bound of Section 6 of the written proof, from one set of two elements. -/
theorem le_of_mem_smallestEigenvalues (hn : 2 ≤ n) {lam : ℝ}
    (h : lam ∈ smallestEigenvalues unitClass n) : lam ≤ 2 ^ n * (2 * n) ^ 2 := by
  obtain ⟨Ω, _, P, w, g, h, rfl⟩ := h
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n), T.card = 2 := by
    obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (n := 2) (by simpa using hn)
    exact ⟨T, hT⟩
  have h1 := h.card_mul_minEigenvalue_le {T} (B := (2 * n) ^ 2) (by
    filter_upwards [h.weight_le, h.unit_mem] with ω hw hg
    refine sum_walsh_sq_le hg (w ω) (fun S hS => ?_) fun b => ?_
    · rw [Finset.mem_singleton.1 hS, hT]
    · rw [Finset.sum_singleton, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_walsh_relu_le' hw b hT.ge) 2)
  simpa using h1

theorem bddAbove_smallestEigenvalues (hn : 2 ≤ n) : BddAbove (smallestEigenvalues unitClass n) :=
  ⟨_, fun _ h => le_of_mem_smallestEigenvalues hn h⟩

theorem gramOptimum_mono {U V : Set (ℝ → ℝ)} (hUV : U ⊆ V) (hV : V ⊆ unitClass)
    (hU : boundedReluUnits n ⊆ U) (hn : 2 ≤ n) : gramOptimum U n ≤ gramOptimum V n := by
  obtain ⟨lam, hlam, _⟩ := exists_lower hn
  exact csSup_le_csSup ((bddAbove_smallestEigenvalues hn).mono (smallestEigenvalues_mono hV n))
    ⟨lam, smallestEigenvalues_mono hU n hlam⟩ (smallestEigenvalues_mono hUV n)

theorem gramOptimum_unitClass_le (hn : 2 ≤ n) :
    gramOptimum unitClass n ≤ 2 ^ n * (2 * n) ^ 2 :=
  Real.sSup_le (fun _ h => le_of_mem_smallestEigenvalues hn h) (by positivity)

/-- Part (a) for the optimum. -/
theorem le_gramOptimum_bounded (hn : 2 ≤ n) :
    3 * 10 ^ (-8 : ℤ) / (√n * ((⌈Real.log n⌉₊ : ℝ) + 8) ^ 2)
      ≤ gramOptimum (boundedReluUnits n) n := by
  obtain ⟨lam, hlam, h⟩ := exists_lower hn
  exact h.trans (le_csSup ((bddAbove_smallestEigenvalues hn).mono (smallestEigenvalues_mono
    ((boundedReluUnits_subset n).trans reluUnits_subset) n)) hlam)

/-- Part (b) from part (c). -/
theorem gramOptimum_le_of_exp_le (hn : Real.exp 100 ≤ n) :
    gramOptimum unitClass n ≤ 10 ^ 8 / (√n * Real.log n ^ 2) := by
  have h0 : (0 : ℝ) < n := (Real.exp_pos _).trans_le hn
  have hn0 : 0 < n := by exact_mod_cast h0
  set X := 1 / (√n * Real.log n ^ 2) with hX
  have hX0 : 0 ≤ X := by positivity
  have hY : 10 ^ 8 / (√n * Real.log n ^ 2) = 10 ^ 8 * X := by rw [hX]; ring
  have hZ : 3 / 4 * 10 ^ 8 / (√n * Real.log n ^ 2) = 3 / 4 * 10 ^ 8 * X := by rw [hX]; ring
  rw [hY]
  refine Real.sSup_le ?_ (by positivity)
  rintro lam ⟨Ω, _, P, w, g, h, rfl⟩
  have h1 := h.card_mul_minEigenvalue_le (window n) (B := 3 / 4 * 10 ^ 8 * X) (by
    filter_upwards [h.weight_le, h.unit_mem] with ω hw hg
    exact (sum_window_walsh_le hw hn hg).trans_eq hZ)
  rcases le_total (minEigenvalue (gramMatrix P w g)) 0 with h2 | h2
  · exact h2.trans (by positivity)
  · have h3 := (mul_le_mul_of_nonneg_right (card_window_ge hn0) h2).trans h1
    have h4 : (0 : ℝ) < 2 ^ n := by positivity
    have h5 : 2 ^ n * (3 / 4 * minEigenvalue (gramMatrix P w g))
        ≤ 2 ^ n * (3 / 4 * 10 ^ 8 * X) := by linarith
    have h6 := le_of_mul_le_mul_left h5 h4
    linarith

end ContinuousWeightReluGramSqrtLaw
