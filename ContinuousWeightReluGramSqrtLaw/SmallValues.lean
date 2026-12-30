/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import ContinuousWeightReluGramSqrtLaw.Interp

/-!
# The measure of the set of small values

Lemma 7 of the written proof: the interpolation error and the separated points of `Interp.lean`
bound the measure of the set of `u ∈ [0, R]` with `|ψ(u)| ≤ η`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Polynomial
open scoped BigOperators Real Nat ContDiff

theorem prod_erase_abs_sub {N j : ℕ} (hj : j ≤ N) :
    ∏ i ∈ (Finset.range (N + 1)).erase j, |(j : ℝ) - i| = j ! * (N - j)! := by
  have h1 : ∏ i ∈ (Finset.range (N + 1)).erase j, |(j : ℝ) - i|
      = ∏ i ∈ Finset.range (N + 1), if i = j then 1 else |(j : ℝ) - i| := by
    rw [← Finset.mul_prod_erase (Finset.range (N + 1)) _ (Finset.mem_range.2 (by omega : j < N + 1))]
    rw [ite_eq_left_of_eq_true _ _ (by simp), one_mul]
    exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_right_of_eq_false _ _
      (by simpa using (Finset.mem_erase.1 hi).1)]
  have h2 : ∀ m : ℕ, ∏ i ∈ Finset.range m, ((m : ℝ) - i) = m ! := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ', Nat.factorial_succ]
      push_cast
      rw [← ih, mul_comm]
      congr 1
      · ring
      · exact Finset.prod_congr rfl fun i _ => by ring
  have h3 : ∀ m : ℕ, ∏ i ∈ Finset.range m, ((i : ℝ) + 1) = m ! := fun m => by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  rw [h1, show N + 1 = (j + 1) + (N - j) by omega, Finset.prod_range_add, Finset.prod_range_succ,
    ite_eq_left_of_eq_true _ _ (by simp), mul_one, ← h2 j, ← h3 (N - j)]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hc : (i : ℝ) < j := by exact_mod_cast hi'
    rw [ite_eq_right_of_eq_false _ _ (by simpa using hi'.ne), abs_of_pos (by linarith)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [ite_eq_right_of_eq_false _ _ (by simp only [eq_iff_iff, iff_false]; omega)]
    push_cast
    rw [abs_sub_comm, abs_of_pos (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
                                     linarith)]
    ring

theorem sum_inv_factorials (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ((j ! : ℝ) * (N - j)!)⁻¹ = 2 ^ N / N ! := by
  have h1 : (2 : ℝ) ^ N = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose N).symm
  rw [h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h2 : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
  have h3 : (N.choose j : ℝ) * j ! * (N - j)! = N ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h2
  have h4 : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos _
  have h5 : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos _
  have h6 : (0 : ℝ) < (N - j)! := by exact_mod_cast Nat.factorial_pos _
  have h7 : (N.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h2).ne'
  rw [← h3]
  field_simp

theorem pow_div_factorial_le (m : ℕ) : (m : ℝ) ^ m / m ! ≤ Real.exp 1 ^ m := by
  rw [← Real.exp_nat_mul, mul_one]
  exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg m) m

/-- This variant of the first bound in Lemma 7 uses `N + 1` interpolation points. -/
theorem volume_small_psi_le {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1)
    {R η : ℝ} (hR : 1 ≤ R) (hη : 0 < η) (hη1 : η ≤ 1 / 2) {N : ℕ} (hN : 6 * R ≤ N) :
    volume {u | u ∈ Set.Icc 0 R ∧ |psi w u| ≤ η}
      ≤ ENNReal.ofReal (2 * Real.exp 1 * R * (2 * η) ^ (1 / (N : ℝ))) := by
  have hN6 : (6 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hNn : 6 ≤ N := by exact_mod_cast hN6
  have hR0 : 0 < R := by linarith
  have he := Real.exp_pos 1
  set q := (2 * η) ^ (1 / (N : ℝ)) with hq
  have hq0 : 0 < q := by positivity
  have hqN : q ^ N = 2 * η := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
      inv_mul_cancel₀ hN0.ne', Real.rpow_one]
  set s := 2 * Real.exp 1 * R * q / N with hs
  have hs0 : 0 < s := by positivity
  by_contra hcon
  have hF : IsCompact {u | u ∈ Set.Icc 0 R ∧ |psi w u| ≤ η} :=
    isCompact_Icc.inter_right (isClosed_le (continuous_psi w).abs continuous_const)
  obtain ⟨u, hu, hsep⟩ := exists_separated hs0.le N hF (by
    rw [hs, mul_div_cancel₀ _ hN0.ne']; exact not_le.1 hcon)
  have hsep' : ∀ i j, i ≤ j → j ≤ N → ((j : ℝ) - i) * s ≤ u j - u i := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => intro _; simp
    | succ j hij ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hsep j (by omega)
      push_cast
      linarith
  have hu00 : 0 < u 0 := by
    rcases (hu 0 (Nat.zero_le _)).1.1.eq_or_lt with h | h
    · have := (hu 0 (Nat.zero_le _)).2
      rw [← h, psi_zero hn, abs_one] at this
      linarith
    · exact h
  have hpos : ∀ j ≤ N, 0 < u j := fun j hj => by
    have := hsep' 0 j (Nat.zero_le _) hj
    have h2 : 0 ≤ ((j : ℝ) - (0 : ℕ)) * s := by simp only [Nat.cast_zero, sub_zero]; positivity
    linarith
  have habs : ∀ i ≤ N, ∀ j ≤ N, |(j : ℝ) - i| * s ≤ |u j - u i| := fun i hi j hj => by
    rcases le_total i j with h | h
    · have hc : (i : ℝ) ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0 ≤ (j : ℝ) - i)]
      exact (hsep' i j h hj).trans (le_abs_self _)
    · have hc : (j : ℝ) ≤ i := by exact_mod_cast h
      rw [abs_sub_comm, abs_sub_comm (u j), abs_of_nonneg (by linarith : 0 ≤ (i : ℝ) - j)]
      exact (hsep' j i h hi).trans (le_abs_self _)
  have hinj : Set.InjOn u (Finset.range (N + 1)) := fun i hi j hj hij => by
    have hi' : i ≤ N := by simpa [Nat.lt_succ_iff] using hi
    have hj' : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
    have h1 := habs i hi' j hj'
    rw [hij, sub_self, abs_zero] at h1
    have h2 : |(j : ℝ) - i| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      by_contra h
      exact absurd h1 (not_le.2 (mul_pos (not_le.1 h) hs0))
    have h3 : (j : ℝ) = i := by linarith [abs_eq_zero.1 h2]
    exact_mod_cast h3.symm
  have herr := interpolation_error (contDiff_psi w) N (abs_iteratedDeriv_psi_le hw _) hu00
    (fun j hj => by linarith [hsep j hj]) hinj hpos
  rw [psi_zero hn] at herr
  -- the product term
  have h1 : (∏ j ∈ Finset.range (N + 1), u j) / (N + 1)! < 1 / 2 := by
    have h2 : ∏ j ∈ Finset.range (N + 1), u j ≤ R ^ (N + 1) := by
      calc ∏ j ∈ Finset.range (N + 1), u j ≤ ∏ _j ∈ Finset.range (N + 1), R :=
            Finset.prod_le_prod₀
              (fun j hj => (hpos j (by simpa [Nat.lt_succ_iff] using hj)).le)
              fun j hj => (hu j (by simpa [Nat.lt_succ_iff] using hj)).1.2
        _ = R ^ (N + 1) := by simp
    have h3 : R ≤ ((N + 1 : ℕ) : ℝ) / 6 := by push_cast; linarith
    have h4 : (0 : ℝ) < (N + 1)! := by exact_mod_cast Nat.factorial_pos _
    have h5 : R ^ (N + 1) ≤ (((N + 1 : ℕ) : ℝ) / 6) ^ (N + 1) := pow_le_pow_left₀ hR0.le h3 _
    calc (∏ j ∈ Finset.range (N + 1), u j) / (N + 1)!
        ≤ (((N + 1 : ℕ) : ℝ) / 6) ^ (N + 1) / (N + 1)! :=
          div_le_div_of_nonneg_right (h2.trans h5) h4.le
      _ = (((N + 1 : ℕ) : ℝ) ^ (N + 1) / (N + 1)!) / 6 ^ (N + 1) := by
          rw [div_pow]; ring
      _ ≤ Real.exp 1 ^ (N + 1) / 6 ^ (N + 1) :=
          div_le_div_of_nonneg_right (pow_div_factorial_le _) (by positivity)
      _ = (Real.exp 1 / 6) ^ (N + 1) := (div_pow _ _ _).symm
      _ ≤ (1 / 2) ^ (N + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
      _ < 1 / 2 := pow_lt_self_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  -- the Lagrange basis at zero
  have hL : ∀ j ∈ Finset.range (N + 1),
      |(Lagrange.basis (Finset.range (N + 1)) u j).eval 0|
        ≤ (R / s) ^ N * ((j ! : ℝ) * (N - j)!)⁻¹ := fun j hj => by
    have hj' : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
    rw [Lagrange.basis, eval_prod, Finset.abs_prod]
    calc ∏ i ∈ (Finset.range (N + 1)).erase j, |(Lagrange.basisDivisor (u j) (u i)).eval 0|
        ≤ ∏ i ∈ (Finset.range (N + 1)).erase j, R / s * |(j : ℝ) - i|⁻¹ := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
          have hij := (Finset.mem_erase.1 hi).1
          have hi' : i ≤ N := by simpa [Nat.lt_succ_iff] using (Finset.mem_erase.1 hi).2
          have h2 : 0 < |(j : ℝ) - i| :=
            abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hij.symm))
          have h3 := habs i hi' j hj'
          simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
          rw [abs_mul, abs_neg, abs_of_pos (hpos i hi'), abs_inv, inv_mul_eq_div]
          calc u i / |u j - u i| ≤ R / (|(j : ℝ) - i| * s) :=
                div_le_div₀ hR0.le (hu i hi').1.2 (by positivity) h3
            _ = _ := by field_simp
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hj,
            Finset.card_range, Nat.add_sub_cancel, Finset.prod_inv_distrib,
            prod_erase_abs_sub hj']
  have h2 : |∑ j ∈ Finset.range (N + 1),
      psi w (u j) * (Lagrange.basis (Finset.range (N + 1)) u j).eval 0| ≤ 1 / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range (N + 1),
          |psi w (u j) * (Lagrange.basis (Finset.range (N + 1)) u j).eval 0|
        ≤ ∑ j ∈ Finset.range (N + 1), η * ((R / s) ^ N * ((j ! : ℝ) * (N - j)!)⁻¹) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul]
          exact mul_le_mul (hu j (by simpa [Nat.lt_succ_iff] using hj)).2 (hL j hj)
            (abs_nonneg _) hη.le
      _ = η * ((R / s) ^ N * (2 ^ N / N !)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, sum_inv_factorials]
      _ = 1 / 2 * (((N : ℝ) ^ N / N !) / Real.exp 1 ^ N) := by
          have h3 : R / s = N / (2 * Real.exp 1 * q) := by rw [hs]; field_simp
          have h4 : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos _
          rw [h3, div_pow, mul_pow, mul_pow, hqN]
          field_simp
      _ ≤ 1 / 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_one (by positivity)]
          exact pow_div_factorial_le N
      _ = 1 / 2 := mul_one _
  have h3 := abs_sub_abs_le_abs_sub (1 : ℝ) (∑ j ∈ Finset.range (N + 1),
      psi w (u j) * (Lagrange.basis (Finset.range (N + 1)) u j).eval 0)
  rw [abs_one] at h3
  linarith

/-- A variant of the second bound in Lemma 7 for `ψ(2t)`. The choice `N = ⌈12 r⌉` leads to
the constants `7` and `42` in the measure estimate. -/
theorem volume_small_psi_two_le {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1)
    {r ℓ : ℝ} (hr : 1 / 2 ≤ r) (hℓ : 3 ≤ ℓ) :
    volume {t | t ∈ Set.Icc 0 r ∧ |psi w (2 * t)| ≤ Real.exp (-(ℓ / 3))}
      ≤ ENNReal.ofReal (7 * r * Real.exp (-(ℓ / 42 / r))) := by
  have hr0 : 0 < r := by linarith
  set N := ⌈12 * r⌉₊ with hN
  have hN1 : 12 * r ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 14 * r := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * r)
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hη1 : Real.exp (-(ℓ / 3)) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (ℓ / 3)])
  have h1 := volume_small_psi_le hn hw (R := 2 * r) (by linarith) (Real.exp_pos (-(ℓ / 3))) hη1
    (N := N) (by linarith)
  have h2 : {t | t ∈ Set.Icc 0 r ∧ |psi w (2 * t)| ≤ Real.exp (-(ℓ / 3))}
      = (2 * ·) ⁻¹' {u | u ∈ Set.Icc 0 (2 * r) ∧ |psi w u| ≤ Real.exp (-(ℓ / 3))} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_preimage]
    constructor
    · rintro ⟨⟨h, h'⟩, h''⟩; exact ⟨⟨by linarith, by linarith⟩, h''⟩
    · rintro ⟨⟨h, h'⟩, h''⟩; exact ⟨⟨by linarith, by linarith⟩, h''⟩
  rw [h2, Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0)]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (2 : ℝ) ^ (1 / (N : ℝ)) ≤ 6 / 5 := by
    calc (2 : ℝ) ^ (1 / (N : ℝ)) ≤ 2 ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (one_div_le_one_div_of_le (by norm_num) (by linarith))
      _ ≤ ((6 / 5 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 6 / 5 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : Real.exp (-(ℓ / 3)) ^ (1 / (N : ℝ)) ≤ Real.exp (-(ℓ / 42 / r)) := by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have : ℓ / 42 / r ≤ ℓ / 3 * (1 / N) := by
      rw [div_div, div_mul_div_comm, mul_one]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    linarith
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, abs_inv, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h5 := mul_le_mul h3 h4 (by positivity) (by norm_num)
  have h6 := Real.exp_one_lt_d9
  have h7 := Real.exp_pos (-(ℓ / 42 / r))
  calc 2⁻¹ * (2 * Real.exp 1 * (2 * r) * (2 ^ (1 / (N : ℝ)) * Real.exp (-(ℓ / 3)) ^ (1 / (N : ℝ))))
      ≤ 2⁻¹ * (2 * Real.exp 1 * (2 * r) * (6 / 5 * Real.exp (-(ℓ / 42 / r)))) := by gcongr
    _ = (12 / 5 * Real.exp 1) * (r * Real.exp (-(ℓ / 42 / r))) := by ring
    _ ≤ 7 * (r * Real.exp (-(ℓ / 42 / r))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end ContinuousWeightReluGramSqrtLaw
