/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import ContinuousWeightReluGramSqrtLaw.Spread

/-!
# Interpolation of the transform of the weights

For Lemma 7 of the written proof, this module bounds the error of Lagrange interpolation at `0`
and the derivatives of `ψ`. It also selects separated points in a compact set of given measure.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Polynomial
open scoped BigOperators Real Nat ContDiff

/-! ## The interpolation error at `0` -/

/-- Rolle's theorem, repeated. -/
theorem exists_iteratedDeriv_eq_zero (k : ℕ) : ∀ {f : ℝ → ℝ} (_ : ContDiff ℝ ∞ f) (z : ℕ → ℝ)
    (_ : ∀ j < k, z j < z (j + 1)) (_ : ∀ j ≤ k, f (z j) = 0), ∃ x, iteratedDeriv k f x = 0 := by
  induction k with
  | zero => exact fun _ z _ h => ⟨z 0, by simpa using h 0 le_rfl⟩
  | succ k ih =>
    intro f hf z hz h0
    have h1 : ∀ j, ∃ y, j ≤ k → z j < y ∧ y < z (j + 1) ∧ deriv f y = 0 := fun j => by
      by_cases hj : j ≤ k
      · obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_zero (hz j (by omega)) hf.continuous.continuousOn
          ((h0 j (by omega)).trans (h0 (j + 1) (by omega)).symm)
        exact ⟨y, fun _ => ⟨hy.1, hy.2, hy'⟩⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose y hy using h1
    obtain ⟨x, hx⟩ := ih (f := deriv f) (contDiff_infty_iff_deriv.1 hf).2 y
      (fun j hj => (hy j hj.le).2.1.trans (hy (j + 1) hj).1) (fun j hj => (hy j hj).2.2)
    exact ⟨x, by rw [iteratedDeriv_succ']; exact hx⟩

theorem iteratedDeriv_eval (k : ℕ) (p : ℝ[X]) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (derivative^[k] p).eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih]
    congr 1
    ext x
    exact p.deriv

theorem iterate_derivative_eq_C {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    derivative^[k] p = C (k ! * p.coeff k) := by
  have h1 : (derivative^[k] p).natDegree ≤ 0 :=
    (natDegree_iterate_derivative p k).trans (by omega)
  rw [eq_C_of_natDegree_le_zero h1, coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

theorem contDiff_eval (p : ℝ[X]) : ContDiff ℝ ∞ fun x => p.eval x := by
  simp_rw [eval_eq_sum_range]
  fun_prop

/-- A global derivative bound suffices for the interpolation error estimate in Lemma 7,
so the proof need not locate the point supplied by Rolle's theorem. -/
theorem interpolation_error {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (N : ℕ)
    (hb : ∀ x, |iteratedDeriv (N + 1) f x| ≤ 1) {u : ℕ → ℝ} (hu0 : 0 < u 0)
    (hu : ∀ j < N, u j < u (j + 1)) (hinj : Set.InjOn u (Finset.range (N + 1)))
    (hpos : ∀ j ≤ N, 0 < u j) :
    |f 0 - ∑ j ∈ Finset.range (N + 1),
        f (u j) * (Lagrange.basis (Finset.range (N + 1)) u j).eval 0|
      ≤ (∏ j ∈ Finset.range (N + 1), u j) / (N + 1)! := by
  set s := Finset.range (N + 1) with hs
  set P := Lagrange.interpolate s u (fun j => f (u j)) with hP
  set W := Lagrange.nodal s u with hW
  have hP0 : P.eval 0 = ∑ j ∈ s, f (u j) * (Lagrange.basis s u j).eval 0 := by
    rw [hP, Lagrange.interpolate_apply, eval_finsetSum]
    simp only [eval_mul, eval_C]
  have hW0 : |W.eval 0| = ∏ j ∈ s, u j := by
    rw [hW, Lagrange.eval_nodal, Finset.abs_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [zero_sub, abs_neg, abs_of_pos (hpos j (by simpa [hs, Nat.lt_succ_iff] using hj))]
  have hWpos : 0 < |W.eval 0| := by
    rw [hW0]
    exact Finset.prod_pos fun j hj => hpos j (by simpa [hs, Nat.lt_succ_iff] using hj)
  have hWne : W.eval 0 ≠ 0 := abs_pos.1 hWpos
  set c := (f 0 - P.eval 0) / W.eval 0 with hc
  set Q := P + C c * W with hQ
  have hWdeg : W.natDegree = N + 1 := by rw [hW, Lagrange.natDegree_nodal, hs, Finset.card_range]
  have hPdeg : P.degree < ((N + 1 : ℕ) : WithBot ℕ) := by
    have := Lagrange.degree_interpolate_lt (fun j => f (u j)) hinj
    rwa [Finset.card_range] at this
  have hPnat : P.natDegree ≤ N + 1 := natDegree_le_of_degree_le hPdeg.le
  have hQdeg : Q.natDegree ≤ N + 1 := by
    refine (natDegree_add_le _ _).trans (max_le hPnat ?_)
    exact (natDegree_C_mul_le _ _).trans hWdeg.le
  have hQc : Q.coeff (N + 1) = c := by
    have h1 : W.coeff (N + 1) = 1 := by
      rw [← hWdeg]; exact Lagrange.nodal_monic
    rw [hQ, coeff_add, coeff_C_mul, h1, coeff_eq_zero_of_degree_lt hPdeg]
    ring
  have hF : ContDiff ℝ ∞ fun x => f x - Q.eval x := hf.sub (contDiff_eval Q)
  obtain ⟨x, hx⟩ := exists_iteratedDeriv_eq_zero (N + 1) hF
    (fun j => if j = 0 then 0 else u (j - 1))
    (fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using hu0
      · have := hu (j - 1) (by omega)
        rw [Nat.sub_add_cancel hj0] at this
        simpa [hj0.ne'] using this)
    (fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [ite_true, hQ, eval_add, eval_mul, eval_C, hc]
        field_simp
        ring
      · have hm : j - 1 ∈ s := by simp only [hs, Finset.mem_range]; omega
        simp only [hj0.ne', ite_false, hQ, eval_add, eval_mul, eval_C]
        rw [hW, Lagrange.eval_nodal_at_node hm, hP, Lagrange.eval_interpolate_at_node _ hinj hm]
        ring)
  have h1 : iteratedDeriv (N + 1) (fun x => f x - Q.eval x) x
      = iteratedDeriv (N + 1) f x - ((N + 1)! * c) := by
    rw [iteratedDeriv_fun_sub (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      ((contDiff_eval Q).contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedDeriv_eval, iterate_derivative_eq_C hQdeg, hQc]
    simp only [eval_C]
  rw [h1, sub_eq_zero] at hx
  have h2 := hb x
  have h3 : (0 : ℝ) < (N + 1)! := by exact_mod_cast Nat.factorial_pos _
  rw [hx, abs_mul, abs_of_pos h3] at h2
  have h4 : |f 0 - P.eval 0| = |c| * |W.eval 0| := by
    rw [← abs_mul, hc, div_mul_cancel₀ _ hWne]
  rw [← hP0, h4, hW0, le_div_iff₀ h3]
  have h5 : 0 ≤ ∏ j ∈ s, u j := by rw [← hW0]; exact abs_nonneg _
  nlinarith

/-! ## Derivatives of the transform -/

theorem contDiff_psi {n : ℕ} (w : Fin n → ℝ) : ContDiff ℝ ∞ (psi w) := by unfold psi; fun_prop

theorem abs_iteratedDeriv_cos_sum_le {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) (k : ℕ) :
    ∀ (a : Fin n → ℝ) (θ x : ℝ),
      |iteratedDeriv k (fun u => ∑ i, a i * Real.cos (w i * u + θ)) x| ≤ ∑ i, |a i| := by
  induction k with
  | zero =>
    intro a θ x
    rw [iteratedDeriv_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  | succ k ih =>
    intro a θ x
    have h1 : deriv (fun u => ∑ i, a i * Real.cos (w i * u + θ))
        = fun u => ∑ i, (a i * w i) * Real.cos (w i * u + (θ + π / 2)) := by
      ext u
      refine HasDerivAt.deriv ?_
      refine HasDerivAt.fun_sum fun i _ => ?_
      have h2 := ((((hasDerivAt_id u).const_mul (w i)).add_const θ).cos).const_mul (a i)
      convert! h2 using 1
      rw [← add_assoc, Real.cos_add_pi_div_two]
      simp only [id, mul_one]
      ring
    rw [iteratedDeriv_succ', h1]
    refine (ih _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw i)

theorem abs_iteratedDeriv_psi_le {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (psi w) x| ≤ 1 := by
  have h1 : psi w = fun u => ∑ i, (n : ℝ)⁻¹ * Real.cos (w i * u + 0) := by
    ext u; simp [psi, Finset.mul_sum]
  rw [h1]
  refine (abs_iteratedDeriv_cos_sum_le hw k _ _ _).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := by positivity
    simp [this]

/-! ## Separated points in a compact set -/

theorem exists_separated {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : ∀ {F : Set ℝ} (_ : IsCompact F)
    (_ : ENNReal.ofReal (k * s) < volume F),
    ∃ u : ℕ → ℝ, (∀ j ≤ k, u j ∈ F) ∧ ∀ j < k, u j + s ≤ u (j + 1) := by
  induction k with
  | zero =>
    intro F _ hF
    have hne : F.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.1 h] at hF
      simp at hF
    obtain ⟨x, hx⟩ := hne
    exact ⟨fun _ => x, fun _ _ => hx, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro F hF hm
    have hne : F.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.1 h] at hm
      simp at hm
    have hx := hF.sInf_mem hne
    set x := sInf F with hxdef
    have h1 : F ⊆ Set.Icc x (x + s) ∪ F ∩ Set.Ici (x + s) := fun y hy => by
      rcases le_total y (x + s) with h | h
      · exact Or.inl ⟨csInf_le hF.bddBelow hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    have h2 : ENNReal.ofReal (k * s) < volume (F ∩ Set.Ici (x + s)) := by
      have h3 := hm.trans_le ((measure_mono h1).trans (measure_union_le _ _))
      rw [Real.volume_Icc, add_sub_cancel_left] at h3
      by_contra h4
      refine absurd h3 (not_lt.2 ((add_le_add_right (not_lt.1 h4) _).trans ?_))
      rw [← ENNReal.ofReal_add hs (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast; linarith
    obtain ⟨u, hu, hu'⟩ := ih (hF.inter_right isClosed_Ici) h2
    refine ⟨fun j => if j = 0 then x else u (j - 1), fun j hj => ?_, fun j hj => ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using hx
      · simpa [hj0.ne'] using (hu (j - 1) (by omega)).1
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using (hu 0 (by omega)).2
      · have := hu' (j - 1) (by omega)
        rw [Nat.sub_add_cancel hj0] at this
        simpa [hj0.ne'] using this

end ContinuousWeightReluGramSqrtLaw
