/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Walsh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# From the class A to ReLU units

On finitely many points a function `g` of the class **A** agrees with an affine function plus a
combination of ReLU units whose coefficients have absolute sum at most `1`. The coefficients are the
differences of the successive mean slopes of `g`. An affine function has no Walsh coefficient of
degree at least `2`, so a bound for the squared coefficients of ReLU units passes to the whole
class. The last part treats biases outside `[-n, n]`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory
open scoped BigOperators

variable {n : ℕ}

/-! ## Affine functions -/

theorem chi_empty (x : Cube n) : chi ∅ x = 1 := by simp [chi]

theorem chi_singleton (i : Fin n) (x : Cube n) : chi {i} x = sgn (x i) := by simp [chi]

theorem sum_chi {T : Finset (Fin n)} (hT : T ≠ ∅) : ∑ x : Cube n, chi T x = 0 := by
  have := sum_chi_mul_chi T ∅
  simpa [chi_empty, hT] using this

/-- The Walsh coefficients of a linear form. -/
theorem sum_dot_mul_chi (w : Fin n → ℝ) (T : Finset (Fin n)) :
    ∑ x : Cube n, dot w x * chi T x = ∑ i, if {i} = T then w i * 2 ^ n else 0 := by
  simp_rw [dot, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := sum_chi_mul_chi {i} T
  simp_rw [chi_singleton] at this
  simp_rw [mul_assoc, ← Finset.mul_sum, this]
  split_ifs <;> simp

theorem walsh_affine (α β : ℝ) (w : Fin n → ℝ) {T : Finset (Fin n)} (hT : 2 ≤ T.card) :
    walsh (fun u => α + β * u) w T = 0 := by
  have h1 : T ≠ ∅ := by rintro rfl; simp at hT
  have h2 : ∀ i, {i} ≠ T := by rintro i rfl; simp at hT
  rw [walsh_eq_chi]
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_chi h1, sum_dot_mul_chi]
  simp [h2]

/-- Walsh coefficients depend only on the values at the points `⟨w, x⟩`. -/
theorem walsh_congr {g g' : ℝ → ℝ} {w : Fin n → ℝ} (h : ∀ x, g (dot w x) = g' (dot w x))
    (T : Finset (Fin n)) : walsh g w T = walsh g' w T := by
  simp_rw [walsh_eq_chi, h]

/-! ## Interpolation by ReLU units -/

/-- The mean slope of `g` between consecutive points. -/
noncomputable def slopeSeq (g : ℝ → ℝ) (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  (g (p (k + 1)) - g (p k)) / (p (k + 1) - p k)

/-- The interpolation identity that replaces the integral representation of `g`. -/
theorem interpolation {p : ℕ → ℝ} (hp : StrictMono p) (g : ℝ → ℝ) (m : ℕ) :
    ∀ j ≤ m + 1, g (p j) = g (p 0) + slopeSeq g p 0 * (p j - p 0)
      + ∑ k ∈ Finset.range m,
          (slopeSeq g p (k + 1) - slopeSeq g p k) * relu (p (k + 1)) (p j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Finset.sum_eq_zero fun k _ => ?_]
    · ring
    · rw [relu, max_eq_left, mul_zero]
      exact sub_nonpos.2 (hp.monotone (Nat.zero_le _))
  | succ j ih =>
    intro hj
    have hd : 0 < p (j + 1) - p j := sub_pos.2 (hp (Nat.lt_succ_self j))
    have h1 : g (p (j + 1)) = g (p j) + slopeSeq g p j * (p (j + 1) - p j) := by
      rw [slopeSeq, div_mul_cancel₀ _ hd.ne']; ring
    have h2 : ∀ k ∈ Finset.range m,
        (slopeSeq g p (k + 1) - slopeSeq g p k) * relu (p (k + 1)) (p (j + 1))
          = (slopeSeq g p (k + 1) - slopeSeq g p k) * relu (p (k + 1)) (p j)
            + if k < j then (slopeSeq g p (k + 1) - slopeSeq g p k) * (p (j + 1) - p j)
              else 0 := by
      intro k _
      split_ifs with hk
      · have h3 : p (k + 1) ≤ p j := hp.monotone hk
        rw [relu, relu, max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · have h3 : p (j + 1) ≤ p (k + 1) := hp.monotone (by omega)
        rw [relu, relu, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
    rw [h1, ih (by omega), Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter]
    have h4 : (Finset.range m).filter (· < j) = Finset.range j := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [h4, ← Finset.sum_mul, Finset.sum_range_sub]
    ring

/-- Finitely many points are the first terms of a strictly increasing sequence. -/
theorem exists_strictMono_cover (s : Finset ℝ) :
    ∃ (p : ℕ → ℝ) (N : ℕ), StrictMono p ∧ ∀ x, x ∈ s ↔ ∃ j < N, p j = x := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun j => j, 0, Nat.strictMono_cast, by simp⟩
  | insert a s ha ih =>
    obtain ⟨p, N, hp, hN⟩ := ih
    refine ⟨fun j => if j < N then p j else a + (j - N : ℕ), N + 1, ?_, fun x => ?_⟩
    · refine strictMono_nat_of_lt_succ fun j => ?_
      by_cases h1 : j + 1 < N
      · simp only [h1, show j < N by omega, ite_true]
        exact hp (Nat.lt_succ_self j)
      · by_cases h2 : j < N
        · simp only [h1, h2, ite_true, ite_false]
          have := ha (p j) ((hN _).2 ⟨j, h2, rfl⟩)
          have h3 : (0 : ℝ) ≤ (j + 1 - N : ℕ) := Nat.cast_nonneg _
          linarith
        · simp only [h1, h2, ite_false]
          have : j + 1 - N = (j - N) + 1 := by omega
          rw [this]; push_cast; linarith
    · rw [Finset.mem_insert, hN]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨N, Nat.lt_succ_self N, by simp⟩
        · exact ⟨j, by omega, by simp [hj]⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases h2 : j < N
        · right; exact ⟨j, h2, by simp [h2]⟩
        · left
          have : j = N := by omega
          subst this; simp

/-! ## The total variation of the mean slopes -/

theorem intervalIntegrable_of_variation {h : ℝ → ℝ} (hv : eVariationOn h Set.univ ≤ 1) (a b : ℝ) :
    IntervalIntegrable h volume a b := by
  have h1 : BoundedVariationOn h Set.univ := ne_top_of_le_ne_top ENNReal.one_ne_top hv
  obtain ⟨p, q, hp, hq, rfl⟩ := h1.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  exact (hp.mono (Set.subset_univ _)).intervalIntegrable.sub
    (hq.mono (Set.subset_univ _)).intervalIntegrable

theorem sum_abs_le_of_variation {h : ℝ → ℝ} (hv : eVariationOn h Set.univ ≤ 1) {q : ℕ → ℝ}
    (hq : Monotone q) (m : ℕ) : ∑ k ∈ Finset.range m, |h (q (k + 1)) - h (q k)| ≤ 1 := by
  have h1 := (eVariationOn.sum_le (f := h) (n := m) hq fun i => Set.mem_univ (q i)).trans hv
  simp_rw [edist_dist, Real.dist_eq] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1
  exact h1

/-- The coefficients in `interpolation` play the part of the signed measure of the written proof,
and this is its bound on the total mass. -/
theorem sum_abs_slope_le {g : ℝ → ℝ} (hg : g ∈ unitClass) {p : ℕ → ℝ} (hp : StrictMono p)
    (m : ℕ) : ∑ k ∈ Finset.range m, |slopeSeq g p (k + 1) - slopeSeq g p k| ≤ 1 := by
  obtain ⟨hac, h, hv, hae⟩ := hg
  set q : ℕ → ℝ → ℝ := fun k t => p k + (p (k + 1) - p k) * t with hq
  have hs : ∀ k, slopeSeq g p k = ∫ t in (0 : ℝ)..1, h (q k t) := fun k => by
    have hd : 0 < p (k + 1) - p k := sub_pos.2 (hp (Nat.lt_succ_self k))
    have h1 : (p (k + 1) - p k) * ∫ t in (0 : ℝ)..1, h (p k + (p (k + 1) - p k) * t)
        = ∫ u in p k..p (k + 1), h u := by
      rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul]
      ring_nf
    have h2 : ∫ u in p k..p (k + 1), h u = g (p (k + 1)) - g (p k) := by
      rw [← (hac (p k) (p (k + 1))).integral_deriv_eq_sub]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with u hu _ using hu.symm
    rw [slopeSeq, ← h2, ← h1, mul_div_cancel_left₀ _ hd.ne']
  have hqm : ∀ k, Monotone (q k) := fun k s t hst => by
    have hd : 0 < p (k + 1) - p k := sub_pos.2 (hp (Nat.lt_succ_self k))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hst hd.le)
  have hi : ∀ k, IntervalIntegrable (fun t => h (q k t)) volume 0 1 := fun k =>
    intervalIntegrable_of_variation
      ((eVariationOn.comp_le_of_monotoneOn h (q k) ((hqm k).monotoneOn _)
        (Set.mapsTo_univ _ _)).trans hv) 0 1
  have hi' : ∀ k, IntervalIntegrable (fun t => |h (q (k + 1) t) - h (q k t)|) volume 0 1 :=
    fun k => ((hi (k + 1)).sub (hi k)).abs
  calc ∑ k ∈ Finset.range m, |slopeSeq g p (k + 1) - slopeSeq g p k|
      ≤ ∑ k ∈ Finset.range m, ∫ t in (0 : ℝ)..1, |h (q (k + 1) t) - h (q k t)| := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hs, hs, ← intervalIntegral.integral_sub (hi _) (hi _)]
        exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ = ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range m, |h (q (k + 1) t) - h (q k t)| :=
        (intervalIntegral.integral_finsetSum fun k _ => hi' k).symm
    _ ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (by simpa only [Finset.sum_fn] using
            IntervalIntegrable.sum (Finset.range m) fun k _ => hi' k) intervalIntegrable_const fun t ht => ?_
        refine sum_abs_le_of_variation hv (q := fun k => q k t) (monotone_nat_of_le_succ ?_) m
        intro k
        have hd : 0 < p (k + 1) - p k := sub_pos.2 (hp (Nat.lt_succ_self k))
        have hd' : 0 < p (k + 1 + 1) - p (k + 1) := sub_pos.2 (hp (Nat.lt_succ_self _))
        have h1 : (p (k + 1) - p k) * t ≤ p (k + 1) - p k := mul_le_of_le_one_right hd.le ht.2
        have h2 : 0 ≤ (p (k + 1 + 1) - p (k + 1)) * t := mul_nonneg hd'.le ht.1
        simp only [hq]
        linarith
    _ = 1 := by simp

/-! ## The reduction -/

/-- Lemma 2 of the written proof, in the form in which it is used. -/
theorem sum_walsh_sq_le {g : ℝ → ℝ} (hg : g ∈ unitClass) (w : Fin n → ℝ)
    {F : Finset (Finset (Fin n))} (hF : ∀ T ∈ F, 2 ≤ T.card) {B : ℝ}
    (hB : ∀ b, ∑ T ∈ F, walsh (relu b) w T ^ 2 ≤ B) : ∑ T ∈ F, walsh g w T ^ 2 ≤ B := by
  obtain ⟨p, N, hp, hN⟩ := exists_strictMono_cover (Finset.univ.image (dot w))
  set c : ℕ → ℝ := fun k => slopeSeq g p (k + 1) - slopeSeq g p k with hc
  have h1 : ∀ T ∈ F, walsh g w T = ∑ k ∈ Finset.range N, c k * walsh (relu (p (k + 1))) w T := by
    intro T hT
    have h2 : ∀ x, g (dot w x) = (g (p 0) - slopeSeq g p 0 * p 0 + slopeSeq g p 0 * dot w x)
        + ∑ k ∈ Finset.range N, c k * relu (p (k + 1)) (dot w x) := fun x => by
      obtain ⟨j, hj, hx⟩ := (hN (dot w x)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      rw [← hx, interpolation hp g N j (by omega)]
      ring
    have h3 := walsh_affine (g (p 0) - slopeSeq g p 0 * p 0) (slopeSeq g p 0) w (hF T hT)
    rw [walsh_eq_chi] at h3 ⊢
    simp_rw [h2, add_mul, Finset.sum_add_distrib, mul_add]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_add] at h3
    rw [h3, zero_add]
    simp_rw [walsh_eq_chi, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hB 0)
  have hc1 : ∑ k ∈ Finset.range N, |c k| ≤ 1 := sum_abs_slope_le hg hp N
  calc ∑ T ∈ F, walsh g w T ^ 2
      ≤ ∑ T ∈ F, ∑ k ∈ Finset.range N, |c k| * walsh (relu (p (k + 1))) w T ^ 2 := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [h1 T hT]
        have h4 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
          (r := fun k => c k * walsh (relu (p (k + 1))) w T) (f := fun k => |c k|)
          (g := fun k => |c k| * walsh (relu (p (k + 1))) w T ^ 2) (fun k _ => abs_nonneg _)
          (fun k _ => by positivity)
          (fun k _ => le_of_eq (by rw [← mul_assoc, abs_mul_abs_self]; ring))
        refine h4.trans (mul_le_of_le_one_left ?_ hc1)
        exact Finset.sum_nonneg fun k _ => by positivity
    _ = ∑ k ∈ Finset.range N, |c k| * ∑ T ∈ F, walsh (relu (p (k + 1))) w T ^ 2 := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range N, |c k| * B :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
    _ ≤ B := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hB0 hc1

/-! ## Large biases -/

theorem walsh_relu_of_ge {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {b : ℝ} (hb : (n : ℝ) ≤ b)
    (T : Finset (Fin n)) : walsh (relu b) w T = 0 := by
  rw [walsh_congr (g' := fun _ => 0) (fun x => ?_)]
  · simp [walsh]
  · exact max_eq_left (by linarith [le_of_abs_le (abs_dot_le hw x)])

theorem walsh_relu_of_le {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {b : ℝ} (hb : b ≤ -n)
    {T : Finset (Fin n)} (hT : 2 ≤ T.card) : walsh (relu b) w T = 0 := by
  rw [walsh_congr (g' := fun u => -b + 1 * u) (fun x => ?_), walsh_affine _ _ _ hT]
  rw [relu, max_eq_right (by linarith [neg_le_of_abs_le (abs_dot_le hw x)])]
  ring

theorem abs_walsh_relu_le' {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) (b : ℝ)
    {T : Finset (Fin n)} (hT : 2 ≤ T.card) : |walsh (relu b) w T| ≤ 2 * n := by
  rcases le_total |b| n with h | h
  · exact abs_walsh_relu_le hw h T
  · have h0 : walsh (relu b) w T = 0 := by
      rcases le_abs.1 h with h | h
      · exact walsh_relu_of_ge hw h T
      · exact walsh_relu_of_le hw (by linarith) hT
    rw [h0, abs_zero]; positivity

end ContinuousWeightReluGramSqrtLaw
