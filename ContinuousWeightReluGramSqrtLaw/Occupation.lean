/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.SmallValues
public import ContinuousWeightReluGramSqrtLaw.Window

/-!
# Occupation of the main set

Section 5.4 of the written proof: the integrals of `t⁻⁴` and of `t⁻³` over a set of `t` at which
`|ψ(2 t)|` is at most `exp (-ℓ / 3)`. The application in `MainSet.lean` uses the variant
of Lemma 7 proved in `volume_small_psi_two_le`, together with the shift property for the second
integral.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Filter
open scoped BigOperators Real Topology

variable {n : ℕ}

/-- An antiderivative of `r⁻⁴ exp (-c / r)`. -/
noncomputable def invExpPrimitive (c r : ℝ) : ℝ :=
  Real.exp (-(c / r)) * ((c * r ^ 2)⁻¹ + 2 * (c ^ 2 * r)⁻¹ + 2 * (c ^ 3)⁻¹)

theorem hasDerivAt_invExpPrimitive {c r : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (invExpPrimitive c) ((r ^ 4)⁻¹ * Real.exp (-(c / r))) r := by
  have h1 : HasDerivAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h2 : HasDerivAt (fun r : ℝ => Real.exp (-(c * r⁻¹)))
      (Real.exp (-(c * r⁻¹)) * -(c * -(r ^ 2)⁻¹)) r := (h1.const_mul c).neg.exp
  have h3 : HasDerivAt (fun r : ℝ => c⁻¹ * r⁻¹ ^ 2 + 2 * (c ^ 2)⁻¹ * r⁻¹ + 2 * (c ^ 3)⁻¹)
      (c⁻¹ * (2 * r⁻¹ ^ (2 - 1) * -(r ^ 2)⁻¹) + 2 * (c ^ 2)⁻¹ * -(r ^ 2)⁻¹) r :=
    (((h1.pow 2).const_mul c⁻¹).add (h1.const_mul (2 * (c ^ 2)⁻¹))).add_const _
  have h4 : invExpPrimitive c = fun r : ℝ => Real.exp (-(c * r⁻¹))
      * (c⁻¹ * r⁻¹ ^ 2 + 2 * (c ^ 2)⁻¹ * r⁻¹ + 2 * (c ^ 3)⁻¹) := by
    ext r
    rw [invExpPrimitive, div_eq_mul_inv, mul_inv, mul_inv, inv_pow, mul_assoc]
  rw [h4]
  refine (h2.mul h3).congr_deriv ?_
  rw [div_eq_mul_inv, show 2 - 1 = 1 from rfl, pow_one]
  generalize Real.exp (-(c * r⁻¹)) = X
  field_simp
  ring

theorem lintegral_inv_pow_mul_exp_le {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∫⁻ r in Set.Ioi a, ENNReal.ofReal ((r ^ 4)⁻¹ * Real.exp (-(c / r)))
      ≤ ENNReal.ofReal (2 * (c ^ 3)⁻¹) := by
  have hd : ∀ r ∈ Set.Ici a, HasDerivAt (invExpPrimitive c)
      ((r ^ 4)⁻¹ * Real.exp (-(c / r))) r := fun r hr =>
    hasDerivAt_invExpPrimitive hc.ne' (ha.trans_le hr).ne'
  have h0 : ∀ r ∈ Set.Ioi a, 0 ≤ (r ^ 4)⁻¹ * Real.exp (-(c / r)) := fun r _ => by positivity
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl : Tendsto (invExpPrimitive c) atTop (𝓝 (2 * (c ^ 3)⁻¹)) := by
    have h1 : Continuous fun x : ℝ => Real.exp (-(c * x))
        * (c⁻¹ * x ^ 2 + 2 * (c ^ 2)⁻¹ * x + 2 * (c ^ 3)⁻¹) := by fun_prop
    have h2 := (h1.tendsto 0).comp hinv
    have h3 : Real.exp (-(c * 0)) * (c⁻¹ * 0 ^ 2 + 2 * (c ^ 2)⁻¹ * 0 + 2 * (c ^ 3)⁻¹)
        = 2 * (c ^ 3)⁻¹ := by simp
    rw [h3] at h2
    refine h2.congr fun r => ?_
    simp only [Function.comp, invExpPrimitive]
    rw [div_eq_mul_inv, mul_inv, mul_inv, inv_pow, mul_assoc 2]
  have h1 := integrableOn_Ioi_deriv_of_nonneg' hd h0 hl
  have h2 := integral_Ioi_of_hasDerivAt_of_nonneg' hd h0 hl
  rw [← ofReal_integral_eq_lintegral_ofReal h1
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ h0)), h2]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ invExpPrimitive c a := by unfold invExpPrimitive; positivity
  linarith

/-! ## The first integral -/

/-- The integral of `t⁻⁴`, by Fubini from the bound for the measure. -/
theorem lintegral_inv_pow_four_le {G : Set ℝ} (hG : MeasurableSet G) (hG1 : G ⊆ Set.Ici (1 / 2))
    {c : ℝ} (hc : 0 < c) (hvol : ∀ r, 1 / 2 ≤ r →
      volume (G ∩ Set.Icc 0 r) ≤ ENNReal.ofReal (7 * r * Real.exp (-(c / r)))) :
    ∫⁻ t in G, ENNReal.ofReal ((t ^ 4)⁻¹) ≤ ENNReal.ofReal (56 * (c ^ 3)⁻¹) := by
  have h1 : ∀ t ∈ G, ENNReal.ofReal ((t ^ 4)⁻¹)
      = 4 * ∫⁻ r, (Set.Ioi t).indicator (fun r => ENNReal.ofReal ((r ^ 5)⁻¹)) r := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (hG1 ht)
    have h2 := lintegral_inv_pow_Ioi ht0 3
    norm_num at h2
    rw [lintegral_indicator measurableSet_Ioi, h2, show (4 : ENNReal) = ENNReal.ofReal 4 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
  have hm5 : Measurable fun r : ℝ => ENNReal.ofReal ((r ^ 5)⁻¹) :=
    ((measurable_id.pow_const 5).inv).ennreal_ofReal
  have hm : Measurable (Function.uncurry fun (t r : ℝ) =>
      (Set.Ioi t).indicator (fun r => ENNReal.ofReal ((r ^ 5)⁻¹)) r) := by
    have : (Function.uncurry fun (t r : ℝ) =>
        (Set.Ioi t).indicator (fun r => ENNReal.ofReal ((r ^ 5)⁻¹)) r)
        = {p : ℝ × ℝ | p.1 < p.2}.indicator fun p => ENNReal.ofReal ((p.2 ^ 5)⁻¹) := by
      ext p; rfl
    rw [this]
    exact (hm5.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  rw [setLIntegral_congr_fun hG h1, lintegral_const_mul' _ _ (by simp),
    lintegral_lintegral_swap hm.aemeasurable]
  have h3 : ∀ r, ∫⁻ t in G, (Set.Ioi t).indicator (fun r => ENNReal.ofReal ((r ^ 5)⁻¹)) r
      ≤ (Set.Ioi (1 / 2 : ℝ)).indicator
        (fun r => ENNReal.ofReal 7 * ENNReal.ofReal ((r ^ 4)⁻¹ * Real.exp (-(c / r)))) r :=
    fun r => by
      have h4 : ∀ t, (Set.Ioi t).indicator (fun r => ENNReal.ofReal ((r ^ 5)⁻¹)) r
          = (Set.Iio r).indicator (fun _ => ENNReal.ofReal ((r ^ 5)⁻¹)) t := fun t => by
        by_cases h : t < r
        · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), Set.indicator_of_mem (Set.mem_Iio.2 h)]
        · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_notMem
            (by simpa using h)]
      simp_rw [h4]
      rw [setLIntegral_indicator measurableSet_Iio, setLIntegral_const]
      by_cases hr : 1 / 2 < r
      · have hr0 : 0 < r := by linarith
        rw [Set.indicator_of_mem (Set.mem_Ioi.2 hr)]
        have h5 : volume (Set.Iio r ∩ G) ≤ ENNReal.ofReal (7 * r * Real.exp (-(c / r))) :=
          (measure_mono (t := G ∩ Set.Icc 0 r) fun t ht =>
            ⟨ht.2, by linarith [Set.mem_Ici.1 (hG1 ht.2)], (Set.mem_Iio.1 ht.1).le⟩).trans
              (hvol r hr.le)
        refine (mul_le_mul_right h5 _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        field_simp
      · have h5 : Set.Iio r ∩ G = ∅ := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
          intro h h'
          have := Set.mem_Ici.1 (hG1 h')
          linarith [not_lt.1 hr]
        rw [h5, measure_empty, mul_zero]
        exact bot_le
  calc _ ≤ 4 * ∫⁻ r, (Set.Ioi (1 / 2 : ℝ)).indicator
          (fun r => ENNReal.ofReal 7 * ENNReal.ofReal ((r ^ 4)⁻¹ * Real.exp (-(c / r)))) r :=
        mul_le_mul_right (lintegral_mono h3) _
    _ = 4 * (ENNReal.ofReal 7 * ∫⁻ r in Set.Ioi (1 / 2 : ℝ),
          ENNReal.ofReal ((r ^ 4)⁻¹ * Real.exp (-(c / r)))) := by
        rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 4 * (ENNReal.ofReal 7 * ENNReal.ofReal (2 * (c ^ 3)⁻¹)) := by
        gcongr
        exact lintegral_inv_pow_mul_exp_le hc (by norm_num)
    _ = _ := by
        rw [show (4 : ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-! ## The second integral -/

theorem sum_inv_cube_le (N : ℕ) : ∑ j ∈ Finset.range N, (((j : ℝ) + 1) ^ 3)⁻¹ ≤ 2 := by
  have h1 : ∀ N : ℕ, ∑ j ∈ Finset.range N, (((j : ℝ) + 1) ^ 3)⁻¹ ≤ 2 - 2 * ((N : ℝ) + 1)⁻¹ :=
    fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have h2 : (((N : ℝ) + 1) ^ 3)⁻¹
            ≤ 2 * ((N : ℝ) + 1)⁻¹ - 2 * (((N + 1 : ℕ) : ℝ) + 1)⁻¹ := by
          have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have h3 : 2 * ((N : ℝ) + 1)⁻¹ - 2 * (((N + 1 : ℕ) : ℝ) + 1)⁻¹
              = 2 / ((N + 1) * (N + 2)) := by
            push_cast
            field_simp
            ring
          rw [h3, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
        linarith
  have h2 : 0 ≤ 2 * ((N : ℝ) + 1)⁻¹ := by positivity
  linarith [h1 N]

/-- The integral of `t⁻³` over the frequencies past the first near-recurrence, when a shift by a
multiple of `v₀` maps them into a small set `H`. -/
theorem lintegral_inv_pow_three_le {G H : Set ℝ} {v₀ : ℝ} (hv : 0 < v₀)
    (hshift : ∀ t ∈ G, v₀ ≤ t → t - ⌊t / v₀⌋₊ * v₀ ∈ H) :
    ∫⁻ t in G ∩ Set.Ici v₀, ENNReal.ofReal ((t ^ 3)⁻¹)
      ≤ ENNReal.ofReal (2 * (v₀ ^ 3)⁻¹) * volume H := by
  have h1 : G ∩ Set.Ici v₀ ⊆ ⋃ j : ℕ,
      (fun t => t - (j + 1 : ℕ) * v₀) ⁻¹' H ∩ Set.Ici ((j + 1 : ℕ) * v₀) := by
    rintro t ⟨ht, htv⟩
    have ht0 : 0 ≤ t / v₀ := div_nonneg (hv.le.trans htv) hv.le
    have h2 : 1 ≤ ⌊t / v₀⌋₊ := (Nat.one_le_floor_iff _).2 ((one_le_div hv).2 htv)
    refine Set.mem_iUnion.2 ⟨⌊t / v₀⌋₊ - 1, ?_, ?_⟩
    · rw [Set.mem_preimage, Nat.sub_add_cancel h2]; exact hshift t ht htv
    · rw [Set.mem_Ici, Nat.sub_add_cancel h2]
      exact (le_div_iff₀ hv).1 (Nat.floor_le ht0)
  have h3 : ∀ j : ℕ, ∫⁻ t in (fun t => t - (j + 1 : ℕ) * v₀) ⁻¹' H ∩ Set.Ici ((j + 1 : ℕ) * v₀),
      ENNReal.ofReal ((t ^ 3)⁻¹)
      ≤ ENNReal.ofReal ((v₀ ^ 3)⁻¹ * (((j : ℝ) + 1) ^ 3)⁻¹) * volume H := fun j => by
    have hj : 0 < ((j + 1 : ℕ) : ℝ) * v₀ := by positivity
    calc _ ≤ ∫⁻ _ in (fun t => t - (j + 1 : ℕ) * v₀) ⁻¹' H ∩ Set.Ici ((j + 1 : ℕ) * v₀),
            ENNReal.ofReal ((v₀ ^ 3)⁻¹ * (((j : ℝ) + 1) ^ 3)⁻¹) := by
          refine setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal ?_
          rw [← mul_inv, ← mul_pow]
          refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 3)
          have := Set.mem_Ici.1 ht.2
          push_cast at this
          linarith
      _ ≤ _ := by
          rw [setLIntegral_const]
          refine mul_le_mul_right ((measure_mono Set.inter_subset_left).trans_eq ?_) _
          simp_rw [sub_eq_add_neg]
          exact measure_preimage_add_right volume _ H
  calc _ ≤ ∑' j : ℕ, ∫⁻ t in (fun t => t - (j + 1 : ℕ) * v₀) ⁻¹' H ∩ Set.Ici ((j + 1 : ℕ) * v₀),
          ENNReal.ofReal ((t ^ 3)⁻¹) := (lintegral_mono_set h1).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((v₀ ^ 3)⁻¹ * (((j : ℝ) + 1) ^ 3)⁻¹) * volume H :=
        ENNReal.tsum_le_tsum h3
    _ = (∑' j : ℕ, ENNReal.ofReal ((v₀ ^ 3)⁻¹ * (((j : ℝ) + 1) ^ 3)⁻¹)) * volume H :=
        ENNReal.tsum_mul_right
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.tsum_le_of_sum_range_le fun m => ?_) _
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.mul_sum]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (sum_inv_cube_le m) (by positivity)

/-- The inequality `x³ exp (-x) ≤ 6`, in the form used for the second integral. -/
theorem inv_cube_mul_exp_le {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    (v ^ 3)⁻¹ * Real.exp (-(c / v)) ≤ 6 * (c ^ 3)⁻¹ := by
  have h1 := Real.pow_div_factorial_le_exp (c / v) (by positivity) 3
  have h2 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h2, div_le_iff₀ (by norm_num), div_pow, div_le_iff₀ (by positivity)] at h1
  rw [Real.exp_neg, ← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  linarith

end ContinuousWeightReluGramSqrtLaw
