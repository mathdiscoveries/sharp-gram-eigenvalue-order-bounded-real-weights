/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Coin
public import ContinuousWeightReluGramSqrtLaw.Filter
public import ContinuousWeightReluGramSqrtLaw.WeightLaw
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The lower bound

The law of the neuron is an even mixture, which `LowerLaw.lean` builds. This module treats its second
part only, for the characters of degree at least `2`. Let `n ≥ 2` and `0 < a ≤ τ / 2`. The weights are
independent with a common law `ρ` on `[-1, 1]`. The bias is independent of them, and it is a sum of
two independent variables with Fejér densities of parameters `a` and `τ`. Suppose that the cosine
transform of `ρ` is at least `1 - 1 / (2 n)` on `[-a, a]`, and at most `1 / (4 n)` in absolute value at
every `u` with `|u| ≥ 2 τ`. Then `2^n` times the mean square of each Walsh coefficient of degree at
least `2` is at least `a / (5000 π² τ³)`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory
open scoped BigOperators Real

variable {n : ℕ}

/-! ## Expectation over independent weights -/

/-- The truncation of a real number to `[-1, 1]`. -/
noncomputable def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem continuous_clip : Continuous clip := by unfold clip; fun_prop

theorem abs_clip_le (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_eq {x : ℝ} (hx : |x| ≤ 1) : clip x = x := by
  rw [clip, min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]

/-- Factoring the expectation over independent coordinates gives the lower bound needed
in Section 3 uniformly in the choice of `T`. -/
theorem expectation_trigProd_ge (hn : 2 ≤ n) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ w ∂ρ, |w| ≤ 1) {t s : ℝ}
    (h1 : 1 - 1 / (2 * n) ≤ ∫ w, Real.cos ((t - s) * w) ∂ρ)
    (h2 : |∫ w, Real.cos ((t + s) * w) ∂ρ| ≤ 1 / (4 * n)) (T : Finset (Fin n)) :
    1 / 4 ≤ 2 ^ n * ∫ W : Fin n → ℝ, trigProd (fun i => clip (W i)) T t
      * trigProd (fun i => clip (W i)) T s ∂Measure.pi fun _ => ρ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set F : Fin n → ℝ → ℝ := fun i w =>
    (if i ∈ T then Real.sin (clip w * t) else Real.cos (clip w * t))
      * if i ∈ T then Real.sin (clip w * s) else Real.cos (clip w * s) with hF
  have h3 : ∀ W : Fin n → ℝ, trigProd (fun i => clip (W i)) T t
      * trigProd (fun i => clip (W i)) T s = ∏ i, F i (W i) := fun W => by
    rw [trigProd, trigProd, ← Finset.prod_mul_distrib]
  have hic : ∀ u : ℝ, Integrable (fun w => Real.cos (u * w)) ρ := fun u =>
    Integrable.of_bound (C := 1) (show Continuous fun w => Real.cos (u * w) by
      fun_prop).aestronglyMeasurable (ae_of_all _ fun w => Real.abs_cos_le_one _)
  have h4 : ∀ i, 1 - 3 / (4 * n) ≤ 2 * ∫ w, F i w ∂ρ := fun i => by
    have h5 : ∫ w, F i w ∂ρ = ∫ w, (1 / 2 * Real.cos ((t - s) * w)
        + (if i ∈ T then -(1 / 2) else 1 / 2) * Real.cos ((t + s) * w)) ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hρ] with w hw
      simp only [hF, clip_eq hw]
      rw [show (t - s) * w = w * t - w * s by ring, show (t + s) * w = w * t + w * s by ring,
        Real.cos_sub, Real.cos_add]
      split_ifs <;> ring
    rw [h5, integral_add ((hic _).const_mul _) ((hic _).const_mul _), integral_const_mul,
      integral_const_mul]
    have h6 := abs_le.1 h2
    have h7 : 3 / (4 * n : ℝ) = 1 / (2 * n) + 1 / (4 * n) := by field_simp; norm_num
    split_ifs <;> linarith
  have h5 : (0 : ℝ) ≤ 1 - 3 / (4 * n) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  simp_rw [h3]
  rw [integral_fintype_prod_eq_prod F, show (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) by simp,
    ← Finset.prod_mul_distrib]
  calc (1 / 4 : ℝ) = 1 + n * (-(3 / (4 * n))) := by field_simp; norm_num
    _ ≤ (1 + -(3 / (4 * n))) ^ n := by
        refine one_add_mul_le_pow ?_ n
        linarith
    _ = ∏ _i : Fin n, (1 - 3 / (4 * n) : ℝ) := by simp [sub_eq_add_neg]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => h5) fun i _ => h4 i

/-! ## The region where the quadratic form is large -/

theorem integral_tri_ge {a τ t : ℝ} (ha : 0 < a) (haτ : a ≤ τ / 2)
    (ht : t ∈ Set.Icc (3 / 2 * τ) (5 / 2 * τ)) :
    a / 2 ≤ ∫ s in Set.Icc (3 / 2 * τ) (5 / 2 * τ), tri a (t - s) := by
  have hc : Continuous fun s => tri a (t - s) := (continuous_tri a).comp (by fun_prop)
  have h0 : ∫ x in (0 : ℝ)..a, tri a x = a / 2 := by
    have h1 : ∫ x in (0 : ℝ)..a, tri a x = ∫ x in (0 : ℝ)..a, (1 - x / a) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le ha.le] at hx
      have h2 : x / a ≤ 1 := by rw [div_le_one ha]; exact hx.2
      simp only [tri, abs_of_nonneg hx.1]
      exact max_eq_right (by linarith)
    have h2 : IntervalIntegrable (fun x : ℝ => x / a) volume 0 a :=
      (continuous_id.div_const a).intervalIntegrable _ _
    rw [h1, intervalIntegral.integral_sub intervalIntegrable_const h2,
      intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp; ring
  have hmono : ∀ p q : ℝ, p ≤ q → Set.Ioc p q ⊆ Set.Icc (3 / 2 * τ) (5 / 2 * τ) →
      ∫ s in p..q, tri a (t - s) ≤ ∫ s in Set.Icc (3 / 2 * τ) (5 / 2 * τ), tri a (t - s) := by
    intro p q hpq hsub
    rw [intervalIntegral.integral_of_le hpq]
    exact setIntegral_mono_set hc.continuousOn.integrableOn_Icc
      (ae_of_all _ fun s => tri_nonneg _ _) hsub.eventuallyLE
  rcases le_total t (2 * τ) with h | h
  · refine le_trans (le_of_eq ?_) (hmono t (t + a) (by linarith) fun s hs =>
      ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩)
    have h1 : ∀ s, tri a (t - s) = tri a (s - t) := fun s => by rw [tri, tri, abs_sub_comm]
    simp_rw [h1]
    rw [intervalIntegral.integral_comp_sub_right (fun x => tri a x) t, sub_self,
      add_sub_cancel_left, h0]
  · refine le_trans (le_of_eq ?_) (hmono (t - a) t (by linarith) fun s hs =>
      ⟨by linarith [hs.1], by linarith [ht.2, hs.2]⟩)
    rw [intervalIntegral.integral_comp_sub_left (fun x => tri a x) t, sub_self,
      sub_sub_cancel, h0]

/-- The weight of the band filter. -/
noncomputable def bandWeight (τ t : ℝ) : ℝ := tri τ (t - 2 * τ) * (t ^ 2)⁻¹

theorem band_eq (τ : ℝ) (w : Fin n → ℝ) (T : Finset (Fin n)) (t : ℝ) :
    band τ w T t = bandWeight τ t * trigProd w T t := by
  rw [band, kern, bandWeight, mul_assoc]

theorem bandWeight_nonneg (τ t : ℝ) : 0 ≤ bandWeight τ t :=
  mul_nonneg (tri_nonneg _ _) (by positivity)

theorem bandWeight_support {τ t : ℝ} (hτ : 0 < τ) (h : bandWeight τ t ≠ 0) :
    τ < t ∧ t < 3 * τ := by
  have h1 : ¬ τ ≤ |t - 2 * τ| := fun h2 => h (by rw [bandWeight, tri_eq_zero hτ h2, zero_mul])
  have := abs_lt.1 (not_le.1 h1)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem integrable_bandWeight {τ : ℝ} (hτ : 0 < τ) : Integrable (bandWeight τ) := by
  refine Integrable.mono' (g := fun t => (τ ^ 2)⁻¹ * tri τ (t - 2 * τ))
    (((integrable_tri hτ).comp_sub_right _).const_mul _) ?_ (ae_of_all _ fun t => ?_)
  · exact (((continuous_tri τ).comp (continuous_id.sub continuous_const)).measurable.mul
      (measurable_id.pow_const 2).inv).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (bandWeight_nonneg _ _)]
    by_cases h : bandWeight τ t = 0
    · rw [h]; exact mul_nonneg (by positivity) (tri_nonneg _ _)
    · have h1 := (bandWeight_support hτ h).1
      rw [bandWeight, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (tri_nonneg _ _)
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hτ.le h1.le 2)

theorem bandWeight_ge {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Icc (3 / 2 * τ) (5 / 2 * τ)) :
    2 / (25 * τ ^ 2) ≤ bandWeight τ t := by
  have h1 : 1 / 2 ≤ tri τ (t - 2 * τ) := by
    refine le_trans ?_ (le_max_right _ _)
    have h2 : |t - 2 * τ| / τ ≤ 1 / 2 := by
      rw [div_le_iff₀ hτ]
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  have ht0 : 0 < t := by linarith [ht.1]
  have h2 : ((5 / 2 * τ) ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ ht0.le ht.2 2)
  calc 2 / (25 * τ ^ 2) = 1 / 2 * ((5 / 2 * τ) ^ 2)⁻¹ := by field_simp; norm_num
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (tri_nonneg _ _)

/-- The lower bound for the double integral over the band. -/
theorem integral_band_ge {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (haτ : a ≤ τ / 2) {E : ℝ × ℝ → ℝ}
    {c : ℝ} (hc : 0 ≤ c)
    (hi : Integrable fun p : ℝ × ℝ => bandWeight τ p.1 * bandWeight τ p.2
      * tri a (p.1 - p.2) * E p)
    (hE : ∀ p : ℝ × ℝ, τ < p.1 → τ < p.2 → |p.1 - p.2| < a → c ≤ E p) :
    c * (4 / (625 * τ ^ 4)) * (τ * a / 2)
      ≤ ∫ p : ℝ × ℝ, bandWeight τ p.1 * bandWeight τ p.2 * tri a (p.1 - p.2) * E p := by
  set D : Set ℝ := Set.Icc (3 / 2 * τ) (5 / 2 * τ) with hD
  have h0 : ∀ p : ℝ × ℝ, bandWeight τ p.1 * bandWeight τ p.2 * tri a (p.1 - p.2) * c
      ≤ bandWeight τ p.1 * bandWeight τ p.2 * tri a (p.1 - p.2) * E p := fun p => by
    by_cases h1 : bandWeight τ p.1 = 0
    · simp [h1]
    by_cases h2 : bandWeight τ p.2 = 0
    · simp [h2]
    by_cases h3 : tri a (p.1 - p.2) = 0
    · simp [h3]
    refine mul_le_mul_of_nonneg_left (hE p (bandWeight_support hτ h1).1
      (bandWeight_support hτ h2).1 ?_) ?_
    · by_contra h4; exact h3 (tri_eq_zero ha (not_lt.1 h4))
    · exact mul_nonneg (mul_nonneg (bandWeight_nonneg _ _) (bandWeight_nonneg _ _))
        (tri_nonneg _ _)
  have h0' : ∀ p : ℝ × ℝ, 0 ≤ bandWeight τ p.1 * bandWeight τ p.2 * tri a (p.1 - p.2) * c :=
    fun p => mul_nonneg (mul_nonneg (mul_nonneg (bandWeight_nonneg _ _) (bandWeight_nonneg _ _))
        (tri_nonneg _ _)) hc
  have hct : Continuous fun p : ℝ × ℝ => tri a (p.1 - p.2) :=
    (continuous_tri a).comp (continuous_fst.sub continuous_snd)
  have hiD : IntegrableOn (fun p : ℝ × ℝ => c * (4 / (625 * τ ^ 4)) * tri a (p.1 - p.2))
      (D ×ˢ D) :=
    (continuous_const.mul hct).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hmD : MeasurableSet (D ×ˢ D) := measurableSet_Icc.prod measurableSet_Icc
  calc c * (4 / (625 * τ ^ 4)) * (τ * a / 2)
      = c * (4 / (625 * τ ^ 4)) * ∫ _t in D, a / 2 := by
        rw [setIntegral_const, hD, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring
    _ ≤ c * (4 / (625 * τ ^ 4)) * ∫ t in D, ∫ s in D, tri a (t - s) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine setIntegral_mono_on (by simp [hD]) ?_ measurableSet_Icc fun t ht =>
          integral_tri_ge ha haτ ht
        have h5 : Integrable (fun p : ℝ × ℝ => tri a (p.1 - p.2))
            ((volume.restrict D).prod (volume.restrict D)) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact hct.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        exact h5.integral_prod_left
    _ = ∫ p in D ×ˢ D, c * (4 / (625 * τ ^ 4)) * tri a (p.1 - p.2) := by
        rw [Measure.volume_eq_prod, setIntegral_prod _ (by
          rw [← Measure.volume_eq_prod]; exact hiD)]
        simp_rw [integral_const_mul]
    _ ≤ ∫ p in D ×ˢ D, bandWeight τ p.1 * bandWeight τ p.2 * tri a (p.1 - p.2) * E p := by
        refine setIntegral_mono_on hiD hi.integrableOn hmD fun p hp => ?_
        refine le_trans ?_ (h0 p)
        have h6 := mul_le_mul (bandWeight_ge hτ hp.1) (bandWeight_ge hτ hp.2) (by positivity)
          (bandWeight_nonneg _ _)
        calc c * (4 / (625 * τ ^ 4)) * tri a (p.1 - p.2)
            = 2 / (25 * τ ^ 2) * (2 / (25 * τ ^ 2)) * tri a (p.1 - p.2) * c := by
              field_simp; ring
          _ ≤ _ := by have := tri_nonneg a (p.1 - p.2); gcongr
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun p => (h0' p).trans (h0 p))

/-! ## The second part of the mixture -/

theorem measurable_clipVec : Measurable fun (W : Fin n → ℝ) (i : Fin n) => clip (W i) :=
  measurable_pi_iff.2 fun i => continuous_clip.measurable.comp (measurable_pi_apply i)

theorem continuous_trigProd_clip (T : Finset (Fin n)) :
    Continuous fun q : (Fin n → ℝ) × ℝ => trigProd (fun i => clip (q.1 i)) T q.2 := by
  unfold trigProd
  refine continuous_finsetProd _ fun i _ => ?_
  have h3 : Continuous fun q : (Fin n → ℝ) × ℝ => clip (q.1 i) * q.2 :=
    (continuous_clip.comp ((continuous_apply i).comp continuous_fst)).mul continuous_snd
  split_ifs
  · exact Real.continuous_sin.comp h3
  · exact Real.continuous_cos.comp h3

/-- The part of the kernel of the quadratic form that does not depend on the weights. -/
noncomputable def bandKernel (a τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  bandWeight τ p.1 * bandWeight τ p.2 * tri a (p.1 - p.2)

theorem integrable_bandKernel {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    Integrable (bandKernel a τ) := by
  have h3 : Integrable (fun p : ℝ × ℝ => bandWeight τ p.1 * bandWeight τ p.2)
      (volume.prod volume) :=
    (integrable_bandWeight hτ).mul_prod (integrable_bandWeight hτ)
  refine h3.mul_bdd (c := 1) (g := fun p : ℝ × ℝ => tri a (p.1 - p.2)) ((continuous_tri a).comp
    (continuous_fst.sub continuous_snd)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tri_nonneg _ _)]
  exact tri_le_one ha _

/-- The part of the kernel of the quadratic form that depends on the weights. -/
noncomputable def pairProd (T : Finset (Fin n)) (W : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  trigProd (fun i => clip (W i)) T p.1 * trigProd (fun i => clip (W i)) T p.2

theorem abs_pairProd_le (T : Finset (Fin n)) (W : Fin n → ℝ) (p : ℝ × ℝ) :
    |pairProd T W p| ≤ 1 := by
  rw [pairProd, abs_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (abs_trigProd_le_one _ _ _) (abs_trigProd_le_one _ _ _)
        (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem continuous_pairProd (T : Finset (Fin n)) :
    Continuous fun q : (Fin n → ℝ) × ℝ × ℝ => pairProd T q.1 q.2 := by
  have h1 : Continuous fun q : (Fin n → ℝ) × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
  have h2 : Continuous fun q : (Fin n → ℝ) × ℝ × ℝ => (q.1, q.2.2) := by fun_prop
  have h3 := (continuous_trigProd_clip T).comp h1
  have h4 := (continuous_trigProd_clip T).comp h2
  exact h3.mul h4

theorem integrable_kernel_mul_pairProd {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (T : Finset (Fin n))
    (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q] :
    Integrable (Function.uncurry fun (W : Fin n → ℝ) (p : ℝ × ℝ) =>
      bandKernel a τ p * pairProd T W p) (Q.prod volume) := by
  have h3 : Integrable (fun q : (Fin n → ℝ) × ℝ × ℝ => bandKernel a τ q.2) (Q.prod volume) :=
    Integrable.comp_snd (f := bandKernel a τ) (integrable_bandKernel ha hτ) Q
  have h4 : AEStronglyMeasurable (fun q : (Fin n → ℝ) × ℝ × ℝ => pairProd T q.1 q.2)
      (Q.prod volume) := (continuous_pairProd T).aestronglyMeasurable
  have h5 : ∀ᵐ q : (Fin n → ℝ) × ℝ × ℝ ∂Q.prod volume, ‖pairProd T q.1 q.2‖ ≤ 1 :=
    ae_of_all _ fun q => abs_pairProd_le T q.1 q.2
  exact h3.mul_bdd h4 h5

theorem integrable_walsh_clip_sq {T : Finset (Fin n)} (hT : 2 ≤ T.card)
    (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q] (R : Measure (ℝ × ℝ))
    [IsProbabilityMeasure R] :
    Integrable (fun q : (Fin n → ℝ) × ℝ × ℝ =>
      walsh (relu (q.2.1 + q.2.2)) (fun i => clip (q.1 i)) T ^ 2) (Q.prod R) := by
  have h1 : Measurable fun (q : (Fin n → ℝ) × ℝ × ℝ) (i : Fin n) => clip (q.1 i) :=
    measurable_clipVec.comp measurable_fst
  have h2 : Measurable fun q : (Fin n → ℝ) × ℝ × ℝ => q.2.1 + q.2.2 :=
    (measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)
  have h3 := (measurable_walsh_relu h1 h2 T).pow_const 2
  refine Integrable.of_bound (C := (2 * n) ^ 2) h3.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_walsh_relu_le' (fun i => abs_clip_le _) _ hT) 2

/-- The mean square of a Walsh coefficient of degree at least `2` under the second part of the
mixture. -/
theorem integral_walsh_sq_ge (hn : 2 ≤ n) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ w ∂ρ, |w| ≤ 1) {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (haτ : a ≤ τ / 2)
    (h1 : ∀ v : ℝ, |v| ≤ a → 1 - 1 / (2 * n) ≤ ∫ w, Real.cos (v * w) ∂ρ)
    (h2 : ∀ u : ℝ, 2 * τ ≤ |u| → |∫ w, Real.cos (u * w) ∂ρ| ≤ 1 / (4 * n))
    {T : Finset (Fin n)} (hT : 2 ≤ T.card) :
    (4 * π ^ 2)⁻¹ * (1 / 4 * (4 / (625 * τ ^ 4)) * (τ * a / 2))
      ≤ 2 ^ n * ∫ q : (Fin n → ℝ) × ℝ × ℝ,
          walsh (relu (q.2.1 + q.2.2)) (fun i => clip (q.1 i)) T ^ 2
            ∂(Measure.pi fun _ => ρ).prod ((fejerMeasure a).prod (fejerMeasure τ)) := by
  have hpa := fejerMeasure_prob ha
  have hpt := fejerMeasure_prob hτ
  set PW : Measure (Fin n → ℝ) := Measure.pi fun _ => ρ with hPW
  have hw : ∀ (W : Fin n → ℝ) i, |clip (W i)| ≤ 1 := fun W i => abs_clip_le _
  have hi := integrable_walsh_clip_sq hT PW ((fejerMeasure a).prod (fejerMeasure τ))
  have hint := integrable_kernel_mul_pairProd ha hτ T PW
  have h5 : (4 * π ^ 2)⁻¹ * ∫ W, (∫ p, bandKernel a τ p * pairProd T W p) ∂PW
      ≤ ∫ q : (Fin n → ℝ) × ℝ × ℝ,
          walsh (relu (q.2.1 + q.2.2)) (fun i => clip (q.1 i)) T ^ 2
            ∂PW.prod ((fejerMeasure a).prod (fejerMeasure τ)) := by
    rw [integral_prod _ hi, ← integral_const_mul]
    refine integral_mono (hint.integral_prod_left.const_mul _) hi.integral_prod_left fun W => ?_
    refine le_trans (le_of_eq ?_) (quadratic_le_integral_walsh_sq ha hτ (hw W) hT)
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [bandKernel, pairProd, band_eq]
    ring
  rw [integral_integral_swap hint] at h5
  simp_rw [integral_const_mul] at h5
  have h7 : Integrable fun p : ℝ × ℝ => bandWeight τ p.1 * bandWeight τ p.2
      * tri a (p.1 - p.2) * (2 ^ n * ∫ W, pairProd T W p ∂PW) := by
    refine (hint.integral_prod_right.const_mul (2 ^ n : ℝ)).congr (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, integral_const_mul, bandKernel]
    ring
  have h6 := integral_band_ge ha hτ haτ (c := 1 / 4) (by norm_num) h7
    (fun p hp1 hp2 hp3 => by
      refine expectation_trigProd_ge hn hρ (h1 _ hp3.le) (h2 _ ?_) T
      rw [abs_of_pos (by linarith)]; linarith)
  have h8 : ∫ p : ℝ × ℝ, bandWeight τ p.1 * bandWeight τ p.2 * tri a (p.1 - p.2)
      * (2 ^ n * ∫ W, pairProd T W p ∂PW)
        = 2 ^ n * ∫ p, bandKernel a τ p * (∫ W, pairProd T W p ∂PW) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [bandKernel]; ring
  rw [h8] at h6
  calc _ ≤ (4 * π ^ 2)⁻¹ * (2 ^ n * ∫ p, bandKernel a τ p * (∫ W, pairProd T W p ∂PW)) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 2 ^ n * ((4 * π ^ 2)⁻¹ * ∫ p, bandKernel a τ p * (∫ W, pairProd T W p ∂PW)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

end ContinuousWeightReluGramSqrtLaw
