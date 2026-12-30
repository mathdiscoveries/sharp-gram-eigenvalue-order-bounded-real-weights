/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Fejer
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-!
# A weight law with small spread and small transform

For real `r ≥ 9` the density proportional to `exp(-2 r w²) sinc(r w)⁴` on `[-1, 1]` has second moment
at most `16 / r²`, and its cosine transform is at most `4 e^{-r}` at all frequencies `u` with
`|u| ≥ 8 r`. The Gaussian factor makes the transform small. The factor `sinc(r w)⁴` makes the second
moment small and moves frequencies by at most `4 r`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Complex
open scoped Real

/-! ## Multiplication by `sinc` averages the transform -/

theorem sinc_eq_integral (x : ℝ) :
    (Real.sinc x : ℂ) = (1 / 2 : ℝ) * ∫ s in Set.Ioc (-1 : ℝ) 1, expI (s * x) := by
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, expI_zero, Real.sinc_zero]
    rw [intervalIntegral.integral_const]
    norm_num
  · have h1 := integral_affine_mul_expI 1 0 hx (-1) 1
    simp only [zero_mul, add_zero, ofReal_one, one_mul, ofReal_zero, zero_div] at h1
    rw [h1, Real.sinc_of_ne_zero hx, expI_eq, expI_eq, neg_one_mul, Real.cos_neg, Real.sin_neg]
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    push_cast
    field_simp
    ring

/-- The transform of `G(w) sinc(A w)` is an average of the transform of `G` over frequencies at
distance at most `A`. -/
theorem norm_transform_mul_sinc_le {G : ℝ → ℝ} (hG : Integrable G) {A K ε : ℝ} (hA : 0 ≤ A)
    (h : ∀ u : ℝ, K ≤ |u| → ‖∫ w, (G w : ℂ) * expI (w * u)‖ ≤ ε) {u : ℝ} (hu : K + A ≤ |u|) :
    ‖∫ w, ((G w * Real.sinc (A * w) : ℝ) : ℂ) * expI (w * u)‖ ≤ ε := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1) with hμ
  have hμf : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hce := continuous_expI
  have h1 : ∀ w : ℝ, ((G w * Real.sinc (A * w) : ℝ) : ℂ) * expI (w * u)
      = ∫ s, (1 / 2 : ℝ) * ((G w : ℂ) * expI (w * (u + s * A))) ∂μ := fun w => by
    rw [ofReal_mul, sinc_eq_integral, integral_const_mul, integral_const_mul]
    have h2 : ∀ s : ℝ, expI (w * (u + s * A)) = expI (w * u) * expI (s * (A * w)) := fun s => by
      rw [← expI_add]; congr 1; ring
    simp_rw [h2, integral_const_mul]
    ring
  have hint : Integrable (Function.uncurry fun (w s : ℝ) =>
      ((1 / 2 : ℝ) : ℂ) * ((G w : ℂ) * expI (w * (u + s * A)))) (volume.prod μ) := by
    have h3 : Integrable (fun p : ℝ × ℝ => (G p.1 : ℂ)) (volume.prod μ) :=
      Integrable.comp_fst (f := fun x : ℝ => (G x : ℂ)) hG.ofReal μ
    refine (h3.mul_bdd (c := 1) ?_ (ae_of_all _ fun p => ?_)).const_mul _
    · exact (show Continuous fun p : ℝ × ℝ => expI (p.1 * (u + p.2 * A)) by
        fun_prop).aestronglyMeasurable
    · rw [norm_expI]
  simp_rw [h1]
  rw [integral_integral_swap hint]
  have h4 : ∀ᵐ s ∂μ, ‖∫ w, ((1 / 2 : ℝ) : ℂ) * ((G w : ℂ) * expI (w * (u + s * A)))‖
      ≤ 1 / 2 * ε := by
    rw [hμ, ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun s hs => ?_
    rw [integral_const_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    refine mul_le_mul_of_nonneg_left (h _ ?_) (by norm_num)
    have h5 : |s * A| ≤ A := by
      rw [abs_mul, abs_of_nonneg hA]
      exact mul_le_of_le_one_left hA (abs_le.2 ⟨hs.1.le, hs.2⟩)
    have h6 : |u| ≤ |u + s * A| + |s * A| := by
      have := abs_sub (u + s * A) (s * A)
      rwa [add_sub_cancel_right] at this
    linarith
  refine (norm_integral_le_of_norm_le_const h4).trans (le_of_eq ?_)
  rw [hμ, measureReal_restrict_apply_univ, Real.volume_real_Ioc]
  norm_num
  ring

/-! ## The density -/

/-- The Gaussian factor. -/
noncomputable def gau (r w : ℝ) : ℝ := Real.exp (-(2 * r) * w ^ 2)

/-- The density before truncation and normalisation. -/
noncomputable def pre (r w : ℝ) : ℝ := gau r w * Real.sinc (r * w) ^ 4

theorem continuous_pre (r : ℝ) : Continuous (pre r) := by
  unfold pre gau
  have := Real.continuous_sinc
  fun_prop

theorem pre_nonneg (r w : ℝ) : 0 ≤ pre r w := by unfold pre gau; positivity

theorem sinc_pow_le_one (x : ℝ) (k : ℕ) : |Real.sinc x ^ k| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one x)

theorem integrable_gau_mul {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable fun w => gau r w * Real.sinc (r * w) ^ k := by
  refine (integrable_exp_neg_mul_sq (b := 2 * r) (by positivity)).mul_bdd (c := 1) ?_
    (ae_of_all _ fun w => sinc_pow_le_one _ _)
  have := Real.continuous_sinc
  exact (show Continuous fun w => Real.sinc (r * w) ^ k by fun_prop).aestronglyMeasurable

theorem norm_transform_gau {r : ℝ} (hr : 9 ≤ r) {u : ℝ} (hu : 4 * r ≤ |u|) :
    ‖∫ w, (gau r w : ℂ) * expI (w * u)‖ ≤ Real.exp (-(2 * r)) := by
  have h1 := fourierIntegral_gaussian (b := ((2 * r : ℝ) : ℂ)) (by rw [ofReal_re]; linarith) (u : ℂ)
  have h2 : ∀ w : ℝ, (gau r w : ℂ) * expI (w * u)
      = cexp (I * u * w) * cexp (-((2 * r : ℝ) : ℂ) * (w : ℂ) ^ 2) := fun w => by
    rw [gau, expI, ofReal_exp, mul_comm]
    congr 2
    · push_cast; ring
    · push_cast; ring
  simp_rw [h2]
  rw [h1, norm_mul]
  have h3 : ‖cexp (-(u : ℂ) ^ 2 / (4 * ((2 * r : ℝ) : ℂ)))‖ ≤ Real.exp (-(2 * r)) := by
    rw [show (-(u : ℂ) ^ 2 / (4 * ((2 * r : ℝ) : ℂ))) = ((-u ^ 2 / (4 * (2 * r)) : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_exp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ (by linarith)]
    have : (4 * r) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (by linarith) hu 2
    linarith
  have h4 : ‖((π : ℂ) / ((2 * r : ℝ) : ℂ)) ^ (1 / 2 : ℂ)‖ ≤ 1 := by
    rw [← ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by have := Real.pi_pos; positivity), norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := Real.pi_pos; positivity)]
    refine Real.rpow_le_one (by have := Real.pi_pos; positivity) ?_ (by norm_num)
    rw [div_le_one (by linarith)]
    linarith [Real.pi_lt_four]
  calc _ ≤ 1 * Real.exp (-(2 * r)) :=
        mul_le_mul h4 h3 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The transform of the density before truncation. -/
theorem norm_transform_pre {r : ℝ} (hr : 9 ≤ r) {u : ℝ} (hu : 8 * r ≤ |u|) :
    ‖∫ w, (pre r w : ℂ) * expI (w * u)‖ ≤ Real.exp (-(2 * r)) := by
  have h0 : 0 < r := by linarith
  have key : ∀ k : ℕ, ∀ u : ℝ, 4 * r + k * r ≤ |u| →
      ‖∫ w, ((gau r w * Real.sinc (r * w) ^ k : ℝ) : ℂ) * expI (w * u)‖
        ≤ Real.exp (-(2 * r)) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      simp only [pow_zero, mul_one]
      exact norm_transform_gau hr (by simpa using hu)
    | succ k ih =>
      intro u hu
      have := norm_transform_mul_sinc_le (integrable_gau_mul h0 k) h0.le ih (u := u)
        (by push_cast at hu; linarith)
      simpa only [pow_succ, mul_assoc] using this
  exact key 4 u (by push_cast; linarith)

theorem sinc_mul_sq_le (x : ℝ) : x ^ 2 * Real.sinc x ^ 2 ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx, ← mul_pow, mul_div_cancel₀ _ hx]; exact Real.sin_sq_le_one x

/-- The mass outside `[-1, 1]`. -/
theorem integral_pre_compl_le {r : ℝ} (hr : 9 ≤ r) :
    ∫ w in (Set.Icc (-1 : ℝ) 1)ᶜ, pre r w ≤ Real.exp (-r) / r ^ 4 := by
  have h0 : 0 < r := by linarith
  have h1 : ∀ w ∈ (Set.Icc (-1 : ℝ) 1)ᶜ, pre r w
      ≤ Real.exp (-r) / r ^ 4 * Real.exp (-r * w ^ 2) := by
    intro w hw
    have hw1 : 1 ≤ w ^ 2 := by
      by_contra h
      exact hw (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)))
    have h2 : gau r w ≤ Real.exp (-r) * Real.exp (-r * w ^ 2) := by
      rw [gau, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h3 : Real.sinc (r * w) ^ 4 ≤ (r ^ 4)⁻¹ := by
      have h4 := sinc_mul_sq_le (r * w)
      have h5 : r ^ 2 * Real.sinc (r * w) ^ 2 ≤ 1 := by
        refine le_trans ?_ h4
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact le_mul_of_one_le_right (sq_nonneg _) hw1
      rw [← one_div, le_div_iff₀ (by positivity)]
      calc Real.sinc (r * w) ^ 4 * r ^ 4 = (r ^ 2 * Real.sinc (r * w) ^ 2) ^ 2 := by ring
        _ ≤ 1 := pow_le_one₀ (by positivity) h5
    calc pre r w ≤ (Real.exp (-r) * Real.exp (-r * w ^ 2)) * (r ^ 4)⁻¹ := by
          unfold pre; gcongr
      _ = _ := by ring
  have hi : Integrable fun w : ℝ => Real.exp (-r) / r ^ 4 * Real.exp (-r * w ^ 2) :=
    (integrable_exp_neg_mul_sq h0).const_mul _
  calc ∫ w in (Set.Icc (-1 : ℝ) 1)ᶜ, pre r w
      ≤ ∫ w in (Set.Icc (-1 : ℝ) 1)ᶜ, Real.exp (-r) / r ^ 4 * Real.exp (-r * w ^ 2) :=
        setIntegral_mono_on (integrable_gau_mul h0 4).integrableOn hi.integrableOn
          measurableSet_Icc.compl h1
    _ ≤ ∫ w, Real.exp (-r) / r ^ 4 * Real.exp (-r * w ^ 2) :=
        setIntegral_le_integral hi (ae_of_all _ fun w => by positivity)
    _ = Real.exp (-r) / r ^ 4 * √(π / r) := by rw [integral_const_mul, integral_gaussian]
    _ ≤ Real.exp (-r) / r ^ 4 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.sqrt_le_one.2 ?_
        rw [div_le_one h0]
        linarith [Real.pi_lt_four]
    _ = _ := mul_one _

/-- The lower bound for the normalising constant. -/
theorem le_integral_pre {r : ℝ} (hr : 9 ≤ r) :
    1 / (2 * r) ≤ ∫ w in Set.Icc (-1 : ℝ) 1, pre r w := by
  have h0 : 0 < r := by linarith
  have hsub : Set.Icc (-r⁻¹) r⁻¹ ⊆ Set.Icc (-1 : ℝ) 1 := by
    have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact Set.Icc_subset_Icc (by linarith) this
  have h1 : ∀ w ∈ Set.Icc (-r⁻¹) r⁻¹, (1 / 4 : ℝ) ≤ pre r w := by
    intro w hw
    have hw1 : |r * w| ≤ 1 := by
      rw [abs_mul, abs_of_pos h0]
      calc r * |w| ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left (abs_le.2 hw) h0.le
        _ = 1 := mul_inv_cancel₀ h0.ne'
    have h2 : (7 / 9 : ℝ) ≤ gau r w := by
      have h3 : -(2 * r) * w ^ 2 ≥ -(2 / 9) := by
        have h4 : (r * w) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hw1
        have h5 : 9 * (r * w ^ 2) ≤ r * (r * w ^ 2) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
        nlinarith
      have := Real.add_one_le_exp (-(2 * r) * w ^ 2)
      unfold gau; linarith
    have h3 : (5 / 6 : ℝ) ≤ Real.sinc (r * w) := by
      have key : ∀ x : ℝ, 0 < x → x ≤ 1 → (5 / 6 : ℝ) ≤ Real.sinc x := fun x hx hx1 => by
        rw [Real.sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
        have h4 := Real.sin_gt_sub_cube hx
        have h5 : x ^ 3 ≤ x := by
          calc x ^ 3 = x * x ^ 2 := by ring
            _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx.le hx1) hx.le
            _ = x := mul_one x
        linarith
      rcases lt_trichotomy (r * w) 0 with h | h | h
      · rw [← Real.sinc_neg]
        exact key _ (by linarith) (by linarith [(abs_le.1 hw1).1])
      · rw [h, Real.sinc_zero]; norm_num
      · exact key _ h (abs_le.1 hw1).2
    calc (1 / 4 : ℝ) ≤ 7 / 9 * (5 / 6) ^ 4 := by norm_num
      _ ≤ pre r w := by unfold pre; gcongr
  have hr0 : 0 < r⁻¹ := inv_pos.2 h0
  calc 1 / (2 * r) = ∫ _w in Set.Icc (-r⁻¹) r⁻¹, (1 / 4 : ℝ) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        field_simp; ring
    _ ≤ ∫ w in Set.Icc (-r⁻¹) r⁻¹, pre r w := by
        refine setIntegral_mono_on (by simp) (integrable_gau_mul h0 4).integrableOn
          measurableSet_Icc h1
    _ ≤ ∫ w in Set.Icc (-1 : ℝ) 1, pre r w :=
        setIntegral_mono_set (integrable_gau_mul h0 4).integrableOn
          (ae_of_all _ fun w => pre_nonneg r w) hsub.eventuallyLE

/-- The second moment before normalisation. -/
theorem integral_sq_mul_pre_le {r : ℝ} (hr : 9 ≤ r) :
    ∫ w in Set.Icc (-1 : ℝ) 1, pre r w * w ^ 2 ≤ 2 * π / r ^ 3 := by
  have h0 : 0 < r := by linarith
  have h1 : ∀ w, pre r w * w ^ 2 ≤ 2 / r ^ 2 * (1 + (r * w) ^ 2)⁻¹ := fun w => by
    have h2 : gau r w ≤ 1 := by
      unfold gau; exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg w])
    have h3 := sinc_mul_sq_le (r * w)
    have h4 := sinc_sq_le (r * w)
    have h5 : pre r w * w ^ 2
        = gau r w * (((r * w) ^ 2 * Real.sinc (r * w) ^ 2) * Real.sinc (r * w) ^ 2) / r ^ 2 := by
      unfold pre; field_simp
    rw [h5, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc _ ≤ 1 * (1 * Real.sinc (r * w) ^ 2) := by unfold gau at *; gcongr
      _ ≤ _ := by linarith
  have hi : Integrable fun w : ℝ => 2 / r ^ 2 * (1 + (r * w) ^ 2)⁻¹ :=
    (integrable_inv_one_add_mul_sq h0.ne').const_mul _
  have hi' : IntegrableOn (fun w => pre r w * w ^ 2) (Set.Icc (-1 : ℝ) 1) :=
    ((continuous_pre r).mul (continuous_pow 2)).continuousOn.integrableOn_Icc
  calc ∫ w in Set.Icc (-1 : ℝ) 1, pre r w * w ^ 2
      ≤ ∫ w in Set.Icc (-1 : ℝ) 1, 2 / r ^ 2 * (1 + (r * w) ^ 2)⁻¹ :=
        setIntegral_mono hi' hi.integrableOn h1
    _ ≤ ∫ w, 2 / r ^ 2 * (1 + (r * w) ^ 2)⁻¹ :=
        setIntegral_le_integral hi (ae_of_all _ fun w => by positivity)
    _ = 2 * π / r ^ 3 := by
        rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => (1 + x ^ 2)⁻¹) r,
          integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.2 h0), smul_eq_mul]
        field_simp

/-- The weight law that replaces Lemma 4 of the written proof. -/
theorem exists_weight_law {r : ℝ} (hr : 9 ≤ r) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ w ∂ρ, |w| ≤ 1) ∧
      ∫ w, w ^ 2 ∂ρ ≤ 16 / r ^ 2 ∧
      ∀ u : ℝ, 8 * r ≤ |u| → |∫ w, Real.cos (u * w) ∂ρ| ≤ 4 * Real.exp (-r) := by
  have h0 : 0 < r := by linarith
  set J : Set ℝ := Set.Icc (-1 : ℝ) 1 with hJ
  set Z : ℝ := ∫ w in J, pre r w with hZ
  have hZ1 : 1 / (2 * r) ≤ Z := le_integral_pre hr
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZ1
  have hZi : Z⁻¹ ≤ 2 * r := by
    rw [inv_le_comm₀ hZ0 (by positivity), ← one_div]; exact hZ1
  have hiJ : IntegrableOn (pre r) J := (integrable_gau_mul h0 4).integrableOn
  set f : ℝ → ENNReal := fun w => ENNReal.ofReal (Z⁻¹ * pre r w) with hf
  have hfm : Measurable f := ((continuous_pre r).measurable.const_mul _).ennreal_ofReal
  set ρ : Measure ℝ := (volume.restrict J).withDensity f with hρ
  have hint : ∀ φ : ℝ → ℝ, ∫ w, φ w ∂ρ = Z⁻¹ * ∫ w in J, pre r w * φ w := fun φ => by
    rw [hρ, integral_withDensity_eq_integral_toReal_smul hfm
      (ae_of_all _ fun w => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hf, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hZ0.le) (pre_nonneg r w)), mul_assoc]
  refine ⟨ρ, ⟨?_⟩, ?_, ?_, fun u hu => ?_⟩
  · rw [hρ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hiJ.const_mul _)
        (ae_of_all _ fun w => mul_nonneg (inv_nonneg.2 hZ0.le) (pre_nonneg r w)),
      integral_const_mul, inv_mul_cancel₀ hZ0.ne', ENNReal.ofReal_one]
  · have h1 : ∀ᵐ w ∂volume.restrict J, |w| ≤ 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact ae_of_all _ fun w hw => abs_le.2 hw
    exact (withDensity_absolutelyContinuous _ _).ae_le h1
  · rw [hint]
    calc Z⁻¹ * ∫ w in J, pre r w * w ^ 2 ≤ 2 * r * (2 * π / r ^ 3) := by
          refine mul_le_mul hZi (integral_sq_mul_pre_le hr) ?_ (by positivity)
          exact integral_nonneg fun w => mul_nonneg (pre_nonneg r w) (sq_nonneg w)
      _ = 4 * π / r ^ 2 := by field_simp; ring
      _ ≤ 16 / r ^ 2 := by
          have := Real.pi_lt_four
          gcongr; linarith
  · have hce := continuous_expI
    have h1 : ∫ w in J, pre r w * Real.cos (u * w)
        = (∫ w in J, (pre r w : ℂ) * expI (w * u)).re := by
      have h2 : IntegrableOn (fun w => (pre r w : ℂ) * expI (w * u)) J := by
        have := continuous_pre r
        exact (show Continuous fun w => (pre r w : ℂ) * expI (w * u) by
          fun_prop).continuousOn.integrableOn_Icc
      have h3 := integral_re (𝕜 := ℂ) h2
      simp only [RCLike.re_eq_complex_re] at h3
      rw [← h3]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only
      rw [re_ofReal_mul, expI, Complex.exp_ofReal_mul_I_re, mul_comm w u]
    have hiC : Integrable fun w => (pre r w : ℂ) * expI (w * u) := by
      refine (integrable_gau_mul h0 4).ofReal.mul_bdd (c := 1) ?_ (ae_of_all _ fun w => ?_)
      · exact (show Continuous fun w => expI (w * u) by fun_prop).aestronglyMeasurable
      · rw [norm_expI]
    have h4 : ‖∫ w in J, (pre r w : ℂ) * expI (w * u)‖
        ≤ Real.exp (-(2 * r)) + Real.exp (-r) / r ^ 4 := by
      have h5 := integral_add_compl (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) hiC
      rw [← eq_sub_iff_add_eq] at h5
      rw [h5]
      refine (norm_sub_le _ _).trans (add_le_add (norm_transform_pre hr hu) ?_)
      refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_)
        (integral_pre_compl_le hr))
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only
      rw [norm_mul, norm_expI, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (pre_nonneg r w)]
    rw [hint, h1, abs_mul, abs_of_pos (inv_pos.2 hZ0)]
    calc _ ≤ 2 * r * (Real.exp (-(2 * r)) + Real.exp (-r) / r ^ 4) :=
          mul_le_mul hZi ((abs_re_le_norm _).trans h4) (abs_nonneg _) (by positivity)
      _ = Real.exp (-r) * (2 * (r * Real.exp (-r)) + 2 / r ^ 3) := by
          rw [show -(2 * r) = -r + -r by ring, Real.exp_add]; field_simp
      _ ≤ Real.exp (-r) * (2 * 1 + 2 / 1) := by
          have h6 : r * Real.exp (-r) ≤ 1 := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
            linarith [Real.add_one_le_exp r]
          have h7 : (1 : ℝ) ≤ r ^ 3 := one_le_pow₀ (by linarith)
          gcongr
      _ = _ := by ring

end ContinuousWeightReluGramSqrtLaw
