/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Fourier
public import ContinuousWeightReluGramSqrtLaw.Spread

/-!
# The window of degrees and its kernel

The sum over `T` of `exp (i θ |T|) P_T(t) P_T(s)` is a product over the coordinates. Hence the sum of
`m(|T|) P_T(t) P_T(s)` with the multiplier `m(d) = (1 + cos ((d - n / 2) / (2 √n))) / 2` has absolute
value at most `exp (1 / 32) exp (-n D(t - s) / 4)`. The multiplier is nonnegative, and it is at least
`15 / 16` on the window `| |T| - n / 2 | ≤ √n`. This is Lemma 8 of the written proof with another
multiplier.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Complex
open scoped BigOperators Real

variable {n : ℕ}

/-! ## Generating functions over the degrees -/

theorem sum_prod_ite {R : Type*} [CommRing R] (a b : Fin n → R) :
    ∑ T : Finset (Fin n), ∏ i, (if i ∈ T then a i else b i) = ∏ i, (a i + b i) := by
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.prod_mul_prod_compl T]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]

theorem prod_ite_const {R : Type*} [CommRing R] (T : Finset (Fin n)) (c : R) :
    ∏ i, (if i ∈ T then c else 1) = c ^ T.card := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem expI_nat_mul (θ : ℝ) (k : ℕ) : expI (θ * k) = expI θ ^ k := by
  rw [expI, expI, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem sum_expI_mul_trigProd (w : Fin n → ℝ) (θ t s : ℝ) :
    ∑ T : Finset (Fin n), expI (θ * T.card) * ((trigProd w T t * trigProd w T s : ℝ) : ℂ)
      = ∏ i, (expI θ * ((Real.sin (w i * t) * Real.sin (w i * s) : ℝ) : ℂ)
          + ((Real.cos (w i * t) * Real.cos (w i * s) : ℝ) : ℂ)) := by
  rw [← sum_prod_ite]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [expI_nat_mul, ← prod_ite_const T, trigProd, trigProd, ← Finset.prod_mul_distrib,
    ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The computation in the proof of Lemma 8, for one coordinate. -/
theorem sq_norm_factor_le (θ α β : ℝ) :
    ‖expI θ * ((Real.sin α * Real.sin β : ℝ) : ℂ) + ((Real.cos α * Real.cos β : ℝ) : ℂ)‖ ^ 2
      ≤ Real.exp (-Real.sin (α - β) ^ 2 + θ ^ 2 / 4) := by
  set x := Real.sin α * Real.sin β with hx
  set y := Real.cos α * Real.cos β with hy
  have h1 : ‖expI θ * (x : ℂ) + (y : ℂ)‖ ^ 2
      = (Real.cos θ * x + y) ^ 2 + (Real.sin θ * x) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, expI_eq]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
    ring
  have h2 : (Real.cos θ * x + y) ^ 2 + (Real.sin θ * x) ^ 2
      = (x + y) ^ 2 - 2 * (1 - Real.cos θ) * (x * y) := by
    linear_combination x ^ 2 * Real.sin_sq_add_cos_sq θ
  have h3 : x + y = Real.cos (α - β) := by rw [Real.cos_sub]; ring
  have hhalf : ∀ a : ℝ, |Real.sin a * Real.cos a| ≤ 1 / 2 := fun a => by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Real.sin a + Real.cos a),
      sq_nonneg (Real.sin a - Real.cos a), Real.sin_sq_add_cos_sq a]
  have h4 : |x * y| ≤ 1 / 4 := by
    rw [show x * y = (Real.sin α * Real.cos α) * (Real.sin β * Real.cos β) by rw [hx, hy]; ring,
      abs_mul]
    calc _ ≤ (1 / 2 : ℝ) * (1 / 2) :=
          mul_le_mul (hhalf α) (hhalf β) (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  have h5 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h6 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have h7 : -(2 * (1 - Real.cos θ) * (x * y)) ≤ θ ^ 2 / 4 := by
    have h8 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h4) h5
    nlinarith
  rw [h1, h2, h3]
  have h9 := Real.add_one_le_exp (-Real.sin (α - β) ^ 2 + θ ^ 2 / 4)
  have h10 := Real.sin_sq_add_cos_sq (α - β)
  linarith

theorem norm_sum_expI_mul_trigProd_le (w : Fin n → ℝ) (θ t s : ℝ) :
    ‖∑ T : Finset (Fin n), expI (θ * T.card) * ((trigProd w T t * trigProd w T s : ℝ) : ℂ)‖
      ≤ Real.exp (n * θ ^ 2 / 8) * Real.exp (-(n * dev w (t - s) / 4)) := by
  rw [sum_expI_mul_trigProd, norm_prod]
  have h1 : ∀ i, ‖expI θ * ((Real.sin (w i * t) * Real.sin (w i * s) : ℝ) : ℂ)
      + ((Real.cos (w i * t) * Real.cos (w i * s) : ℝ) : ℂ)‖
      ≤ Real.exp ((-Real.sin (w i * (t - s)) ^ 2 + θ ^ 2 / 4) / 2) := fun i => by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [← Real.exp_nat_mul]
    have := sq_norm_factor_le θ (w i * t) (w i * s)
    rw [← mul_sub] at this
    refine this.trans_eq ?_
    push_cast
    ring_nf
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h1 i).trans_eq ?_
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h0 : (n : ℝ) ≠ 0 := by positivity
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib, dev]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  generalize ∑ i, Real.sin (w i * (t - s)) ^ 2 = X
  field_simp
  ring

/-! ## The multiplier -/

/-- The multiplier `(1 + cos ((|T| - n / 2) / (2 √n))) / 2`, a function of the degree. -/
noncomputable def mult (n : ℕ) (T : Finset (Fin n)) : ℝ :=
  (1 + Real.cos (1 / (2 * √n) * (T.card - n / 2))) / 2

theorem mult_nonneg (T : Finset (Fin n)) : 0 ≤ mult n T := by
  unfold mult
  linarith [Real.neg_one_le_cos (1 / (2 * √n) * (T.card - n / 2))]

theorem le_mult (hn : 0 < n) {T : Finset (Fin n)} (hT : |(T.card : ℝ) - n / 2| ≤ √n) :
    15 / 16 ≤ mult n T := by
  have h0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 := Real.one_sub_sq_div_two_le_cos (x := 1 / (2 * √n) * (T.card - n / 2))
  have h2 : (1 / (2 * √n) * ((T.card : ℝ) - n / 2)) ^ 2 ≤ (1 / 2) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> rw [one_div_mul_eq_div]
    · rw [le_div_iff₀ (by positivity)]; linarith [neg_le_of_abs_le hT]
    · rw [div_le_iff₀ (by positivity)]; linarith [le_of_abs_le hT]
  unfold mult
  linarith

/-- Lemma 8 with the multiplier `mult`. -/
theorem abs_sum_mult_le (hn : 0 < n) (w : Fin n → ℝ) (t s : ℝ) :
    |∑ T : Finset (Fin n), mult n T * (trigProd w T t * trigProd w T s)|
      ≤ Real.exp (1 / 32) * Real.exp (-(n * dev w (t - s) / 4)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  set θ : ℝ := 1 / (2 * √n) with hθ
  set E := Real.exp (1 / 32) * Real.exp (-(n * dev w (t - s) / 4)) with hE
  have h1 := norm_sum_expI_mul_trigProd_le w 0 t s
  have h2 := norm_sum_expI_mul_trigProd_le w θ t s
  have h3 : n * θ ^ 2 / 8 = 1 / 32 := by
    rw [hθ, div_pow, mul_pow, Real.sq_sqrt h0.le]; field_simp; norm_num
  rw [h3] at h2
  have h4 : ‖∑ T : Finset (Fin n), expI (0 * T.card)
      * ((trigProd w T t * trigProd w T s : ℝ) : ℂ)‖ ≤ E := by
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le)
    norm_num
  have h5 : ((∑ T : Finset (Fin n), mult n T * (trigProd w T t * trigProd w T s) : ℝ) : ℂ)
      = 1 / 2 * (∑ T : Finset (Fin n), expI (0 * T.card)
          * ((trigProd w T t * trigProd w T s : ℝ) : ℂ))
        + 1 / 4 * (expI (-(θ * (n / 2))) * ∑ T : Finset (Fin n), expI (θ * T.card)
            * ((trigProd w T t * trigProd w T s : ℝ) : ℂ))
        + 1 / 4 * (starRingEnd ℂ) (expI (-(θ * (n / 2))) * ∑ T : Finset (Fin n), expI (θ * T.card)
            * ((trigProd w T t * trigProd w T s : ℝ) : ℂ)) := by
    simp only [Finset.mul_sum, map_sum, ofReal_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    have h6 : expI (-(θ * (n / 2))) * expI (θ * T.card) = expI (θ * (T.card - n / 2)) := by
      rw [← expI_add]; congr 1; ring
    rw [← mul_assoc (expI (-(θ * (n / 2)))), h6, map_mul, conj_expI, conj_ofReal, zero_mul,
      expI_zero, expI_eq, expI_eq, Real.cos_neg, Real.sin_neg, mult, ← hθ]
    generalize θ * (T.card - n / 2) = x
    push_cast
    ring
  have h7 : ‖expI (-(θ * (n / 2))) * ∑ T : Finset (Fin n), expI (θ * T.card)
      * ((trigProd w T t * trigProd w T s : ℝ) : ℂ)‖ ≤ E := by
    rw [norm_mul, norm_expI, one_mul]; exact h2
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h5]
  generalize ∑ T : Finset (Fin n), expI (0 * T.card)
    * ((trigProd w T t * trigProd w T s : ℝ) : ℂ) = A at h4 ⊢
  generalize expI (-(θ * (n / 2))) * ∑ T : Finset (Fin n), expI (θ * T.card)
    * ((trigProd w T t * trigProd w T s : ℝ) : ℂ) = Z at h7 ⊢
  have h8 : ‖(1 / 2 : ℂ) * A‖ = 1 / 2 * ‖A‖ := by rw [norm_mul]; norm_num
  have h9 : ‖(1 / 4 : ℂ) * Z‖ = 1 / 4 * ‖Z‖ := by rw [norm_mul]; norm_num
  have h10 : ‖(1 / 4 : ℂ) * (starRingEnd ℂ) Z‖ = 1 / 4 * ‖Z‖ := by
    rw [norm_mul, Complex.norm_conj]; norm_num
  have h11 := norm_add_le ((1 / 2 : ℂ) * A + 1 / 4 * Z) (1 / 4 * (starRingEnd ℂ) Z)
  have h12 := norm_add_le ((1 / 2 : ℂ) * A) (1 / 4 * Z)
  linarith

/-! ## From sums of squared integrals to double integrals -/

theorem integrableOn_kern_Ici {w : Fin n → ℝ} (T : Finset (Fin n)) {G : Set ℝ}
    (hG : MeasurableSet G) (hG1 : G ⊆ Set.Ioi (1 / 4)) : IntegrableOn (kern w T) G := by
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul 17).integrableOn (s := G))
    (measurable_kern w T).aestronglyMeasurable
    ((ae_restrict_iff' hG).2 (ae_of_all _ fun t ht => ?_))
  have h1 : (1 : ℝ) / 4 < t := hG1 ht
  have h2 : 0 < t ^ 2 := by positivity
  rw [Real.norm_eq_abs, kern, abs_mul, abs_of_pos (inv_pos.2 h2), ← div_eq_mul_inv,
    inv_mul_eq_div, div_le_div_iff₀ h2 (by positivity)]
  have h3 := abs_trigProd_le_one w T t
  have h4 : 0 ≤ |trigProd w T t| := abs_nonneg _
  nlinarith

theorem sum_sq_norm_integral_le (w : Fin n → ℝ) {G : Set ℝ} (hG : MeasurableSet G)
    (hG1 : G ⊆ Set.Ioi (1 / 4)) (b : ℝ) (F : Finset (Finset (Fin n)))
    {c : Finset (Fin n) → ℝ} (hc : ∀ T, 0 ≤ c T) :
    ENNReal.ofReal (∑ T ∈ F, c T * ‖∫ t in G, (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2)
      ≤ ∫⁻ t in G, ∫⁻ s in G, ENNReal.ofReal ((t ^ 2)⁻¹) * (ENNReal.ofReal ((s ^ 2)⁻¹)
          * ENNReal.ofReal |∑ T ∈ F, c T * (trigProd w T t * trigProd w T s)|) := by
  have hce := continuous_expI
  set μ := (volume : Measure ℝ).restrict G with hμ
  set f : Finset (Fin n) → ℝ → ℂ := fun T t => (kern w T t : ℂ) * expI (-(b * t)) with hf
  have hfi : ∀ T, Integrable (f T) μ := fun T => by
    have h1 : Integrable (fun t => (kern w T t : ℂ)) μ := (integrableOn_kern_Ici T hG hG1).ofReal
    exact h1.mul_bdd (c := 1)
      (show Continuous fun t => expI (-(b * t)) by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun t => (norm_expI _).le)
  have hfc : ∀ T, Integrable (fun t => (starRingEnd ℂ) (f T t)) μ := fun T =>
    (hfi T).congr' ((Complex.continuous_conj.comp_aestronglyMeasurable (hfi T).1))
      (ae_of_all _ fun t => by simp)
  have h1 : ((∑ T ∈ F, c T * ‖∫ t, f T t ∂μ‖ ^ 2 : ℝ) : ℂ)
      = ∫ p, ∑ T ∈ F, (c T : ℂ) * (f T p.1 * (starRingEnd ℂ) (f T p.2)) ∂μ.prod μ := by
    rw [integral_finsetSum _ fun T _ => ((hfi T).mul_prod (hfc T)).const_mul _, ofReal_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [integral_const_mul, integral_prod_mul (f T) fun t => (starRingEnd ℂ) (f T t),
      integral_conj, Complex.mul_conj', ofReal_mul, ofReal_pow]
  have h2 : 0 ≤ ∑ T ∈ F, c T * ‖∫ t, f T t ∂μ‖ ^ 2 :=
    Finset.sum_nonneg fun T _ => mul_nonneg (hc T) (sq_nonneg _)
  have h3 : ENNReal.ofReal (∑ T ∈ F, c T * ‖∫ t, f T t ∂μ‖ ^ 2)
      = ‖((∑ T ∈ F, c T * ‖∫ t, f T t ∂μ‖ ^ 2 : ℝ) : ℂ)‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h2]
  rw [h3, h1]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have h4 : ∀ p : ℝ × ℝ, ‖∑ T ∈ F, (c T : ℂ) * (f T p.1 * (starRingEnd ℂ) (f T p.2))‖ₑ
      = ENNReal.ofReal ((p.1 ^ 2)⁻¹) * (ENNReal.ofReal ((p.2 ^ 2)⁻¹)
          * ENNReal.ofReal |∑ T ∈ F, c T * (trigProd w T p.1 * trigProd w T p.2)|) := fun p => by
    have h5 : ∑ T ∈ F, (c T : ℂ) * (f T p.1 * (starRingEnd ℂ) (f T p.2))
        = (((p.1 ^ 2)⁻¹ * ((p.2 ^ 2)⁻¹ * ∑ T ∈ F, c T * (trigProd w T p.1 * trigProd w T p.2)) : ℝ)
            : ℂ) * (expI (-(b * p.1)) * expI (b * p.2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [hf, map_mul, conj_ofReal, conj_expI, neg_neg, kern]
      push_cast
      ring
    rw [h5, ← ofReal_norm, norm_mul, norm_mul, norm_expI, norm_expI, Complex.norm_real,
      mul_one, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
  simp_rw [h4]
  refine le_of_eq (lintegral_prod _ ?_)
  refine Measurable.aemeasurable ?_
  have h6 : ∀ T, Continuous (trigProd w T) := continuous_trigProd w
  have h7 : Continuous fun p : ℝ × ℝ =>
      |∑ T ∈ F, c T * (trigProd w T p.1 * trigProd w T p.2)| := by fun_prop
  exact (((measurable_fst.pow_const 2).inv).ennreal_ofReal).mul
    ((((measurable_snd.pow_const 2).inv).ennreal_ofReal).mul h7.measurable.ennreal_ofReal)

/-- The double integral `S(G)` of Section 5.2, with the bound of Lemma 8 in place of the kernel and
without the constant `exp (1 / 32)`. -/
noncomputable def energy (w : Fin n → ℝ) (G : Set ℝ) : ENNReal :=
  ∫⁻ t in G, ∫⁻ s in G, ENNReal.ofReal ((t ^ 2)⁻¹) * (ENNReal.ofReal ((s ^ 2)⁻¹)
    * ENNReal.ofReal (Real.exp (-(n * dev w (t - s) / 4))))

/-- Inequality (5.4), for the multiplier `mult`. -/
theorem sum_window_le (hn : 0 < n) (w : Fin n → ℝ) {G : Set ℝ} (hG : MeasurableSet G)
    (hG1 : G ⊆ Set.Ioi (1 / 4)) (b : ℝ) {F : Finset (Finset (Fin n))}
    (hF : ∀ T ∈ F, |(T.card : ℝ) - n / 2| ≤ √n) :
    ENNReal.ofReal (∑ T ∈ F, ‖∫ t in G, (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2)
      ≤ ENNReal.ofReal (16 / 15 * Real.exp (1 / 32)) * energy w G := by
  set a : Finset (Fin n) → ℝ := fun T => ‖∫ t in G, (kern w T t : ℂ) * expI (-(b * t))‖ ^ 2
  have h1 : ∑ T ∈ F, a T ≤ 16 / 15 * ∑ T, mult n T * a T := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun T hT => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ F) fun T _ _ => ?_)
    · have := mul_le_mul_of_nonneg_right (le_mult hn (hF T hT)) (sq_nonneg _ : 0 ≤ a T)
      linarith
    · exact mul_nonneg (by norm_num) (mul_nonneg (mult_nonneg T) (sq_nonneg _))
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), mul_assoc]
  refine mul_le_mul_right ((sum_sq_norm_integral_le w hG hG1 b Finset.univ mult_nonneg).trans ?_) _
  rw [energy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  have h2 := ENNReal.ofReal_le_ofReal (abs_sum_mult_le hn w t s)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at h2
  calc _ ≤ ENNReal.ofReal ((t ^ 2)⁻¹) * (ENNReal.ofReal ((s ^ 2)⁻¹)
        * (ENNReal.ofReal (Real.exp (1 / 32))
          * ENNReal.ofReal (Real.exp (-(n * dev w (t - s) / 4))))) := by gcongr
    _ = _ := by ring

end ContinuousWeightReluGramSqrtLaw
