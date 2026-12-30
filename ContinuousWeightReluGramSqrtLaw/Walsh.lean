/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-!
# Walsh characters and the Gram matrix

The characters `χ_T(x) = ∏_{i ∈ T} x_i` of the sign cube are orthogonal. Used as test vectors they
bound the smallest eigenvalue of every Gram matrix from above. For the lower bound, we multiply the
weights by independent fair signs drawn independently of the original weights and bias. Averaging
over these signs makes the quadratic form diagonal in the Walsh characters.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory
open scoped BigOperators

variable {n : ℕ}

/-! ## Characters -/

/-- The Walsh character `χ_T(x) = ∏_{i ∈ T} x_i`. -/
noncomputable def chi (T : Finset (Fin n)) (x : Cube n) : ℝ := ∏ i ∈ T, sgn (x i)

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

theorem chi_sq (T : Finset (Fin n)) (x : Cube n) : chi T x ^ 2 = 1 := by
  rw [chi, sq, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => sgn_mul_self _

theorem abs_chi (T : Finset (Fin n)) (x : Cube n) : |chi T x| = 1 := by
  rw [chi, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => abs_sgn _

theorem walsh_eq_chi (g : ℝ → ℝ) (w : Fin n → ℝ) (T : Finset (Fin n)) :
    walsh g w T = (2 ^ n : ℝ)⁻¹ * ∑ x : Cube n, g (dot w x) * chi T x := rfl

/-- Sums over the cube of products of functions of one coordinate factor. -/
theorem sum_cube_prod {R : Type*} [CommSemiring R] (f : Fin n → Bool → R) :
    ∑ x : Cube n, ∏ i, f i (x i) = ∏ i, (f i true + f i false) := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact Finset.prod_congr rfl fun i _ => Fintype.sum_bool _

theorem chi_eq_prod_ite (T : Finset (Fin n)) (x : Cube n) :
    chi T x = ∏ i, if i ∈ T then sgn (x i) else 1 := by
  rw [chi, Finset.prod_ite_mem, Finset.univ_inter]

/-- Orthogonality of the characters. -/
theorem sum_chi_mul_chi (S T : Finset (Fin n)) :
    ∑ x : Cube n, chi S x * chi T x = if S = T then 2 ^ n else 0 := by
  have h1 : ∀ x : Cube n, chi S x * chi T x
      = ∏ i, ((if i ∈ S then sgn (x i) else 1) * if i ∈ T then sgn (x i) else 1) := fun x => by
    rw [Finset.prod_mul_distrib, chi_eq_prod_ite, chi_eq_prod_ite]
  simp_rw [h1]
  rw [sum_cube_prod fun i b => (if i ∈ S then sgn b else 1) * if i ∈ T then sgn b else 1]
  split_ifs with h
  · subst h
    rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)) fun i _ => ?_]
    · simp
    · split_ifs <;> norm_num [sgn]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp_all [sgn]

/-- Orthogonality in the other variable. -/
theorem sum_chi_mul_chi' (x y : Cube n) :
    ∑ T : Finset (Fin n), chi T x * chi T y = if x = y then 2 ^ n else 0 := by
  have h1 : ∀ T : Finset (Fin n), chi T x * chi T y = ∏ i ∈ T, sgn (x i) * sgn (y i) := fun T => by
    rw [chi, chi, Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with h
  · subst h
    simp [sgn_mul_self, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    revert hi
    cases x i <;> cases y i <;> simp [sgn]

/-- Parseval's identity on the cube. -/
theorem parseval (a : Finset (Fin n) → ℝ) :
    ∑ y : Cube n, (∑ T, a T * chi T y) ^ 2 = 2 ^ n * ∑ T, a T ^ 2 := by
  have h1 : ∀ y : Cube n, (∑ T, a T * chi T y) ^ 2
      = ∑ S, ∑ T, a S * a T * (chi S y * chi T y) := fun y => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Cube n))), ← Finset.mul_sum,
    sum_chi_mul_chi]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

/-- The Walsh expansion of a function on the cube. -/
theorem walsh_expansion (f : Cube n → ℝ) (x : Cube n) :
    f x = ∑ T, ((2 ^ n : ℝ)⁻¹ * ∑ z, f z * chi T z) * chi T x := by
  have h1 : ∀ T : Finset (Fin n), ((2 ^ n : ℝ)⁻¹ * ∑ z, f z * chi T z) * chi T x
      = ∑ z, (2 ^ n : ℝ)⁻¹ * f z * (chi T z * chi T x) := fun T => by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_chi_mul_chi']
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

/-! ## The upper bound by test characters -/

/-- Lemma 3 of the written proof, first part, for one character. -/
theorem IsNeuronLaw.minEigenvalue_le {U : Set (ℝ → ℝ)} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {w : Ω → Fin n → ℝ} {g : Ω → ℝ → ℝ} (h : IsNeuronLaw U P w g)
    (T : Finset (Fin n)) :
    minEigenvalue (gramMatrix P w g) ≤ 2 ^ n * ∫ ω, walsh (g ω) (w ω) T ^ 2 ∂P := by
  have h1 := ((gramMatrix_spectrum _ P w g h).2.2 _).1 le_rfl (chi T)
  rw [h.quadratic_form] at h1
  have h2 : ∀ ω, (∑ x, chi T x * g ω (dot (w ω) x)) ^ 2
      = (2 ^ n) ^ 2 * walsh (g ω) (w ω) T ^ 2 := fun ω => by
    rw [walsh_eq_chi, ← mul_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun x _ => mul_comm _ _)
  simp_rw [h2, integral_const_mul, chi_sq] at h1
  have h3 : ∑ _x : Cube n, (1 : ℝ) = 2 ^ n := by simp
  rw [h3] at h1
  have h4 : (0 : ℝ) < 2 ^ n := by positivity
  refine le_of_mul_le_mul_right ?_ h4
  linarith

/-- The squared Walsh coefficients of a neuron law have finite expectations. -/
theorem IsNeuronLaw.integrable_walsh_sq {U : Set (ℝ → ℝ)} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {w : Ω → Fin n → ℝ} {g : Ω → ℝ → ℝ} (h : IsNeuronLaw U P w g)
    (T : Finset (Fin n)) : Integrable (fun ω => walsh (g ω) (w ω) T ^ 2) P := by
  have h1 : MemLp (fun ω => ∑ x, g ω (dot (w ω) x) * chi T x) 2 P :=
    memLp_finsetSum _ fun x _ => (h.memLp x).mul_const _
  exact (h1.const_mul _).integrable_sq

/-! ## Independent fair signs -/

/-- The coordinatewise product of two sign vectors. -/
def signMul (y x : Cube n) : Cube n := fun i => y i == x i

theorem sgn_signMul (y x : Cube n) (i : Fin n) : sgn (signMul y x i) = sgn (y i) * sgn (x i) := by
  unfold signMul
  cases y i <;> cases x i <;> simp [sgn]

theorem chi_signMul (T : Finset (Fin n)) (y x : Cube n) :
    chi T (signMul y x) = chi T y * chi T x := by
  simp_rw [chi, sgn_signMul, Finset.prod_mul_distrib]

theorem dot_sgn_mul (w : Fin n → ℝ) (y x : Cube n) :
    dot (fun i => sgn (y i) * w i) x = dot w (signMul y x) := by
  simp_rw [dot, sgn_signMul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Summing over all coordinate sign changes eliminates the cross terms between characters.
The sum is unnormalised. -/
theorem sum_signs_quadratic (g : ℝ → ℝ) (w : Fin n → ℝ) (c : Cube n → ℝ) :
    ∑ y : Cube n, (∑ x, c x * g (dot (fun i => sgn (y i) * w i) x)) ^ 2
      = 2 ^ n * ∑ T, (∑ x, c x * chi T x) ^ 2 * walsh g w T ^ 2 := by
  have h1 : ∀ y : Cube n, ∑ x, c x * g (dot (fun i => sgn (y i) * w i) x)
      = ∑ T, ((∑ x, c x * chi T x) * walsh g w T) * chi T y := fun y => by
    have h2 : ∀ x, c x * g (dot (fun i => sgn (y i) * w i) x)
        = ∑ T, c x * chi T x * (walsh g w T * chi T y) := fun x => by
      rw [dot_sgn_mul, walsh_expansion (fun z => g (dot w z)) (signMul y x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [chi_signMul, walsh_eq_chi]
      ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_mul]
    ring
  simp_rw [h1, parseval, mul_pow]

theorem sum_sq_eq (c : Cube n → ℝ) :
    ∑ x, c x ^ 2 = (2 ^ n : ℝ)⁻¹ * ∑ T, (∑ x, c x * chi T x) ^ 2 := by
  conv_lhs => enter [2, x]; rw [walsh_expansion c x]
  rw [parseval, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  field_simp

/-- The uniform probability measure on the sign cube. -/
noncomputable def cubeMeasure (n : ℕ) : Measure (Cube n) := (2 ^ n : ENNReal)⁻¹ • Measure.count

instance : IsProbabilityMeasure (cubeMeasure n) := by
  refine ⟨?_⟩
  rw [cubeMeasure, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

theorem integral_cubeMeasure (f : Cube n → ℝ) :
    ∫ y, f y ∂cubeMeasure n = (2 ^ n : ℝ)⁻¹ * ∑ y, f y := by
  rw [cubeMeasure, integral_smul_measure, integral_fintype .of_finite]
  simp [Measure.real]

theorem abs_dot_le {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) (x : Cube n) : |dot w x| ≤ n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |w i * sgn (x i)| ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by rw [abs_mul, abs_sgn, mul_one]; exact hw i
    _ = n := by simp

theorem abs_relu_le (b u : ℝ) : |relu b u| ≤ |u| + |b| := by
  rw [relu, abs_of_nonneg (le_max_left _ _)]
  refine max_le (by positivity) ?_
  linarith [le_abs_self u, neg_abs_le b]

theorem measurable_relu_dot {Ω : Type*} [MeasurableSpace Ω] {w : Ω → Fin n → ℝ} {b : Ω → ℝ}
    (hw : Measurable w) (hb : Measurable b) (x : Cube n) :
    Measurable fun ω => relu (b ω) (dot (w ω) x) := by
  unfold relu dot
  fun_prop

theorem measurable_walsh_relu {Ω : Type*} [MeasurableSpace Ω] {w : Ω → Fin n → ℝ} {b : Ω → ℝ}
    (hw : Measurable w) (hb : Measurable b) (T : Finset (Fin n)) :
    Measurable fun ω => walsh (relu (b ω)) (w ω) T := by
  simp_rw [walsh_eq_chi]
  exact (Finset.measurable_sum _ fun x _ =>
    (measurable_relu_dot hw hb x).mul_const _).const_mul _

theorem abs_walsh_relu_le {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {b : ℝ} (hb : |b| ≤ n)
    (T : Finset (Fin n)) : |walsh (relu b) w T| ≤ 2 * n := by
  rw [walsh_eq_chi, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ n)⁻¹),
    inv_mul_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x : Cube n, |relu b (dot w x) * chi T x| ≤ ∑ _x : Cube n, (2 * n : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_chi, mul_one]
        linarith [abs_relu_le b (dot w x), abs_dot_le hw x]
    _ = 2 ^ n * (2 * n) := by simp

/-- The lower bound uses the second part of Lemma 3 through a symmetrised ReLU law.
The signs are independent fair signs drawn independently of the weights and bias.
`integral_cubeMeasure` normalises the sum in `sum_signs_quadratic` to an average. -/
theorem exists_mem_smallestEigenvalues {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Ω → Fin n → ℝ} {b : Ω → ℝ} (hw : Measurable w)
    (hw1 : ∀ ω i, |w ω i| ≤ 1) (hb : Measurable b) (hb1 : ∀ ω, |b ω| ≤ n) (L : ℝ)
    (hL : ∀ T, L ≤ 2 ^ n * ∫ ω, walsh (relu (b ω)) (w ω) T ^ 2 ∂P) :
    ∃ lam ∈ smallestEigenvalues (boundedReluUnits n) n, L ≤ lam := by
  set Q : Measure (Cube n × Ω) := (cubeMeasure n).prod P with hQ
  set w' : Cube n × Ω → Fin n → ℝ := fun p i => sgn (p.1 i) * w p.2 i with hw'
  set g' : Cube n × Ω → ℝ → ℝ := fun p => relu (b p.2) with hg'
  have hm : Measurable w' := by
    refine measurable_pi_iff.2 fun i => ?_
    have h1 : Measurable fun p : Cube n × Ω => sgn (p.1 i) :=
      (measurable_of_finite fun y : Cube n => sgn (y i)).comp measurable_fst
    have h2 : Measurable fun p : Cube n × Ω => w p.2 i :=
      ((measurable_pi_apply i).comp hw).comp measurable_snd
    exact h1.mul h2
  have hw'1 : ∀ p i, |w' p i| ≤ 1 := fun p i => by
    rw [hw', abs_mul, abs_sgn, one_mul]; exact hw1 _ _
  have hbd : ∀ p x, |g' p (dot (w' p) x)| ≤ 2 * n := fun p x => by
    linarith [abs_relu_le (b p.2) (dot (w' p) x), abs_dot_le (hw'1 p) x, hb1 p.2]
  have hgm : ∀ x, Measurable fun p => g' p (dot (w' p) x) := fun x =>
    measurable_relu_dot hm (hb.comp measurable_snd) x
  have hlaw : IsNeuronLaw (boundedReluUnits n) Q w' g' :=
    { prob := inferInstance
      meas := hm
      weight_le := ae_of_all _ hw'1
      unit_mem := ae_of_all _ fun p => ⟨b p.2, hb1 _, rfl⟩
      memLp := fun x => MemLp.of_bound (hgm x).aestronglyMeasurable (2 * n)
        (ae_of_all _ fun p => hbd p x) }
  refine ⟨_, ⟨_, _, Q, w', g', hlaw, rfl⟩, ?_⟩
  refine ((gramMatrix_spectrum _ Q w' g' hlaw).2.2 L).2 fun c => ?_
  rw [hlaw.quadratic_form]
  have hWi : ∀ T, Integrable (fun ω => walsh (relu (b ω)) (w ω) T ^ 2) P := fun T => by
    refine Integrable.of_bound
      ((measurable_walsh_relu hw hb T).pow_const 2).aestronglyMeasurable ((2 * n) ^ 2)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_walsh_relu_le (hw1 ω) (hb1 ω) T) 2
  have hint : Integrable (fun p => (∑ x, c x * g' p (dot (w' p) x)) ^ 2) Q := by
    refine MemLp.integrable_sq (memLp_finsetSum _ fun x _ => ?_)
    exact (hlaw.memLp x).const_mul _
  have h1 : ∫ p, (∑ x, c x * g' p (dot (w' p) x)) ^ 2 ∂Q
      = ∑ T, (∑ x, c x * chi T x) ^ 2 * ∫ ω, walsh (relu (b ω)) (w ω) T ^ 2 ∂P := by
    rw [hQ, integral_prod_symm _ hint]
    simp_rw [integral_cubeMeasure]
    simp only [hg', hw']
    simp_rw [sum_signs_quadratic, ← mul_assoc]
    simp only [inv_mul_cancel₀ (show (2 ^ n : ℝ) ≠ 0 by positivity), one_mul]
    rw [integral_finsetSum _ fun T _ => (hWi T).const_mul _]
    simp_rw [integral_const_mul]
  rw [h1, sum_sq_eq, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← div_eq_mul_inv, div_le_iff₀' (by positivity)]
  exact hL T

end ContinuousWeightReluGramSqrtLaw
