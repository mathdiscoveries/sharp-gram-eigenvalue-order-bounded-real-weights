/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The Gram matrix of a neuron law, and ReLU units in the class A

The quadratic form of the Gram matrix is a mean square. This gives the least eigenvalue as the best
constant in a lower bound for the quadratic form. The second part shows that every ReLU unit lies in
the class **A**.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Filter
open scoped BigOperators Topology

/-! ## The quadratic form -/

section Gram

variable {U : Set (ℝ → ℝ)} {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {w : Ω → Fin n → ℝ} {g : Ω → ℝ → ℝ}

/-- The finite second moments make every entry of the Gram matrix a convergent integral. -/
theorem IsNeuronLaw.integrable_mul (h : IsNeuronLaw U P w g) (x y : Cube n) :
    Integrable (fun ω => g ω (dot (w ω) x) * g ω (dot (w ω) y)) P :=
  (h.memLp x).integrable_mul (h.memLp y)

/-- The quadratic form of `K_ν` is a mean square, which is what every bound on `λ_min` uses. -/
theorem IsNeuronLaw.quadratic_form (h : IsNeuronLaw U P w g) (c : Cube n → ℝ) :
    ∑ x, ∑ y, c x * c y * gramMatrix P w g x y
      = ∫ ω, (∑ x, c x * g ω (dot (w ω) x)) ^ 2 ∂P := by
  have h1 : ∀ x y, c x * c y * gramMatrix P w g x y
      = ∫ ω, c x * c y * (g ω (dot (w ω) x) * g ω (dot (w ω) y)) ∂P := fun x y => by
    rw [integral_const_mul]; rfl
  have h2 : ∀ x y, Integrable
      (fun ω => c x * c y * (g ω (dot (w ω) x) * g ω (dot (w ω) y))) P :=
    fun x y => (h.integrable_mul x y).const_mul _
  simp_rw [h1]
  simp_rw [← integral_finsetSum Finset.univ fun y _ => h2 _ y]
  rw [← integral_finsetSum Finset.univ fun x _ => integrable_finsetSum _ fun y _ => h2 x y]
  congr 1 with ω
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Needed for the real spectrum of `K_ν` to be its set of eigenvalues. -/
theorem gramMatrix_isHermitian (P : Measure Ω) (w : Ω → Fin n → ℝ) (g : Ω → ℝ → ℝ) :
    (gramMatrix P w g).IsHermitian := by
  ext x y
  simp [gramMatrix, mul_comm]

/-- The form in which `Matrix.PosSemidef` uses the quadratic form. -/
theorem dotProduct_mulVec_eq (K : Matrix (Cube n) (Cube n) ℝ) (c : Cube n → ℝ) :
    dotProduct (star c) (K.mulVec c) = ∑ x, ∑ y, c x * c y * K x y := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.star_apply, star_trivial]
  ring

/-- The infimum in `minEigenvalue` is attained for a symmetric matrix. -/
theorem minEigenvalue_isLeast {K : Matrix (Cube n) (Cube n) ℝ} (hK : K.IsHermitian) :
    IsLeast (spectrum ℝ K) (minEigenvalue K) := by
  have hr := hK.spectrum_real_eq_range_eigenvalues
  have hf : (spectrum ℝ K).Finite := hr ▸ Set.finite_range _
  have hn : (spectrum ℝ K).Nonempty := hr ▸ Set.range_nonempty _
  exact ⟨hn.csInf_mem hf, fun _ hx => csInf_le hf.bddBelow hx⟩

/-- The Rayleigh principle for `minEigenvalue`. -/
theorem le_minEigenvalue_iff {K : Matrix (Cube n) (Cube n) ℝ} (hK : K.IsHermitian) (lam : ℝ) :
    lam ≤ minEigenvalue K ↔
      ∀ c : Cube n → ℝ, lam * ∑ x, c x ^ 2 ≤ ∑ x, ∑ y, c x * c y * K x y := by
  have hS : (K - algebraMap ℝ _ lam).IsHermitian :=
    hK.sub (by rw [Matrix.algebraMap_eq_diagonal]; exact Matrix.isHermitian_diagonal _)
  have h1 : (K - algebraMap ℝ _ lam).PosSemidef ↔ lam ≤ minEigenvalue K := by
    rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg, ← spectrum.sub_singleton_eq]
    constructor
    · rintro ⟨-, h⟩
      have := h (Set.sub_mem_sub (minEigenvalue_isLeast hK).1 (Set.mem_singleton lam))
      simpa using this
    · refine fun h => ⟨hS, ?_⟩
      rintro _ ⟨a, ha, b, rfl, rfl⟩
      exact sub_nonneg.2 (h.trans ((minEigenvalue_isLeast hK).2 ha))
  rw [← h1, Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hS]
  refine forall_congr' fun c => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_mulVec_eq, sub_nonneg,
    Matrix.algebraMap_eq_diagonal]
  have : dotProduct (star c) ((Matrix.diagonal (algebraMap ℝ (Cube n → ℝ) lam)).mulVec c)
      = lam * ∑ x, c x ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.star_apply, star_trivial, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [this]

end Gram

/-- **The Gram matrix and its smallest eigenvalue.** For every law of a random neuron, whatever the
class `U`, the Gram matrix is symmetric and positive semidefinite, and `minEigenvalue` is its least
eigenvalue. A number `lam` is at most this eigenvalue exactly when
`lam ∑ c_x² ≤ ∑ c_x c_y K(x, y)` for all real vectors `c`. -/
theorem gramMatrix_spectrum (U : Set (ℝ → ℝ)) {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (w : Ω → Fin n → ℝ) (g : Ω → ℝ → ℝ) (h : IsNeuronLaw U P w g) :
    (gramMatrix P w g).PosSemidef ∧
      IsLeast (spectrum ℝ (gramMatrix P w g)) (minEigenvalue (gramMatrix P w g)) ∧
      ∀ lam : ℝ, lam ≤ minEigenvalue (gramMatrix P w g) ↔
        ∀ c : Cube n → ℝ,
          lam * ∑ x, c x ^ 2 ≤ ∑ x, ∑ y, c x * c y * gramMatrix P w g x y := by
  have hK := gramMatrix_isHermitian P w g
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨hK, fun c => ?_⟩, minEigenvalue_isLeast hK,
    le_minEigenvalue_iff hK⟩
  rw [dotProduct_mulVec_eq, h.quadratic_form]
  exact integral_nonneg fun ω => sq_nonneg _

/-! ## ReLU units belong to the class A -/

/-- The derivative of a ReLU unit away from its bias. -/
theorem relu_hasDerivAt {b u : ℝ} (hu : u ≠ b) :
    HasDerivAt (relu b) ((Set.Ioi b).indicator (fun _ => (1 : ℝ)) u) u := by
  rcases lt_or_gt_of_ne hu with h | h
  · rw [Set.indicator_of_notMem (by simpa using h.le)]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with v hv
    exact max_eq_left (sub_nonpos.2 (le_of_lt hv))
  · rw [Set.indicator_of_mem (by simpa using h)]
    refine ((hasDerivAt_id u).sub_const b).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with v hv
    exact max_eq_right (sub_nonneg.2 (le_of_lt hv))

/-- The step function that represents the derivative of a ReLU unit. -/
theorem eVariationOn_step_le (b : ℝ) :
    eVariationOn ((Set.Ioi b).indicator fun _ => (1 : ℝ)) Set.univ ≤ 1 := by
  have hm : Monotone ((Set.Ioi b).indicator fun _ => (1 : ℝ)) := by
    intro x y hxy
    by_cases hx : x ∈ Set.Ioi b
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_Ioi.2 (lt_of_lt_of_le hx hxy))]
    · rw [Set.indicator_of_notMem hx]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p _ => ?_
  rw [(hm.monotoneOn _).eVariationOn_eq (Set.mem_univ _) (Set.mem_univ _), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (Set.Ioi b).indicator (fun _ => (1 : ℝ)) p.2 ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) p.2
  have h2 : 0 ≤ (Set.Ioi b).indicator (fun _ => (1 : ℝ)) p.1 :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) p.1
  linarith

/-- The Lipschitz bound behind the absolute continuity of ReLU units. -/
theorem relu_lipschitz (b : ℝ) : LipschitzWith 1 (relu b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  calc |relu b x - relu b y| ≤ |(x - b) - (y - b)| := by
        simpa [relu] using abs_max_sub_max_le_max 0 (x - b) 0 (y - b)
    _ = |x - y| := by ring_nf

/-- **Every ReLU unit belongs to the class A.** This holds for every real bias. -/
theorem relu_mem_unitClass (b : ℝ) : relu b ∈ unitClass := by
  refine ⟨fun a c => (relu_lipschitz b).lipschitzOnWith.absolutelyContinuousOnInterval,
    (Set.Ioi b).indicator fun _ => 1, eVariationOn_step_le b, ?_⟩
  have : ∀ᵐ u : ℝ ∂volume, u ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [this] with u hu using (relu_hasDerivAt hu).deriv

end ContinuousWeightReluGramSqrtLaw
