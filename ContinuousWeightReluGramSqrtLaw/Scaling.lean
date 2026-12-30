/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Weights in a cube of another size

The remark at the end of the written proof. If the weights range over `[-a, a]^n` with `a > 0`, the
optimum for the class **A** is `a²` times the optimum for `[-1, 1]^n`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory
open scoped BigOperators Pointwise

variable {n : ℕ}

/-- The numbers `λ_min(K_ν)` for all laws `ν` of a random neuron with weights in `[-a, a]^n` and
activation in the class **A**. The conditions are those of `IsNeuronLaw`, with `a` in place of `1`
as the bound for the weights. -/
def smallestEigenvaluesOfSize (a : ℝ) (n : ℕ) : Set ℝ :=
  {lam | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (w : Ω → Fin n → ℝ)
    (g : Ω → ℝ → ℝ), IsProbabilityMeasure P ∧ Measurable w ∧ (∀ᵐ ω ∂P, ∀ i, |w ω i| ≤ a) ∧
      (∀ᵐ ω ∂P, g ω ∈ unitClass) ∧ (∀ x : Cube n, MemLp (fun ω => g ω (dot (w ω) x)) 2 P) ∧
      lam = minEigenvalue (gramMatrix P w g)}

/-- Absolute continuity under a change of scale. -/
theorem absolutelyContinuous_comp_mul {g : ℝ → ℝ}
    (hg : ∀ p q : ℝ, AbsolutelyContinuousOnInterval g p q) {a : ℝ} (ha : 0 < a) (p q : ℝ) :
    AbsolutelyContinuousOnInterval (fun u => g (a * u)) p q := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (absolutelyContinuousOnInterval_iff g (a * p) (a * q)).1
    (hg (a * p) (a * q)) ε hε
  refine ⟨δ / a, by positivity, fun E hE hEs => ?_⟩
  have hmem : ∀ x, x ∈ Set.uIcc p q → a * x ∈ Set.uIcc (a * p) (a * q) := fun x hx => by
    rw [Set.mem_uIcc] at hx ⊢
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 ha.le⟩
    · exact Or.inr ⟨mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 ha.le⟩
  have hioc : ∀ x y z, z ∈ Set.uIoc (a * x) (a * y) → a⁻¹ * z ∈ Set.uIoc x y := fun x y z hz => by
    rw [Set.mem_uIoc] at hz ⊢
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(lt_inv_mul_iff₀ ha).2 h1, (inv_mul_le_iff₀ ha).2 h2⟩
    · exact Or.inr ⟨(lt_inv_mul_iff₀ ha).2 h1, (inv_mul_le_iff₀ ha).2 h2⟩
  refine h (E.1, fun i => (a * (E.2 i).1, a * (E.2 i).2)) ⟨fun i hi =>
    ⟨hmem _ (hE.1 i hi).1, hmem _ (hE.1 i hi).2⟩, fun i hi j hj hij => ?_⟩ ?_
  · refine Set.disjoint_left.2 fun z hz hz' => ?_
    exact Set.disjoint_left.1 (hE.2 hi hj hij) (hioc _ _ _ hz) (hioc _ _ _ hz')
  · have h1 : ∀ x y : ℝ, dist (a * x) (a * y) = a * dist x y := fun x y => by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ha]
    simp only [h1]
    rw [← Finset.mul_sum]
    have := (lt_div_iff₀ ha).1 hEs
    linarith

theorem scale_mem_unitClass {g : ℝ → ℝ} (hg : g ∈ unitClass) {a : ℝ} (ha : 0 < a) :
    (fun u => a⁻¹ * g (a * u)) ∈ unitClass := by
  obtain ⟨hac, h, hv, hae⟩ := hg
  refine ⟨fun p q => (absolutelyContinuous_comp_mul hac ha p q).const_mul a⁻¹,
    fun u => h (a * u), ?_, ?_⟩
  · exact (eVariationOn.comp_le_of_monotoneOn h (fun u => a * u)
      (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy ha.le) (Set.mapsTo_univ _ _)).trans hv
  · have hq : QuasiMeasurePreserving (fun u : ℝ => a * u) volume volume := by
      refine ⟨measurable_const_mul a, ?_⟩
      rw [Real.map_volume_mul_left ha.ne']
      exact Measure.smul_absolutelyContinuous
    filter_upwards [hq.ae hae] with u hu
    have h1 : deriv (fun u => a⁻¹ * g (a * u)) u = a⁻¹ * (a * deriv g (a * u)) := by
      rw [deriv_const_mul_field, deriv_comp_mul_left a g u, smul_eq_mul]
    rw [h1, inv_mul_cancel_left₀ ha.ne']
    exact hu

theorem minEigenvalue_smul {a : ℝ} (ha : 0 ≤ a) (K : Matrix (Cube n) (Cube n) ℝ) :
    minEigenvalue (a • K) = a * minEigenvalue K := by
  rcases ha.eq_or_lt with rfl | ha
  · have h1 : spectrum ℝ (0 : Matrix (Cube n) (Cube n) ℝ) = {0} := spectrum.zero_eq
    rw [zero_smul, zero_mul, minEigenvalue, h1, csInf_singleton]
  · have h1 : spectrum ℝ (a • K) = a • spectrum ℝ K := by
      have := spectrum.unit_smul_eq_smul K (Units.mk0 a ha.ne')
      simpa using this
    rw [minEigenvalue, h1, Real.sInf_smul_of_nonneg ha.le, smul_eq_mul, minEigenvalue]

theorem dot_smul (a : ℝ) (w : Fin n → ℝ) (x : Cube n) : dot (fun i => a * w i) x = a * dot w x := by
  rw [dot, dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem smallestEigenvaluesOfSize_eq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    smallestEigenvaluesOfSize a n = a ^ 2 • smallestEigenvalues unitClass n := by
  ext lam
  constructor
  · rintro ⟨Ω, _, P, w, g, hp, hw, hw1, hg, hm, rfl⟩
    set w' : Ω → Fin n → ℝ := fun ω i => a⁻¹ * w ω i with hw'
    set g' : Ω → ℝ → ℝ := fun ω u => a⁻¹ * g ω (a * u) with hg'
    have h1 : ∀ ω x, g' ω (dot (w' ω) x) = a⁻¹ * g ω (dot (w ω) x) := fun ω x => by
      simp only [hg', hw']
      rw [dot_smul, mul_inv_cancel_left₀ ha.ne']
    have h2 : IsNeuronLaw unitClass P w' g' := by
      refine ⟨hp, measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp hw).const_mul _,
        ?_, ?_, fun x => ?_⟩
      · filter_upwards [hw1] with ω h i
        rw [abs_mul, abs_of_pos (inv_pos.2 ha), inv_mul_le_iff₀ ha, mul_one]
        exact h i
      · filter_upwards [hg] with ω h using scale_mem_unitClass h ha
      · simp_rw [h1]; exact (hm x).const_mul _
    refine Set.mem_smul_set.2 ⟨_, ⟨Ω, _, P, w', g', h2, rfl⟩, ?_⟩
    rw [smul_eq_mul, ← minEigenvalue_smul (sq_nonneg a)]
    congr 1
    ext x y
    simp only [gramMatrix, Matrix.smul_apply, Matrix.of_apply, h1, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    field_simp
  · intro hlam
    obtain ⟨_, ⟨Ω, _, P, w, g, h, rfl⟩, rfl⟩ := Set.mem_smul_set.1 hlam
    set w' : Ω → Fin n → ℝ := fun ω i => a * w ω i with hw'
    set g' : Ω → ℝ → ℝ := fun ω u => a * g ω (a⁻¹ * u) with hg'
    have h1 : ∀ ω x, g' ω (dot (w' ω) x) = a * g ω (dot (w ω) x) := fun ω x => by
      simp only [hg', hw']
      rw [dot_smul, inv_mul_cancel_left₀ ha.ne']
    refine ⟨Ω, _, P, w', g', h.prob,
      measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp h.meas).const_mul _,
      ?_, ?_, fun x => ?_, ?_⟩
    · filter_upwards [h.weight_le] with ω h i
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (h i)
    · filter_upwards [h.unit_mem] with ω h
      have := scale_mem_unitClass h (inv_pos.2 ha)
      rwa [inv_inv] at this
    · simp_rw [h1]; exact (h.memLp x).const_mul _
    · rw [smul_eq_mul, ← minEigenvalue_smul (sq_nonneg a)]
      congr 1
      ext x y
      simp only [gramMatrix, Matrix.smul_apply, Matrix.of_apply, h1, smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      ring

/-- For `a = 1` the set is the one of the main theorem. -/
theorem smallestEigenvaluesOfSize_one (n : ℕ) :
    smallestEigenvaluesOfSize 1 n = smallestEigenvalues unitClass n := by
  rw [smallestEigenvaluesOfSize_eq one_pos, one_pow, one_smul]

/-- **The scaling remark.** For weights in `[-a, a]^n` with `a > 0`, the supremum of the smallest
eigenvalues over all laws with activation in the class **A** is `a²` times the optimum
`gramOptimum unitClass n` for weights in `[-1, 1]^n`. -/
theorem sSup_smallestEigenvaluesOfSize {a : ℝ} (ha : 0 < a) (n : ℕ) :
    sSup (smallestEigenvaluesOfSize a n) = a ^ 2 * gramOptimum unitClass n := by
  rw [smallestEigenvaluesOfSize_eq ha, Real.sSup_smul_of_nonneg (sq_nonneg a), smul_eq_mul,
    gramOptimum]

end ContinuousWeightReluGramSqrtLaw
