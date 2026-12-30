/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Main
public import ContinuousWeightReluGramSqrtLaw.Coin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests of the definitions and witnesses for the hypotheses

For every definition there is a test that holds and one that fails. For every compared theorem with
hypotheses there is an example that meets all of them. The main example is a neuron with one input,
bias `0` and weight `1` or `-1` with probability `1/2` each. Its Gram matrix is half the identity,
and it is optimal among the laws whose activation is `relu 0`, so the optimum for this class and
`n = 1` is `1/2`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw.Sanity

open ContinuousWeightReluGramSqrtLaw
open MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

/-! ## Signs, inner products and activations -/

/-- `true` stands for the sign `1`. -/
theorem sgn_true : sgn true = 1 := rfl

/-- `false` does not stand for the sign `1`. -/
theorem sgn_false_ne : sgn false ≠ 1 := by norm_num [sgn]

/-- `2 · 1 + 3 · (-1) = -1`. -/
theorem dot_value : dot ![2, 3] ![true, false] = -1 := by
  norm_num [dot, sgn, Fin.sum_univ_two]

/-- The second coordinate counts with its sign, so the inner product is not `5`. -/
theorem dot_value_ne : dot ![2, 3] ![true, false] ≠ 5 := by
  rw [dot_value]; norm_num

/-- Above the bias `1` the unit grows with slope `1`. -/
theorem relu_value : relu 1 3 = 2 := by norm_num [relu]

/-- Below the bias the unit is `0`, not `u - b`. -/
theorem relu_value_ne : relu 1 0 ≠ -1 := by norm_num [relu]

/-- `relu 3` is a ReLU unit. -/
theorem relu_mem_reluUnits : relu 3 ∈ reluUnits := ⟨3, rfl⟩

/-- The identity takes negative values, so it is not a ReLU unit. -/
theorem id_not_mem_reluUnits : ¬ (fun u : ℝ => u) ∈ reluUnits := by
  rintro ⟨b, hb⟩
  have h := congrFun hb (-1)
  have h2 : (0 : ℝ) ≤ relu b (-1) := le_max_left _ _
  rw [← h] at h2
  norm_num at h2

/-- The bias `-1` is allowed for `n = 1`. -/
theorem relu_mem_boundedReluUnits : relu (-1) ∈ boundedReluUnits 1 := ⟨-1, by norm_num, rfl⟩

/-- The bias `2` is not allowed for `n = 1`. -/
theorem relu_not_mem_boundedReluUnits : ¬ relu 2 ∈ boundedReluUnits 1 := by
  rintro ⟨b, hb, h⟩
  have h2 : (2 : ℝ) - b ≤ relu b 2 := le_max_right _ _
  have h3 : relu 2 2 = 0 := by simp [relu]
  rw [← h, h3] at h2
  have := le_of_abs_le hb
  norm_num at this
  linarith

/-- `relu 0` lies in the class **A**. -/
theorem relu_zero_mem_unitClass : relu 0 ∈ unitClass := relu_mem_unitClass 0

/-- `2 * relu 0` is not in the class **A**: its derivative jumps by `2`. -/
theorem two_relu_not_mem_unitClass : ¬ (fun u => 2 * relu 0 u) ∈ unitClass := by
  rintro ⟨-, h, hv, hae⟩
  have hd : Dense {u : ℝ | deriv (fun u => 2 * relu 0 u) u = h u} := Measure.dense_of_ae hae
  obtain ⟨p, hp, hp'⟩ := hd.exists_mem_open isOpen_Ioi (Set.nonempty_Ioi (a := (0 : ℝ)))
  obtain ⟨q, hq, hq'⟩ := hd.exists_mem_open isOpen_Iio (Set.nonempty_Iio (a := (0 : ℝ)))
  have h1 : h p = 2 := by
    rw [← hp, ((relu_hasDerivAt (ne_of_gt hp')).const_mul 2).deriv,
      Set.indicator_of_mem hp', mul_one]
  have h2 : h q = 0 := by
    rw [← hq, ((relu_hasDerivAt (ne_of_lt hq')).const_mul 2).deriv,
      Set.indicator_of_notMem (by simpa using le_of_lt hq'), mul_zero]
  have h3 := (eVariationOn.edist_le h (Set.mem_univ p) (Set.mem_univ q)).trans hv
  rw [h1, h2, edist_dist, Real.dist_eq, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at h3
  norm_num at h3

/-- A jump is not absolutely continuous, so the unit step is not in the class **A**, although its
derivative is `0` almost everywhere. -/
theorem step_not_mem_unitClass :
    ¬ (Set.Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) ∈ unitClass := by
  rintro ⟨hac, -⟩
  have hc := (hac (-1) 1).continuousOn.continuousAt (x := 0)
    (by rw [Set.uIcc_of_le (by norm_num)]; exact Icc_mem_nhds (by norm_num) (by norm_num))
  have h1 : Tendsto ((Set.Ioi (0 : ℝ)).indicator fun _ => (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have h2 : Tendsto ((Set.Ioi (0 : ℝ)).indicator fun _ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    show (1 : ℝ) = _
    rw [Set.indicator_of_mem hu]
  exact zero_ne_one (tendsto_nhds_unique h1 h2)

/-! ## A neuron with one input and a random sign as its weight -/

/-- The weight `1` or `-1`, by the coin. -/
def coinWeight (ω : Bool) : Fin 1 → ℝ := fun _ => sgn ω

/-- The random sign with bias `0` is a neuron law, for every class that contains `relu 0`. -/
theorem coin_isNeuronLaw {U : Set (ℝ → ℝ)} (hU : relu 0 ∈ U) :
    IsNeuronLaw U coin coinWeight fun _ => relu 0 where
  prob := coin_prob
  meas := measurable_of_finite _
  weight_le := ae_of_all _ fun ω i => by cases ω <;> norm_num [coinWeight, sgn]
  unit_mem := ae_of_all _ fun _ => hU
  memLp := fun x => by
    have := coin_prob
    exact MemLp.of_discrete

/-- The constant weight `2` is outside `[-1, 1]`, so it does not give a neuron law. -/
theorem weight_two_not_isNeuronLaw :
    ¬ IsNeuronLaw unitClass (Measure.dirac ()) (fun _ _ => 2 : Unit → Fin 1 → ℝ)
      fun _ => relu 0 := by
  intro h
  have h1 := h.weight_le
  rw [ae_dirac_eq, eventually_pure] at h1
  have := h1 0
  norm_num at this

/-- The identity is not a ReLU unit, so it does not give a neuron law for the class of ReLU
units. -/
theorem id_not_isNeuronLaw :
    ¬ IsNeuronLaw reluUnits coin coinWeight fun _ u => u := by
  intro h
  have := h.prob
  obtain ⟨ω, hω⟩ := h.unit_mem.exists
  exact id_not_mem_reluUnits hω

/-- The Gram matrix of the random sign with bias `0` is half the identity. -/
theorem gramMatrix_coin :
    gramMatrix coin coinWeight (fun _ => relu 0)
      = algebraMap ℝ (Matrix (Cube 1) (Cube 1) ℝ) (1 / 2) := by
  ext x y
  have hx : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hy : y = fun _ => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have he : x = y ↔ x 0 = y 0 :=
    ⟨fun h => by rw [h], fun h => by rw [hx, hy, h]⟩
  rw [gramMatrix, Matrix.of_apply, integral_coin, Matrix.algebraMap_matrix_apply]
  simp only [he, dot, coinWeight, Fin.sum_univ_one, Algebra.algebraMap_self, RingHom.id_apply]
  cases x 0 <;> cases y 0 <;> norm_num [relu, sgn]

/-- It is not the identity. -/
theorem gramMatrix_coin_ne : gramMatrix coin coinWeight (fun _ => relu 0) ≠ 1 := by
  rw [gramMatrix_coin]
  intro h
  have := congrFun (congrFun h fun _ => true) fun _ => true
  rw [Matrix.algebraMap_matrix_apply] at this
  norm_num at this

/-! ## Smallest eigenvalues and the optimum -/

/-- The smallest eigenvalue of a multiple of the identity. -/
theorem minEigenvalue_algebraMap {n : ℕ} (a : ℝ) :
    minEigenvalue (algebraMap ℝ (Matrix (Cube n) (Cube n) ℝ) a) = a := by
  rw [minEigenvalue, spectrum.scalar_eq, csInf_singleton]

/-- The smallest eigenvalue of a diagonal matrix with the entries `1` and `3` is `1`. -/
theorem minEigenvalue_diagonal :
    minEigenvalue (Matrix.diagonal fun x : Cube 1 => if x 0 then (1 : ℝ) else 3) = 1 := by
  rw [minEigenvalue, spectrum_diagonal]
  refine IsLeast.csInf_eq ⟨⟨fun _ => true, by simp⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  split_ifs <;> norm_num

/-- It is not the other eigenvalue `3`. -/
theorem minEigenvalue_diagonal_ne :
    minEigenvalue (Matrix.diagonal fun x : Cube 1 => if x 0 then (1 : ℝ) else 3) ≠ 3 := by
  rw [minEigenvalue_diagonal]; norm_num

/-- The random sign with bias `0` gives the value `1/2`. -/
theorem half_mem_smallestEigenvalues : 1 / 2 ∈ smallestEigenvalues {relu 0} 1 :=
  ⟨Bool, inferInstance, coin, coinWeight, fun _ => relu 0, coin_isNeuronLaw rfl, by
    rw [gramMatrix_coin, minEigenvalue_algebraMap]⟩

/-- A Gram matrix has no negative eigenvalue. -/
theorem neg_one_not_mem_smallestEigenvalues (n : ℕ) :
    ¬ (-1) ∈ smallestEigenvalues unitClass n := by
  rintro ⟨Ω, _, P, w, g, h, hl⟩
  obtain ⟨-, -, h3⟩ := gramMatrix_spectrum _ P w g h
  have h4 : (0 : ℝ) ≤ minEigenvalue (gramMatrix P w g) := by
    refine (h3 0).2 fun c => ?_
    rw [h.quadratic_form, zero_mul]
    exact integral_nonneg fun ω => sq_nonneg _
  rw [← hl] at h4
  norm_num at h4

/-- For `n = 1` and the single activation `relu 0`, no law gives more than `1/2`: the outputs at
the two inputs add up to `|w|`, so the quadratic form at `(1, 1)` is at most `1`. -/
theorem smallestEigenvalues_le_half {lam : ℝ} (hl : lam ∈ smallestEigenvalues {relu 0} 1) :
    lam ≤ 1 / 2 := by
  obtain ⟨Ω, _, P, w, g, h, rfl⟩ := hl
  have := h.prob
  have h1 := ((gramMatrix_spectrum _ P w g h).2.2 _).1 le_rfl fun _ => 1
  rw [h.quadratic_form] at h1
  have h2 : ∫ ω, (∑ x : Cube 1, 1 * g ω (dot (w ω) x)) ^ 2 ∂P ≤ ∫ _, (1 : ℝ) ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const _) ?_
    filter_upwards [h.weight_le, h.unit_mem] with ω h3 h4
    rw [Set.mem_singleton_iff.1 h4]
    have h5 : ∑ x : Cube 1, 1 * relu 0 (dot (w ω) x) = |w ω 0| := by
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
      simp only [dot, relu, Fin.sum_univ_one, sgn, one_mul]
      rcases abs_cases (w ω 0) with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6] <;> simp <;> grind
    rw [h5, sq_abs, ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h3 0)
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
  have h6 : ∑ _x : Cube 1, (1 : ℝ) ^ 2 = 2 := by simp
  rw [h6] at h1
  linarith

/-- The optimum for `n = 1` and the single activation `relu 0` is `1/2`. -/
theorem gramOptimum_relu_zero : gramOptimum {relu 0} 1 = 1 / 2 :=
  IsGreatest.csSup_eq
    ⟨half_mem_smallestEigenvalues, fun _ hl => smallestEigenvalues_le_half hl⟩

/-- It is not `1`. -/
theorem gramOptimum_relu_zero_ne : gramOptimum {relu 0} 1 ≠ 1 := by
  rw [gramOptimum_relu_zero]; norm_num

/-! ## Walsh coefficients -/

/-- Only the input `(1, 1)` gives a nonzero output of `relu 0` with the weights `(1, 1)`. The output
is `2`, so the coefficient at `{0, 1}` is `2 / 4`. -/
theorem walsh_value : walsh (relu 0) (fun _ : Fin 2 => 1) Finset.univ = 1 / 2 := by
  rw [walsh, ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dot, relu, sgn, Fin.sum_univ_two, Fin.prod_univ_two,
    finTwoArrowEquiv_symm_apply]
  norm_num

/-- The sum over the cube is divided by `2 ^ n`, so the coefficient is not `2`. -/
theorem walsh_value_ne : walsh (relu 0) (fun _ : Fin 2 => 1) Finset.univ ≠ 2 := by
  rw [walsh_value]; norm_num

/-! ## Witnesses for the hypotheses of the compared theorems -/

/-- The hypothesis of `gram_optimum_lower_bound` holds for `n = 2`. -/
theorem gram_optimum_lower_bound_nonvacuous : ∃ (n : ℕ) (_ : 2 ≤ n), True := ⟨2, le_rfl, trivial⟩

/-- Some natural number is at least `e^100`. -/
theorem gram_optimum_upper_bound_nonvacuous : ∃ (n : ℕ) (_ : Real.exp 100 ≤ n), True :=
  ⟨⌈Real.exp 100⌉₊, Nat.le_ceil _, trivial⟩

/-- For such an `n`, the weights `1` and the activation `relu 0` meet the hypotheses of
`single_neuron_bound`. -/
theorem single_neuron_bound_nonvacuous :
    ∃ (n : ℕ) (_ : Real.exp 100 ≤ n) (w : Fin n → ℝ) (_ : ∀ i, |w i| ≤ 1) (g : ℝ → ℝ)
      (_ : g ∈ unitClass), True :=
  ⟨⌈Real.exp 100⌉₊, Nat.le_ceil _, fun _ => 1, fun _ => by simp, relu 0,
    relu_mem_unitClass 0, trivial⟩

/-- The class **A** is one of the three classes in `gram_optimum_rate`. -/
theorem gram_optimum_rate_nonvacuous :
    ∃ (U : ℕ → Set (ℝ → ℝ)) (_ : (U = fun _ => unitClass) ∨ (U = fun _ => reluUnits) ∨
      U = boundedReluUnits), True :=
  ⟨fun _ => unitClass, Or.inl rfl, trivial⟩

/-- The random sign with bias `0` meets the hypothesis of `gramMatrix_spectrum`. -/
theorem gramMatrix_spectrum_nonvacuous :
    ∃ (U : Set (ℝ → ℝ)) (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (w : Ω → Fin n → ℝ) (g : Ω → ℝ → ℝ) (_ : IsNeuronLaw U P w g), True :=
  ⟨unitClass, 1, Bool, inferInstance, coin, coinWeight, fun _ => relu 0,
    coin_isNeuronLaw relu_zero_mem_unitClass, trivial⟩

end

end ContinuousWeightReluGramSqrtLaw.Sanity
