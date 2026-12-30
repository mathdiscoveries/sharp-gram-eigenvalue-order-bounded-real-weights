/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The best smallest Gram eigenvalue of a ReLU layer on the sign cube: the statements

A random neuron has a measurable weight vector `w` in `[-1, 1]^n` almost surely and an activation
`g` that may depend on `w`. At each sign vector the output must be measurable up to a null set
and have finite second moment. Its population Gram matrix on the sign cube has the entries
`E[g(⟨w, x⟩) g(⟨w, y⟩)]`. The theorems below
say that the largest possible smallest eigenvalue of this matrix has the exact order
`n^(-1/2) (log n)^(-2)`, with explicit constants, for ReLU units and for a larger class of
activations. The definitions come first. The proofs in this file are placeholders.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

/-! ## Sign vectors and activations -/

/-- The sign cube `X = {-1, 1}^n`. A sign vector is coded by Booleans, `true` for `1` and `false`
for `-1`; `sgn` gives the real value of a coordinate. -/
abbrev Cube (n : ℕ) : Type := Fin n → Bool

/-- The real sign of a coordinate: `sgn true = 1` and `sgn false = -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The inner product `⟨w, x⟩ = ∑ i, w i * x_i` of a real weight vector and a sign vector. -/
def dot {n : ℕ} (w : Fin n → ℝ) (x : Cube n) : ℝ := ∑ i, w i * sgn (x i)

/-- The ReLU unit with bias `b`, the function `u ↦ max 0 (u - b)`. -/
def relu (b : ℝ) : ℝ → ℝ := fun u => max 0 (u - b)

/-- The class **A** of activations: the functions `g : ℝ → ℝ` that are absolutely continuous on
every bounded interval and whose derivative agrees almost everywhere, for Lebesgue measure, with a
function `h : ℝ → ℝ` of total variation at most `1` on `ℝ`. (An absolutely continuous function is
differentiable almost everywhere, so the value `0` that `deriv` takes at the other points does not
matter.) -/
def unitClass : Set (ℝ → ℝ) :=
  {g | (∀ a b : ℝ, AbsolutelyContinuousOnInterval g a b) ∧
    ∃ h : ℝ → ℝ, eVariationOn h Set.univ ≤ 1 ∧ deriv g =ᵐ[volume] h}

/-- The ReLU units with an arbitrary real bias. -/
def reluUnits : Set (ℝ → ℝ) := {g | ∃ b : ℝ, g = relu b}

/-- The ReLU units whose bias satisfies `|b| ≤ n`. -/
def boundedReluUnits (n : ℕ) : Set (ℝ → ℝ) := {g | ∃ b : ℝ, |b| ≤ n ∧ g = relu b}

/-! ## Laws of a random neuron and their Gram matrices -/

/-- `IsNeuronLaw U P w g` says that the random pair `(w, g)`, defined on a probability space
`(Ω, P)`, is a random neuron with weights in `[-1, 1]^n` and activation in the class `U`: `w` is
measurable, almost surely every weight lies in `[-1, 1]` and `g` lies in `U`, and for each sign
vector `x` the output `g(⟨w, x⟩)` is measurable (up to a null set) with a finite second moment. The
weights and the activation may depend on each other in any way. The joint law of `(w, g)` is the law
`ν` of the text. -/
structure IsNeuronLaw (U : Set (ℝ → ℝ)) {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (w : Ω → Fin n → ℝ) (g : Ω → ℝ → ℝ) : Prop where
  /-- `P` is a probability measure. -/
  prob : IsProbabilityMeasure P
  /-- The weight vector is a random vector. -/
  meas : Measurable w
  /-- Every weight lies in `[-1, 1]`, almost surely. -/
  weight_le : ∀ᵐ ω ∂P, ∀ i, |w ω i| ≤ 1
  /-- The activation belongs to the class `U`, almost surely. -/
  unit_mem : ∀ᵐ ω ∂P, g ω ∈ U
  /-- Each output is measurable up to a null set and has finite second moment. -/
  memLp : ∀ x : Cube n, MemLp (fun ω => g ω (dot (w ω) x)) 2 P

/-- The population Gram matrix `K_ν(x, y) = E[g(⟨w, x⟩) g(⟨w, y⟩)]`, a real matrix whose rows and
columns are indexed by all `2 ^ n` sign vectors. -/
def gramMatrix {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (w : Ω → Fin n → ℝ) (g : Ω → ℝ → ℝ) : Matrix (Cube n) (Cube n) ℝ :=
  Matrix.of fun x y => ∫ ω, g ω (dot (w ω) x) * g ω (dot (w ω) y) ∂P

/-- The smallest eigenvalue `λ_min(K)`: the infimum of the real spectrum of `K`. For the Gram
matrix of a neuron law it is the least element of the spectrum, see `gramMatrix_spectrum`. -/
def minEigenvalue {n : ℕ} (K : Matrix (Cube n) (Cube n) ℝ) : ℝ := sInf (spectrum ℝ K)

/-- The numbers `λ_min(K_ν)` for laws satisfying `IsNeuronLaw U P w g`. The pair space itself can
serve as `Ω` when the coordinate maps satisfy these conditions, including measurability of the
weight projection. -/
def smallestEigenvalues (U : Set (ℝ → ℝ)) (n : ℕ) : Set ℝ :=
  {lam | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (w : Ω → Fin n → ℝ)
    (g : Ω → ℝ → ℝ), IsNeuronLaw U P w g ∧ lam = minEigenvalue (gramMatrix P w g)}

/-- The optimum `sup_ν λ_min(K_ν)` over laws satisfying `IsNeuronLaw U P w g`. The text's `B_n` is
`gramOptimum unitClass n` and its `B_n^ReLU` is `gramOptimum (boundedReluUnits n) n`. For `n ≥ 2`
and these two classes the set is bounded above and the supremum is positive, see
`gram_optimum_order`, so it is a true supremum: Lean's value for an empty or
unbounded set of reals is `0`. -/
def gramOptimum (U : Set (ℝ → ℝ)) (n : ℕ) : ℝ := sSup (smallestEigenvalues U n)

/-- The Walsh coefficient `ĝ_w(T) = 2^(-n) ∑_x g(⟨w, x⟩) ∏_{i ∈ T} x_i` of the function
`x ↦ g(⟨w, x⟩)` on the sign cube. -/
def walsh {n : ℕ} (g : ℝ → ℝ) (w : Fin n → ℝ) (T : Finset (Fin n)) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * ∑ x : Cube n, g (dot w x) * ∏ i ∈ T, sgn (x i)

/-! ## The statements -/

/-- **The main theorem.** There are absolute constants `0 < c < C` such that, for every `n ≥ 2`, the
largest smallest eigenvalue of the population Gram matrix on the sign cube lies between
`c / (√n (log n)²)` and `C / (√n (log n)²)`. This holds for each of the three classes of
activations: ReLU units with bias `|b| ≤ n`, all ReLU units, and the class **A**. The three optima
increase in this order, so the chain below bounds each of them from both sides. The set of values
for the class **A** is bounded above, and it contains the other two sets, so all three suprema are
finite. -/
theorem gram_optimum_order :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
      BddAbove (smallestEigenvalues unitClass n) ∧
      c / (√n * Real.log n ^ 2) ≤ gramOptimum (boundedReluUnits n) n ∧
      gramOptimum (boundedReluUnits n) n ≤ gramOptimum reluUnits n ∧
      gramOptimum reluUnits n ≤ gramOptimum unitClass n ∧
      gramOptimum unitClass n ≤ C / (√n * Real.log n ^ 2) := by
  sorry

/-- **Part (a), the lower bound.** For every `n ≥ 2`,
`B_n ≥ B_n^ReLU ≥ 3 · 10⁻⁸ / (√n (⌈ln n⌉ + 8)²)`. Here `⌈ln n⌉` is the ceiling as a natural
number, which is the integer ceiling because `ln n ≥ 0`. Both suprema are over sets that are bounded
above, by `gram_optimum_order`. -/
theorem gram_optimum_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    3 * 10 ^ (-8 : ℤ) / (√n * ((⌈Real.log n⌉₊ : ℝ) + 8) ^ 2)
        ≤ gramOptimum (boundedReluUnits n) n ∧
      gramOptimum (boundedReluUnits n) n ≤ gramOptimum unitClass n := by
  sorry

/-- **Part (b), the upper bound.** For every `n ≥ e^100`, `B_n ≤ 10⁸ / (√n (ln n)²)`, where `B_n` is
the supremum over laws satisfying `IsNeuronLaw unitClass P w g`. By `gram_optimum_order` this supremum
is over a set that is bounded above, so the bound holds for the Gram matrix of every such law. -/
theorem gram_optimum_upper_bound (n : ℕ) (hn : Real.exp 100 ≤ n) :
    gramOptimum unitClass n ≤ 10 ^ 8 / (√n * Real.log n ^ 2) := by
  sorry

/-- **Part (c), the bound for a single neuron.** For every `n ≥ e^100`, every weight vector
`w ∈ [-1, 1]^n` and every `g` in the class **A**, the squares of the Walsh coefficients `ĝ_w(T)`
over the sets `T` with `| |T| - n/2 | ≤ √n` add up to at most `(3/4) · 10⁸ / (√n (ln n)²)`. -/
theorem single_neuron_bound (n : ℕ) (hn : Real.exp 100 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (g : ℝ → ℝ) (hg : g ∈ unitClass) :
    ∑ T : Finset (Fin n) with |(T.card : ℝ) - n / 2| ≤ √n, walsh g w T ^ 2
      ≤ 3 / 4 * 10 ^ 8 / (√n * Real.log n ^ 2) := by
  sorry

/-- **The conjectured law and its two weaker forms.** Let `B n` be the optimum for the class **A**,
for all ReLU units, or for the ReLU units with bias `|b| ≤ n`. Then

1. `B n = n^(-1/2) (log n)^(-2 + e n)` for all `n ≥ 2`, with `e n → 0`;
2. `B n = n^(-1/2 + d n)` for all `n ≥ 2`, with `d n → 0`;
3. `√n * B n → 0`.

The first is the self-posed conjecture `B_n = n^(-1/2) (log n)^(-2 + o(1))`. -/
theorem gram_optimum_rate (U : ℕ → Set (ℝ → ℝ))
    (hU : (U = fun _ => unitClass) ∨ (U = fun _ => reluUnits) ∨ U = boundedReluUnits) :
    (∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n : ℕ, 2 ≤ n →
      gramOptimum (U n) n = (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.log n ^ (-2 + e n)) ∧
    (∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n : ℕ, 2 ≤ n →
      gramOptimum (U n) n = (n : ℝ) ^ (-(1 / 2) + d n)) ∧
    Tendsto (fun n : ℕ => √n * gramOptimum (U n) n) atTop (𝓝 0) := by
  sorry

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
  sorry

/-- **Every ReLU unit belongs to the class A.** This holds for every real bias. -/
theorem relu_mem_unitClass (b : ℝ) : relu b ∈ unitClass := by
  sorry

end

end ContinuousWeightReluGramSqrtLaw
