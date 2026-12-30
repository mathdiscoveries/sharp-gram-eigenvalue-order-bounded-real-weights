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
# The best smallest Gram eigenvalue of a ReLU layer on the sign cube: the definitions

The sign cube, the classes of activations, the laws of a random neuron, the population Gram matrix,
its smallest eigenvalue, the optimum over all laws, and the Walsh coefficients of one neuron. The
definitions agree word for word with those in `Challenge.lean`.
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

end

end ContinuousWeightReluGramSqrtLaw
