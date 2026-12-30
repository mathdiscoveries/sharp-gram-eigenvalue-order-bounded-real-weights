/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The fair coin

The uniform probability measure on `Bool`. It supplies the random sign of a weight.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory

noncomputable section

/-- The fair coin. -/
def coin : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

/-- The coin gives every function its plain average. -/
theorem integral_coin (f : Bool → ℝ) : ∫ ω, f ω ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure .of_finite .of_finite,
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The coin is a probability measure. -/
theorem coin_prob : IsProbabilityMeasure coin := by
  refine ⟨?_⟩
  rw [coin, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

end

end ContinuousWeightReluGramSqrtLaw
