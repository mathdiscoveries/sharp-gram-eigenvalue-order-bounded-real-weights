# Formalization Status (`ContinuousWeightReluGramSqrtLaw`)

**Remaining barriers: 0 of 7 compared theorems. External hypotheses: 0.**

All 7 compared theorems declared in `Challenge.lean`, exported in `Solution.lean` and listed in
`comparator.json` are proved in the library, with no `sorry` and no `native_decide`.

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Status of the 7 compared theorems

`ContinuousWeightReluGramSqrtLaw/Verify.lean` prints the axioms of the 7 compared theorems and of
additional declarations listed there. Each of them depends on no axioms other than `propext`,
`Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Proof module |
|---|---|---|---|
| 1 | `gram_optimum_order` | proved | `Main` |
| 2 | `gram_optimum_lower_bound` | proved | `Main` |
| 3 | `gram_optimum_upper_bound` | proved | `Main` |
| 4 | `single_neuron_bound` | proved | `Main` |
| 5 | `gram_optimum_rate` | proved | `Main` |
| 6 | `gramMatrix_spectrum` | proved | `Basic` |
| 7 | `relu_mem_unitClass` | proved | `Basic` |

## Antecedents and scope

The seven comparisons cover four main theorems, two supporting propositions and a rate
corollary. None assumes a result from the literature. The following connections concern
the written arguments and their context.

- Yang and Salman, [arXiv:1907.10599](https://arxiv.org/abs/1907.10599), Theorem 3.2,
  diagonalize kernels on the sign cube in the Walsh basis. The paper derives the
  character test directly for the unnormalized matrix. Under invariance by coordinate
  sign changes it gives all eigenvalues, with a factor of 2^n relative to the operator
  for uniform probability.
- Nguyen and Vu, [arXiv:1301.0019](https://arxiv.org/abs/1301.0019), Theorem 1.2,
  give the concentration bound of Erdős for signed sums. Section 6 uses the same
  antichain argument for half-open intervals in the elementary comparison of order
  n^(-1/2). Their survey also describes the Fourier method of Halász.
- Shoshani and Shamir, [arXiv:2501.00817](https://arxiv.org/abs/2501.00817), Theorem 3,
  fix a set of at least two coordinates and bound the mean square Walsh coefficient
  of a halfspace through the origin under standard Gaussian weights. The single-neuron
  estimate here fixes the weights and sums squared coefficients over a window of degrees.
- Friedland and Yomdin, [arXiv:1107.0039](https://arxiv.org/abs/1107.0039), give
  the Turán–Nazarov inequality for comparison. The proof here uses interpolation.

## What is not formalized

The paper tracks eight written lemmas separately from the seven comparisons. The library
uses different intermediate arguments, including finite interpolation of activation values.
It also proves the scaling of the optimum to boxes of every positive radius in
`Scaling.lean`, outside the seven comparisons. The elementary estimate, the comparison
by inclusion with the Euclidean unit ball, the discussion of when the constants improve
the bound and the numerical checks in the paper are outside those comparisons.
The sharp Euclidean rate and the extensions to smaller dimensions are separate written
work and are not results claimed by this paper or by the compared library.
