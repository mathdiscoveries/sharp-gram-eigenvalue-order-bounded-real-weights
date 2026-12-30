# Sharp Gram eigenvalue order for bounded real weights (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Feed all sign vectors of length $n$ to a random ReLU layer with weights in $[-1,1]$ and form the
Gram matrix, whose entries are the average products of neuron outputs. How large can its smallest
eigenvalue be over all laws of the weights and the bias? This package proves that the answer has the
exact order $n^{-1/2} (\log n)^{-2}$.

More exactly, let $\nu$ be a joint law of a measurable weight vector $w$ and an activation $g$.
Require $w \in [-1,1]^n$ almost surely and each output $g(\langle w, x \rangle)$ to be measurable
up to a null set with a finite second moment. Put

$$K_\nu(x,y) = \mathbb{E}\,[g(\langle w,x\rangle)\, g(\langle w,y\rangle)], \qquad x, y \in \{-1,1\}^n .$$

Let $B_n$ be the supremum of $\lambda_{\min}(K_\nu)$ over such laws with $g$ in the class **A**
almost surely. This class
consists of the functions $g : \mathbb{R} \to \mathbb{R}$ that are absolutely continuous on every bounded
interval and whose derivative agrees almost everywhere with a function of total variation at most $1$.
It contains every ReLU unit $u \mapsto \max(0, u - b)$.

The companion paper is *Sharp Gram eigenvalue order for bounded real weights*. Its four main theorems, two supporting propositions and one rate corollary are the seven statements compared here.

The theorems `gram_optimum_lower_bound`, `gram_optimum_upper_bound` and `single_neuron_bound` formalize Theorems 4, 6 and 5 of the companion paper, respectively. These are parts (a), (b) and (c) of `sources/target.md`.

## Compared theorems

Lean proves all **7 of 7** compared theorems, with no cited result as a hypothesis. They are stated in
`Challenge.lean`, exported in `Solution.lean` and listed in `comparator.json`. The proofs contain no
`sorry` and no `native_decide`, and they use only the axioms `propext`, `Classical.choice` and
`Quot.sound`. The namespace is `ContinuousWeightReluGramSqrtLaw`.

1. `gram_optimum_order`: there are constants $0 < c < C$ with
   $c / (\sqrt n (\log n)^2) \le B_n \le C / (\sqrt n (\log n)^2)$ for every $n \ge 2$. The same two bounds
   hold for the optimum over all ReLU units and for the optimum over the ReLU units with $|b| \le n$. For
   $n \ge 2$ the set of values $\lambda_{\min}(K_\nu)$ for the class **A** is bounded above.
2. `gram_optimum_lower_bound`: for every $n \ge 2$, the optimum over the ReLU units with $|b| \le n$ is at
   least $3 \cdot 10^{-8} / (\sqrt n (\lceil \log n \rceil + 8)^2)$, and it is at most $B_n$.
3. `gram_optimum_upper_bound`: for every $n \ge e^{100}$, $B_n \le 10^8 / (\sqrt n (\log n)^2)$.
4. `single_neuron_bound`: for every $n \ge e^{100}$, every $w \in [-1,1]^n$ and every $g$ in the class
   **A**, the squares of the Walsh coefficients of $x \mapsto g(\langle w, x\rangle)$ over the sets $T$ with
   $\big| |T| - n/2 \big| \le \sqrt n$ add up to at most $\tfrac34 \cdot 10^8 / (\sqrt n (\log n)^2)$.
5. `gram_optimum_rate`: for each of the three optima, written $B_n$ here,
   $B_n = n^{-1/2} (\log n)^{-2 + e_n}$ and $B_n = n^{-1/2 + d_n}$ for every $n \ge 2$, with $e_n \to 0$ and
   $d_n \to 0$, and $\sqrt n\, B_n \to 0$.
6. `gramMatrix_spectrum`: for every such law, with activation in any class, $K_\nu$ is symmetric and
   positive semidefinite, and the number used as $\lambda_{\min}$ is its least eigenvalue. A real number is at
   most $\lambda_{\min}(K_\nu)$ exactly when it satisfies the Rayleigh inequality for every real vector.
7. `relu_mem_unitClass`: every ReLU unit with a real bias belongs to the class **A**.

The two constants in items 2 and 3 are far apart. The package does not state that
$\sqrt n (\log n)^2 B_n$ converges. The result is about the population Gram matrix on the whole cube, not
about a finite sample of neurons.

The library also proves that for weights in $[-a,a]^n$ with $a > 0$ the optimum for the class **A** is
$a^2 B_n$ (`sSup_smallestEigenvaluesOfSize`). This theorem is not a compared one.

## The proof in short

- **Fourier variables.** The Walsh coefficient of a ReLU unit at a set $T$ with at least two elements is a
  Fourier integral of $t^{-2} \prod_{i \in T} \sin(w_i t) \prod_{i \notin T} \cos(w_i t)$ in the bias.
- **Lower bound.** Weights with small variance whose cosine transform is tiny from a frequency of order
  $\log n$ on, and a bias with two independent smooth parts, give all characters of degree at least $2$ a
  large enough share. A second, affine unit takes care of the degrees $0$ and $1$.
- **Upper bound.** For $n \ge e^{100}$ and fixed nonzero $w \in [-1,1]^n$, the proof splits the
  positive frequencies into four ranges. It treats $0 < t \le 1/4$ separately. Above $1/4$, it uses a
  generating function where the empirical cosine transform satisfies $|\psi(2t)| > 8\sqrt{(\log n)/n}$.
  Two double integrals bound the remaining contributions, split at $t = (\log n)^2$. Lagrange
  interpolation bounds the measure of sets where the transform is small, and near-recurrences
  control contributions far from the diagonal.

`sources/lean-proof.md` goes through the written proof step by step. For each lemma it names the Lean
theorem that proves it or the one that replaces it.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the statements with placeholder proofs, the
  export of the proofs, and the comparator configuration.
- `ContinuousWeightReluGramSqrtLaw/Defs.lean`: the definitions, identical to those in `Challenge.lean`.
- `Basic.lean` (in the same folder, like all files below): the Gram matrix and its smallest eigenvalue;
  ReLU units lie in the class **A**.
- `Walsh.lean`: Walsh characters, and the symmetrised law.
- `Reduction.lean`: reduction from the class **A** to ReLU units.
- `Fejer.lean`, `Fourier.lean`: Fourier inversion, Fejér densities, and the Fourier formula.
- `WeightLaw.lean`, `Filter.lean`, `Lower.lean`, `LowerLaw.lean`: the lower bound.
- `Spread.lean`, `Interp.lean`, `SmallValues.lean`: the cosine transform of the weights and the measure of
  the set where it is small.
- `Kernel.lean`, `Window.lean`, `Near.lean`, `Occupation.lean`, `MainSet.lean`, `Single.lean`: the bound for
  one neuron.
- `Optimum.lean`, `Rate.lean`, `Scaling.lean`: the optimum over all laws, the limit forms, and weights in a
  cube of another size.
- `Main.lean`: compared theorems 1 to 5. Theorems 6 and 7 are in `Basic.lean`.
- `Coin.lean`: the fair coin, a probability measure used in the proof of the lower bound and in the
  tests.
- `Sanity.lean`: tests of the definitions, and examples that meet the hypotheses of the compared
  theorems.
- `Verify.lean`: prints the axioms of the 7 compared theorems and of the other public theorems.

## Prior Work and Antecedents

The question is self-posed. The following works study related quantities. The search log is
`sources/litsearch.md`.

- Zhao Song, *Tight Worst-Case Bounds for the Smallest Eigenvalue of ReLU NTK Gram Matrices*,
  [arXiv:2608.03368](https://arxiv.org/abs/2608.03368).
- Luca Becchetti, Matteo Russo, and Ruben Skorupinski, *Dimension-Free Rank Lifting from Random
  Hyperplane Arrangements*, [arXiv:2609.39855](https://arxiv.org/abs/2609.39855).
- Quynh Nguyen, Marco Mondelli, and Guido Montúfar, *Tight Bounds on the Smallest Eigenvalue of the
  Neural Tangent Kernel for Deep ReLU Networks*, [arXiv:2012.11654](https://arxiv.org/abs/2012.11654).
- Kedar Karhadkar, Michael Murray, and Guido Montúfar, *Bounds for the smallest eigenvalue of the
  NTK for arbitrary spherical data of arbitrary dimension*, [arXiv:2405.14630](https://arxiv.org/abs/2405.14630).
- Xuan Fang and Tianyu Wang, *A Two-regime Khintchine Inequality and an Improved Bound on the
  Degree-1 Fourier Weight for Linear Threshold Functions*, [arXiv:2608.27908](https://arxiv.org/abs/2608.27908).
  Their Theorem 4 bounds the sum of the squared coefficients over degrees zero and one combined.
- Nathan Keller and Ohad Klein, *Biased halfspaces, noise sensitivity, and local Chernoff
  inequalities*, [arXiv:1710.07429](https://arxiv.org/abs/1710.07429).
- R. Ryan Williams, *Limits on representing Boolean functions by linear combinations of simple
  functions: thresholds, ReLUs, and low-degree polynomials*, [arXiv:1802.09121](https://arxiv.org/abs/1802.09121).
- Anirbit Mukherjee and Amitabh Basu, *Lower bounds over Boolean inputs for deep neural networks
  with ReLU gates*, [arXiv:1711.03073](https://arxiv.org/abs/1711.03073).
- Gilad Yehudai and Ohad Shamir, *On the Power and Limitations of Random Features for Understanding
  Neural Networks*, [arXiv:1904.00687](https://arxiv.org/abs/1904.00687).
- Song Mei, Theodor Misiakiewicz, and Andrea Montanari, *Generalization error of random features and
  kernel methods: hypercontractivity and kernel matrix concentration*, [arXiv:2101.10588](https://arxiv.org/abs/2101.10588).
- Itamar Shoshani and Ohad Shamir, *Hardness of Learning Fixed Parities with Neural Networks*,
  [arXiv:2501.00817](https://arxiv.org/abs/2501.00817). Theorem 3 bounds the mean square Walsh coefficient of a halfspace through the origin for a fixed set of at least two coordinates under standard Gaussian weights.
- Hongru Yang, Ziyu Jiang, Ruizhe Zhang, Yingbin Liang, and Zhangyang Wang, *Neural Networks with Sparse Activation Induced by Large Bias: Tighter Analysis with Bias-Generalized NTK*,
  [arXiv:2301.00327](https://arxiv.org/abs/2301.00327).
- Arkaprabha Ganguli and Emil Constantinescu, *A Function-Space Dichotomy for Compositional Learning: Exponential Sub-Optimality of the Neural Tangent Kernel*,
  [arXiv:2607.06382](https://arxiv.org/abs/2607.06382). Proposition 10 reports a sample lower bound for learning a fixed-degree parity with the neural tangent kernel. Its Step G2 bounds worst-case risk over a ball. Substituting the norm of one parity as the radius does not by itself bound the risk at that parity.
- Daniel Hsu, Clayton Sanford, Rocco A. Servedio, and Emmanouil V. Vlatakis-Gkaragkounis, *On the Approximation Power of Two-Layer Networks of Random ReLUs*,
  [arXiv:2102.02336](https://arxiv.org/abs/2102.02336).
- Greg Yang and Hadi Salman, *A Fine-Grained Spectral Perspective on Neural Networks*,
  [arXiv:1907.10599](https://arxiv.org/abs/1907.10599). Theorem 3.2 diagonalizes neural kernels on the sign cube by the parity functions. The second part of Lemma 3 in `sources/proof.md` adapts it to Gram matrices of laws invariant under coordinate sign changes. Lean replaces that step by `sum_signs_quadratic` and `exists_mem_smallestEigenvalues` and does not state that the parity functions are eigenvectors.
- Abhishek Panigrahi, Abhishek Shetty, and Navin Goyal, *Effect of Activation Functions on the Training of Overparametrized Neural Nets*,
  [arXiv:1908.05660](https://arxiv.org/abs/1908.05660).
- Francis Bach, *On the Equivalence between Kernel Quadrature Rules and Random Feature Expansions*,
  [arXiv:1502.06800](https://arxiv.org/abs/1502.06800).
- Hoi H. Nguyen and Van H. Vu, *Small Ball Probability, Inverse Theorems, and Applications*,
  [arXiv:1301.0019](https://arxiv.org/abs/1301.0019). Theorem 1.2 is the bound of Erdős for signed sums. Section 6 of the companion paper adapts its antichain argument to half-open intervals in an elementary comparison of order $n^{-1/2}$, which Lean does not prove.
- Paul Erdős, *On a lemma of Littlewood and Offord*, Bulletin of the American Mathematical Society 51 (1945),
  898-902, [doi:10.1090/S0002-9904-1945-08454-7](https://doi.org/10.1090/S0002-9904-1945-08454-7). The companion paper uses its bound as quoted in Nguyen and Vu, Theorem 1.2. The original was not read.
- Omer Friedland and Yosef Yomdin, *An observation on the Turán-Nazarov inequality*,
  [arXiv:1107.0039](https://arxiv.org/abs/1107.0039).

## Verification

```sh
lake build ContinuousWeightReluGramSqrtLaw Solution
lake env lean ContinuousWeightReluGramSqrtLaw/Verify.lean
```

Companion archive page: https://mathdiscoveries.org/results/sharp-gram-eigenvalue-order-bounded-real-weights

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
