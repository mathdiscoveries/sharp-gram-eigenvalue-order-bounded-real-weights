# The Lean proof beside the written proof

This file goes through `sources/proof.md` from start to end and names, for each lemma and each
separate argument, the Lean theorem that proves it, or the one that replaces it where the Lean proof
takes another route. Every Lean name is in the namespace `ContinuousWeightReluGramSqrtLaw`.

*Proved* means that the theorem states the step. *Replaced* means that Lean proves something weaker or
different that is enough for the claims, and the last column says what.

## Names

| Text | Lean |
|---|---|
| `χ_T(x)`, `P_T(t)`, `t^{-2} P_T(t)` | `chi T x`, `trigProd w T t`, `kern w T t` |
| `H_{T,w}(b)` | `walsh (relu b) w T` |
| `e^{iθ}` | `expI θ` |
| `(1-\|v\|/a)_+` and the density `h` with parameter `a` | `tri a v`, `fejer a` |
| `ψ(u)`, `D(v)`, `σ²` of Section 4 | `psi w u`, `dev w v`, `meanSq w` |
| `𝒯`, the sets with `\| \|T\| - n/2 \| ≤ √n` | `window n` |
| the multiplier `m` | `mult n T` |
| `G` | `mainSet w` |
| `S(G')` | In `energy w G'`, the factor multiplying `t^{-2}s^{-2}` is `exp(−nD(t−s)/4)`. For `n > 0`, `abs_sum_mult_le` bounds the absolute kernel for Lean’s multiplier by `exp(1/32)` times this exponential. `sum_window_le` includes that constant separately. |

## Where the Lean proof takes another route

**Reduction to ReLU units (Lemma 2).** The text writes `g'` as an integral against a signed measure.
Lean uses only the finitely many values `⟨w, x⟩`. On them `g` equals an affine function plus a finite
combination of ReLU units. The coefficients are differences of mean slopes of `g`, and their absolute
values add up to at most `1`.

**The law of the weights (Lemma 4).** The text multiplies the density of a sum of `r` uniform variables
by a fourth power of `sin(Aw)/(Aw)`. Lean takes, for a real `r ≥ 9`, the density proportional to
`exp(-2 r w²) (sin(r w)/(r w))⁴` on `[-1,1]`. No log-concavity is needed. The constants are other ones:
second moment at most `16/r²`, and `|ψ(u)| ≤ 4 e^{-r}` for `|u| ≥ 8 r`.

**The law of the neuron (Section 3).** In the first half of the mixture the text takes one weight `±1`
and bias `0`. Lean takes all weights equal to `1` and the bias `-n`, so that the unit is `u + n` on the
cube. In both branches Lean multiplies the weights by independent fair signs drawn independently
of the original weights and bias. The band has `τ = 4 r` and the first part of the bias has the
parameter `a = r / (4 √n)`, with `r = ⌈ln n⌉ + 8` as in the text. After mixing, the lower bound on
`2^n E ĝ_w(T)²` for degrees at least `2` is `1 / (2560000 π²)` times `r^{-2} n^{-1/2}`, which is at
least `3 · 10^{-8} r^{-2} n^{-1/2}`.

**The multiplier (Lemma 8).** The text uses `(sin(x/2)/(x/2))²` with `x = (d - n/2)/√n`. Lean uses
`(1 + cos(x/2))/2`. It is nonnegative and at least `15/16` for `|x| ≤ 1`, and the constant in the kernel
bound is `e^{1/32}` in place of `e^{1/8}`.

**The part off `G` (Section 5.1).** In place of Minkowski's inequality, Lean writes the sum of the squared
integrals as a double integral and bounds the kernel. In place of Hoeffding's inequality it uses the
exponential generating function of the degrees and the elementary bound
`cosh x + y sinh x ≤ exp(x y + 2 x²)` for `|x|, |y| ≤ 1`. The threshold is `8 √(ℓ/n)` in place of
`4 √(ℓ/n)`.

**The case distinction in Section 5.2.** The text treats `σ < n^{-1/20}` first and cuts the rest at
`M = n^{1/10}`. Lean cuts at `M = ℓ²` for every `σ > 0`. The text needs its first case so that the
near-recurrences below `1` lie in `[0, 1/8]`. Lean only uses that two of them in the same cell
`[j v_0, (j+1) v_0)` differ by less than `1`.

**Constants.** `Q` is at most `(28/3) σ³`, as in the text, and also at most `14521248 ℓ^{-3}`. For `ℓ ≥ 100`
and a nonzero weight vector in `[-1,1]^n`, Lean bounds `energy` by `207000000 / (√n ℓ²) + 32 e^{-4ℓ}`
on the part of `mainSet w` up to `ℓ²` and by `43 / (√n ℓ²)` on the rest. The kernel estimate
introduces the factor `e^{1/32}` separately. This gives the constant `(3/4) · 10^8` of the claim.

## Section 1

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| Lemma 1, continuity and `H_T(b) = 0` for `\|b\| ≥ n` | proved | `continuous_walsh_relu`; `walsh_relu_eq_zero` for `\|T\| ≥ 2`, from `walsh_relu_of_ge` and `walsh_relu_of_le` |
| Lemma 1, `t^{-2} P_T(t)` bounded and integrable | proved | `abs_kern_le` and `integrable_kern`, for `\|T\| ≥ 2` |
| Lemma 1, the transform of `p` | proved | `sum_chi_mul_expI` |
| Lemma 1, the transform of `H_T` | proved | `integral_walsh_relu_mul_expI`, for `t ≠ 0`, by integration on `[-n, n]` in place of distributions |
| Lemma 1, the formula | proved | `walsh_relu_fourier`, by `fourier_inversion` |
| Lemma 2, the representation of `g` | replaced | `interpolation`: at the points of a finite increasing sequence `g` is an affine function plus a combination of ReLU units. `sum_abs_slope_le`: the absolute values of the coefficients add up to at most `1` |
| Lemma 2, no Walsh coefficients of degree at least `2` for affine functions | proved | `walsh_affine` |
| Lemma 2, the inequality for the squares | replaced | `sum_walsh_sq_le`: a bound for `∑_{T ∈ F} H_{T,w}(b)²` that holds for every real `b` also holds for `∑_{T ∈ F} ĝ_w(T)²`, if every set in `F` has at least two elements. This is the only way in which the text uses Lemma 2 |
| Lemma 3, first part, for one set `T` | proved | `IsNeuronLaw.minEigenvalue_le` |
| Lemma 3, first part, for a family `F` | replaced | `IsNeuronLaw.card_mul_minEigenvalue_le`: if `∑_{T ∈ F} ĝ_w(T)² ≤ B` holds almost surely, then `\|F\| λ_min(K_ν) ≤ 2^n B`. The text has the sum of the means `E ĝ_w(T)²` in place of `B` |
| Lemma 3, second part | replaced | Given measurable weights in `[-1,1]^n` and a measurable bias in `[-n,n]` on a probability space, both bounds holding everywhere, fix a common lower bound `L` for `2^n E ĝ_w(T)²` over all `T` for these ReLU units. Then `exists_mem_smallestEigenvalues` gives a ReLU law with `\|b\| ≤ n` and smallest eigenvalue at least `L`. The proof draws independent fair signs independently of the weights and bias. It uses `integral_cubeMeasure` to normalise the sum in `sum_signs_quadratic` by `2^{-n}`. The theorem does not state that the characters are eigenvectors. |

## Section 2

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| Lemma 4 (i) and (ii) | replaced | `exists_weight_law`, with the density and the constants given above |
| The density `W`, log-concavity, the claim `W(1/A) ≥ W(0)/2` | replaced | not needed for the other density. `le_integral_pre` is the lower bound for its normalising constant |
| The moment bound | replaced | `integral_sq_mul_pre_le` |
| The transform of the product | replaced | `norm_transform_gau` for the Gaussian factor and `norm_transform_mul_sinc_le` for each of the four factors `sin(rw)/(rw)` |

## Section 3

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| The transforms of `h` and `φ_0` | proved | `integral_fejer_mul_expI`, and `integral_fejer` for total mass `1` |
| The law `ν`, all biases at most `n` | replaced | `exists_lower_of_law`, with the mixture described above; `walsh_cutBias` shows that replacing a bias above `n` in absolute value by `n` does not change the coefficients of degree at least `2` |
| Degrees `0` and `1` | replaced | `one_le_walsh_affine_part`: the squared coefficient in the first half is at least `1` |
| (3.1) | proved | `sq_norm_integral_le`, the Cauchy–Schwarz step |
| (3.2) | proved | `integral_filtered` |
| The average over `b_0` | proved | `integral_fejer_sq` and `quadratic_le_integral_walsh_sq` |
| The average over `w` and `Φ_d ≥ 1/4` | replaced | For `n ≥ 2` and iid weights in `[-1,1]` with cosine transform `ψ`, `expectation_trigProd_ge` gives `2^n E[P_T(t)P_T(s)] ≥ 1/4` for every `T` if `ψ(t−s) ≥ 1−1/(2n)` and `\|ψ(t+s)\| ≤ 1/(4n)`. The proof factors the expectation over coordinates without stating the identity for `Φ_d`. |
| The restriction to `[1.5τ, 2.5τ]²` | replaced | For `0 < a ≤ τ/2` and each `t ∈ [1.5τ, 2.5τ]`, `integral_tri_ge` bounds the inner integral of the triangle function below by `a/2`. Integrating in `t` gives the lower bound `τ a / 2` used in `integral_band_ge`. The text uses `(2/3) τ a` for `0 < a ≤ τ`. |
| The bound for degrees at least `2` | replaced | Let `n ≥ 2`, `0 < a ≤ τ/2` and take iid weights in `[-1,1]` with cosine transform `ψ` satisfying `ψ(v) ≥ 1−1/(2n)` for `\|v\| ≤ a` and `\|ψ(u)\| ≤ 1/(4n)` for `\|u\| ≥ 2τ`. Take `b` to be the sum of two independent variables with Fejér densities of parameters `a` and `τ`, drawn independently of the weights. Then `integral_walsh_sq_ge` gives `2^n E H_T(b)² ≥ a/(5000 π² τ³)` before mixing. |
| Part (a) | proved | `exists_lower`, then `gram_optimum_lower_bound` |
| Remark at the end | not formalized | a comment on the method; it states no step of the proof |

## Section 4

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| `D(v) = 1 - ψ(2v)` | proved | `dev_eq` |
| Lemma 5 (i) | replaced | `dev_sub_le`: `D(v_1 - v_2) ≤ 2 D(v_1) + 2 D(v_2)`; `dev_neg`: `D` is even; `dev_nat_mul_le`: `D(j v) ≤ j² D(v)` for natural `j`. The subadditivity of `√D` itself is not stated |
| Lemma 5 (ii) | proved | `meanSq_mul_sq_le_dev` |
| Lemma 5 (iii) | proved | `sq_psi_sub_le`, with both sides squared |
| Lemma 6 | replaced | `lintegral_exp_dev_le`: the bound `4 √π κ` in place of `2 √π κ` for closed intervals of length `1`. The proof compares `D` with a parabola around its minimiser on the interval |
| Lemma 7, the points `u_j` | replaced | `exists_separated`: a compact set of measure more than `k s` contains `k + 1` points with successive distances at least `s` |
| Lemma 7, interpolation at `0` | replaced | For the empirical transform `ψ` of weights in `[-1,1]^n` and `N+1` strictly increasing positive nodes, `interpolation_error` bounds the absolute error by the product of the nodes divided by `(N+1)!`. It uses `exists_iteratedDeriv_eq_zero` and a global derivative bound supplied here by `abs_iteratedDeriv_psi_le`. |
| Lemma 7, the sum of the `\|L_j(0)\|` | proved | inside `volume_small_psi_le`, by `prod_erase_abs_sub` and `sum_inv_factorials` |
| Lemma 7, the first bound | replaced | `volume_small_psi_le`: for `R ≥ 1` the bound `2 e R (2η)^{1/N}` for every `N ≥ 6 R` and `0 < η ≤ 1/2`, in place of `N = ⌈2eR⌉` and `η ≤ 1` |
| Lemma 7, the consequence | replaced | For `n > 0`, `w ∈ [-1,1]^n`, `ℓ ≥ 3` and `r ≥ 1/2`, `volume_small_psi_two_le` shows that the set of `t ∈ [0, r]` with `\|ψ(2t)\| ≤ e^{-ℓ/3}` has measure at most `7 r e^{-ℓ/(42 r)}`. Changing variables to `u = 2t` and `R = 2r` gives the measure bound `7 R e^{-ℓ/(21 R)}` in place of `4 e R e^{-ℓ/(20 R)}` |
| Lemma 8, the multiplier | replaced | `mult_nonneg` and `le_mult`, for the multiplier given above |
| Lemma 8, the estimate for one coordinate | proved | `sq_norm_factor_le` |
| Lemma 8, the kernel | replaced | `abs_sum_mult_le`, with the constant `e^{1/32}`; `sum_expI_mul_trigProd` is the product formula |
| (4.1) | replaced | `lintegral_exp_dev_le`; the constant `e^{1/32}` is added in `sum_window_le` |

## Section 5

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| Every `T ∈ 𝒯` has at least two elements | proved | `two_le_card_of_mem_window` |
| `\|𝒯\| ≥ (3/4) 2^n` | proved | `card_window_ge`, from the variance `sum_sq_card_sub` |
| (b) follows from (c) | proved | `gramOptimum_le_of_exp_le` |
| (c) follows from (5.1) | proved | `sum_window_walsh_le`, by `sum_walsh_sq_le` |
| (5.2) | proved | `inv_le_of_psi_le`, by `dev_le_meanSq` |
| (5.3) | replaced | `abs_walsh_relu_le_integral` bounds `\|H_T(b)\|` by `1/π` times the norm of the complex integral over `t > 0`. Applied with `M = ℓ²`, `sq_walsh_relu_le` bounds the square by `1/π²` times a sum of squared integral norms over four ranges, with weight `2` for the part of `mainSet w` up to `ℓ²` and `6` for the other three |
| Section 5.1, `t ≤ 1/4` | replaced | `norm_integral_low_le` for one set and `sum_low_le` for the window: at most `16 e^{-n/4}` |
| Section 5.1, `t > 1/4` off `G` | replaced | `sum_window_trigProd_sq_le`: the squares `P_T(t)²` over the window add up to at most `e^{-5ℓ}`. `sum_off_le`: this range contributes at most `16 e^{-5ℓ}` |
| (5.4) | replaced | For measurable `G' ⊆ (1/4,∞)` and `n > 0`, `sum_window_le` bounds the sum of squared integral norms over the window by `(16/15) exp(1/32)` times `energy w G'` |
| (5.5) | replaced | `energy_crude_le`: `3 M'^{-2}` times the bound of `lintegral_exp_dev_le`, in place of `15 κ M'^{-2}` |
| Case `σ < n^{-1/20}`, and the part `G_2` | replaced | `energy_main_far_le`: the part of `G` above `ℓ²` contributes at most `43 / (√n ℓ²)`, for every `σ > 0` |
| Section 5.3, the choice of `v_0` | replaced | With `M = ℓ²`, `exists_recurrence` gives the least `v_0 ∈ [1,M]` with `D(v_0) ≤ 4ε` if such a point exists. Otherwise it gives a real `v_0 > M`, where the text uses infinity. |
| Section 5.3, the classes of near-recurrences | replaced | `cluster_subset`: the near-recurrences in one cell `[j v_0, (j+1) v_0)` lie in an interval of length `1` |
| (5.6) | replaced | `energy_le_of_cluster` and `lintegral_cluster_le`, then `exists_energy_near_le`, second part |
| The bound of the integral in (5.6) by `Q` | proved | `lintegral_split_le` |
| (5.7), the shift property | replaced | `exists_energy_near_le`, first part, with `M = ℓ²`: the shifted point satisfies `\|ψ(2t')\| ≤ e^{-ℓ/3}`, which is `n^{-1/3}` |
| Section 5.4, `σ < 1/ℓ` | proved | `split_le`, first part: `Q ≤ (28/3) σ³`, proved for every `0 < σ ≤ 1` |
| Section 5.4, first integral | replaced | `lintegral_inv_pow_four_le`, by Fubini and `lintegral_inv_pow_mul_exp_le` |
| Section 5.4, second integral | replaced | `lintegral_inv_pow_three_le` with `2` in place of `ζ(3)`, and `inv_cube_mul_exp_le` with `6` in place of `27 e^{-3}` |
| Section 5.4, `σ ≥ 1/ℓ` | replaced | `split_le`, second part: `Q ≤ 14521248 ℓ^{-3}` |
| Section 5.5, the sum over `G_1` | replaced | `energy_main_near_le` |
| (5.1) | proved | `sum_window_walsh_relu_le`; the case `w = 0` is treated in its proof |
| Side conditions | replaced | `pow_five_le_exp`: `512 ℓ⁵ ≤ e^{ℓ/3}` for `ℓ ≥ 100`. `shift_side`, `threshold_le`, `exp_neg_third_le` and the small terms in `sum_window_walsh_relu_le` follow from it or from `1 + x ≤ e^x` |
| Parts (b) and (c) | proved | `gram_optimum_upper_bound`, `single_neuron_bound` |

## Section 6

| Step of the text | Status | Lean theorem and what it says |
|---|---|---|
| `B_n` is finite for every `n ≥ 2` | proved | `le_of_mem_smallestEigenvalues` and `bddAbove_smallestEigenvalues`, with the text's bound `2^n · 4 n²` |
| The constants `c` and `C` for every `n ≥ 2` | proved | `gram_optimum_order`; the lower bound uses `⌈ln n⌉ + 8 ≤ 15 ln n` |
| The same for `B_n^ReLU` | proved | `gram_optimum_order`, by `gramOptimum_mono` |
| The three limit forms | proved | `rate_of_order` for a general sequence, `gram_optimum_rate` for the three classes |
| Scaling remark | proved | `sSup_smallestEigenvaluesOfSize`, for every `a > 0`; `scale_mem_unitClass` is the map `g ↦ g(a·)/a` on the class **A** |

## Section 7

Section 7 describes floating-point checks. No lemma or claim rests on them, and they are not
formalized. `Sanity.lean` contains separate tests of the definitions.
