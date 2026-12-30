# Target statement

## Definitions

- n ≥ 2 is an integer, X = {-1,1}^n, ln is the natural logarithm.
- **A** is the class of locally absolutely continuous functions g: R → R whose derivative agrees almost everywhere with a function of total variation at most 1 on R. Every ReLU unit u ↦ max(0, u-b), b real, belongs to A.
- For a probability law ν on [-1,1]^n × A such that all g(<w,x>) (x in X) are measurable with finite second moment, put
  K_ν(x,y) = E_{(w,g)~ν}[ g(<w,x>) g(<w,y>) ], x,y in X (a real symmetric positive semidefinite 2^n × 2^n matrix).
- λ_min is the smallest eigenvalue and **B_n = sup_ν λ_min(K_ν)**.
- **B_n^ReLU** is the same supremum restricted to laws ν for which g is almost surely a ReLU unit u ↦ max(0, u-b) with |b| ≤ n. Clearly B_n^ReLU ≤ B_n.
- For w in [-1,1]^n, g in A and T ⊆ {1,…,n}, put ĝ_w(T) = 2^{-n} Σ_{x in X} g(<w,x>) Π_{i in T} x_i.

## Theorem

**(a) Lower bound.** For every n ≥ 2,

  B_n ≥ B_n^ReLU ≥ 3·10^{-8} / ( √n · (⌈ln n⌉ + 8)² ).

**(b) Upper bound.** For every n ≥ e^{100},

  B_n ≤ 10^{8} / ( √n · (ln n)² ).

**(c) Single-neuron form of the upper bound.** For every n ≥ e^{100}, every w in [-1,1]^n and every g in A,

  Σ_{T : | |T| - n/2 | ≤ √n} ĝ_w(T)² ≤ (3/4) · 10^{8} / ( √n · (ln n)² ).

**Consequence.** There are absolute constants 0 < c < C with

  c ≤ √n (log n)² B_n ≤ C  for all n ≥ 2,

and the same holds for B_n^ReLU. In particular:

1. B_n = n^{-1/2} (log n)^{-2+o(1)}, so the conjectured law holds, and in the stronger form without any loglog factor;
2. B_n = n^{-1/2+o(1)};
3. √n · B_n → 0.

(The conjecture addressed, verbatim from the self-posed question: "Prove or refute: B_n=n^(-1/2)(log n)^(-2+o(1)) as n->infinity. At minimum, decide whether B_n=n^(-1/2+o(1)), and whether sqrt(n) B_n tends to 0.")
