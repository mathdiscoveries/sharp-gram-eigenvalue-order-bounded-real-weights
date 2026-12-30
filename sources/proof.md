# Proof that B_n has exact order n^{-1/2} (log n)^{-2}

Notation is as in `target.md`. Throughout ℓ = ln n, χ_T(x) = Π_{i∈T} x_i, a quotient (sin y)/y is read as 1 at y = 0, and for w ∈ [-1,1]^n

  P_T(t) = P_{T,w}(t) = Π_{i∈T} sin(w_i t) · Π_{i∉T} cos(w_i t).

**Idea.** This paragraph is a heuristic; the proof is in Sections 1–6. In Fourier variables a bias spread over a range σ√n (σ² = mean square weight) makes the relevant quadratic form nearly diagonal, at cost 1/(σ√n). The diagonal is ∫ t^{-4}(…)dt over the t where |ψ(2t)| is at most about n^{-1/2}, ψ being the cosine transform of the weights. (Section 5 uses the larger threshold |ψ(2t)| ≤ 4√(ln n/n). It also bounds a second integral, which comes from pairs t, s at distance at least 1 for which ψ(2(t-s)) is close to 1; see Q in 5.3.) Single points of this kind can lie at bounded t for every n: if all w_i = 1, then ψ(2t) = cos 2t vanishes at t = π/4. But ψ has exponential type at most 1 and ψ(0) = 1, so by Lemma 7, for R ≥ 1, the set of u ∈ [0,R] with |ψ(u)| ≤ n^{-1/3} (a larger threshold for large n) has measure at most 4eR·exp(-ln n/(20R)), which is small compared with R as long as R is a small multiple of ln n. Hence the diagonal is O((ln n)^{-3}). Moreover |ψ(2t)| ≤ 1/2 forces |t| ≥ 1/(2σ), so the diagonal is also O(σ³). There are two regimes, since σ can be much smaller than 1/ln n; for example w_i = 1/n for all i gives σ = 1/n. If σ ≥ 1/ln n, the first estimate gives the bound O((ln n)^{-3}/(σ√n)). If σ < 1/ln n, the second gives O(σ²/√n). Both are O(n^{-1/2}(ln n)^{-2}). A window times a Jackson kernel, for which σ has order 1/ln n and |ψ(u)| ≤ 1/(4n) for all |u| ≥ 20(⌈ln n⌉+8), attains this order.

---

## 1. Preliminaries

**Lemma 1 (Fourier formula).** Let w ∈ [-1,1]^n, |T| = d ≥ 2, b ∈ R and H_T(b) = 2^{-n} Σ_x χ_T(x) (<w,x>-b)_+. Then H_T is continuous, vanishes for |b| ≥ n, and

  H_T(b) = -(i^d/2π) ∫_R t^{-2} P_T(t) e^{-itb} dt,

with t^{-2}P_T(t) bounded and integrable.

*Proof.* Let p = 2^{-n} Σ_x χ_T(x) δ_{<w,x>}. As d ≥ 2, χ_T is orthogonal to 1 and to every x_i, so p has zero total mass and zero first moment. Hence H_T(b) = 0 for b ≤ -n (there (<w,x>-b)_+ = <w,x>-b) and for b ≥ n. H_T is continuous, piecewise linear, compactly supported, and H_T'' = p as distributions. With Ĥ(t) = ∫H_T(b)e^{itb}db this gives -t²Ĥ(t) = ∫e^{itu}dp(u) = 2^{-n}Σ_xΠ_i e^{itw_ix_i}χ_T(x) = Π_{i∈T}(i sin w_it)Π_{i∉T}cos w_it = i^dP_T(t). Since |P_T(t)| ≤ min(1,t²), Ĥ is bounded and integrable, and Fourier inversion holds at every b by continuity. ∎

**Lemma 2 (reduction to ReLU units).** If g ∈ A and |T| ≥ 2, there is a signed measure μ on R with |μ|(R) ≤ 1 such that ĝ_w(T) = ∫ H_{T,w}(b) dμ(b) for all w and all T with |T| ≥ 2. Hence ĝ_w(T)² ≤ ∫ H_{T,w}(b)² d|μ|(b).

*Proof.* Take φ = g' a.e. with total variation at most 1. Making φ right-continuous does not increase the variation or change φ off a countable set, so φ(u) = c + μ((-∞,u]) with |μ|(R) ≤ 1. By Fubini, g(u) = g(0) + cu + ∫[(u-b)_+ - (-b)_+]dμ(b), the integrand being bounded by |u|. The terms g(0), cu and (-b)_+ have no Walsh coefficients of degree ≥ 2. The last claim is Cauchy–Schwarz. ∎

**Lemma 3 (test characters).** For any admissible ν and any nonempty family 𝒯 of subsets, λ_min(K_ν) ≤ (2^n/|𝒯|) Σ_{T∈𝒯} E_ν ĝ_w(T)². If ν is invariant under w ↦ (s_iw_i)_i for all s ∈ {-1,1}^n (g fixed), the characters χ_T are a complete set of eigenvectors of K_ν, with eigenvalues 2^n E_ν ĝ_w(T)².

*Proof.* The Rayleigh quotient of χ_T is 2^{-n}Σ_{x,y}χ_T(x)χ_T(y)K_ν(x,y) = 2^nE ĝ_w(T)²; average over 𝒯. Under the invariance, K_ν(sx,sy) = K_ν(x,y) for coordinatewise multiplication by s, so K_ν(x,y) depends only on the coordinatewise product xy, i.e. it is a convolution matrix on the group {-1,1}^n and is diagonalised by the characters. ∎

---

## 2. A weight law with small spread and small transform

**Lemma 4.** Let n ≥ 2, r = ⌈ln n⌉ + 8. There is an even probability density ρ on [-1,1] such that ψ(u) = ∫cos(uw)ρ(w)dw satisfies

 (i) ∫w²ρ(w)dw ≤ σ_0² := π/(16r²);
 (ii) |ψ(u)| ≤ 1/(4n) for all |u| ≥ 20r.

*Proof.* Let W be the density of the sum of r independent variables uniform on [-1/r,1/r]. It is even, supported on [-1,1], continuous (r ≥ 2), and log-concave (a convolution of log-concave functions, Prékopa), hence nonincreasing on [0,1]. Its transform is Ŵ(u) = (sin(u/r)/(u/r))^r, which is integrable, and |Ŵ(u)| ≤ (r/|u|)^r. Moreover 1/2 ≤ W(0) ≤ r/2: the first because W is a density on [-1,1] with maximum at 0, the second because the uniform density on [-1/r,1/r] is bounded by r/2 and convolution with a probability law does not increase the supremum.

Let A = 4r, J(w) = (sin(Aw)/(Aw))^4, Z = ∫WJ and ρ = WJ/Z.

*Claim: W(1/A) ≥ W(0)/2.* If not, log-concavity gives W(k/A) ≤ 2^{-k}W(0) for integers k ≥ 1, so by monotonicity 1 = ∫W ≤ (2/A)Σ_{k≥0}2^{-k}W(0) = 4W(0)/A ≤ 4(r/2)/(4r) = 1/2, a contradiction.

So Z ≥ ∫_{|w|≤1/A}WJ ≥ (2/A)(W(0)/2)(sin 1)^4 ≥ W(0)/(2A), because (sin 1)^4 > 1/2. In particular 1/Z ≤ 2A/W(0) ≤ 4A = 16r.

(i) ∫w²WJ ≤ W(0)∫_R w²J(w)dw = W(0)A^{-3}∫_R sin⁴x/x² dx = W(0)A^{-3}π/2. Divide by Z: ∫w²ρ ≤ π/A² = π/(16r²).

(ii) sin(Aw)/(Aw) is the transform of the uniform law on [-A,A], so Ĵ(y) = ∫J(w)e^{iyw}dw is nonnegative, supported on [-4A,4A], and ∫Ĵ = 2πJ(0) = 2π. Since ψ(u) = Z^{-1}(2π)^{-1}∫Ŵ(u-y)Ĵ(y)dy, for |u| ≥ 20r we have |u-y| ≥ 20r-16r = 4r on the support, and |ψ(u)| ≤ Z^{-1}4^{-r} ≤ 16r4^{-r}. Finally 64r4^{-r} is decreasing in r ≥ 1, and at r = ln n + 8 it equals (ln n+8)n^{-ln 4}/1024 ≤ 1/n since ln n + 8 ≤ 1024 n^{0.38}. ∎

---

## 3. Proof of (a)

Let r, ρ, ψ, σ_0 be as in Lemma 4, and put τ = 10r and a = 1/(σ_0√n) = 4r/√(πn). Note a ≤ τ. Define densities

 h(b) = (a/2π)(sin(ab/2)/(ab/2))², with ∫h(b)e^{ivb}db = (1-|v|/a)_+,
 φ_0(y) = (τ/2π)(sin(τy/2)/(τy/2))², with ∫φ_0(y)e^{ivy}dy = (1-|v|/τ)_+.

**The law ν.** With probability 1/2 take w = ±e_J, with J uniform on {1,…,n} and an independent fair sign, and g(u) = (u)_+. With probability 1/2 take w_1,…,w_n iid with density ρ, and independently b_0 ~ h, b_1 ~ φ_0; put b = b_0+b_1 and g(u) = (u-b)_+ if |b| ≤ n, g(u) = (u-n)_+ otherwise. All g are ReLU units with |b| ≤ n, second moments are finite, and ν is invariant under sign changes of coordinates of w. By Lemma 3 the eigenvalues of K_ν are 2^nEĝ_w(T)², and it suffices to bound each from below.

**Degrees 0 and 1.** In the first branch g(±x_J) = (1±x_J)/2, so ĝ_w(∅)² = 1/4 and ĝ_w({i})² = 1_{J=i}/4. The eigenvalues are at least 2^n/8 and 2^n/(8n), both at least 1/4, which exceeds the bound in (a).

**Degrees 2 ≤ d ≤ n.** Let |T| = d. In the second branch ĝ_w(T) = H_{T,w}(b), including when |b| > n, since both sides are then 0 (Lemma 1). By Cauchy–Schwarz for b_1 ~ φ_0,

 E_{b_1}H_T(b_0+b_1)² ≥ |∫φ_0(y)e^{2iτy}H_T(b_0+y)dy|². (3.1)

By Lemma 1 and Fubini,

 ∫φ_0(y)e^{2iτy}H_T(b_0+y)dy = -(i^d/2π)∫Λ(t)t^{-2}P_T(t)e^{-itb_0}dt, Λ(t) = (1-|t-2τ|/τ)_+. (3.2)

Λ is supported on [τ,3τ]. Taking the squared modulus and averaging over b_0 ~ h,

 E_{b}H_T(b)² ≥ (1/4π²)∬Λ(t)Λ(s)t^{-2}s^{-2}(1-|t-s|/a)_+P_T(t)P_T(s)dt ds.

Now average over w. Since 2E[sin(w_it)sin(w_is)] = ψ(t-s)-ψ(t+s) and 2E[cos(w_it)cos(w_is)] = ψ(t-s)+ψ(t+s),

 2^nE_w[P_T(t)P_T(s)] = Φ_d(t,s) := (ψ(t-s)-ψ(t+s))^d(ψ(t-s)+ψ(t+s))^{n-d}.

On the support of the integrand, t+s ≥ 2τ = 20r, so |ψ(t+s)| ≤ 1/(4n); and |t-s| ≤ a, so ψ(t-s) ≥ 1-½σ_0²a² = 1-1/(2n) by cos x ≥ 1-x²/2 and Lemma 4(i). Hence, **for every d**,

 Φ_d(t,s) ≥ (1-3/(4n))^n ≥ 1/4  (n ≥ 2; the sequence is increasing and equals 25/64 at n = 2).

The integrand is therefore nonnegative. Restrict to t,s ∈ [1.5τ,2.5τ], where Λ ≥ 1/2 and t^{-2}s^{-2} ≥ (2.5τ)^{-4}, and use ∬_{[0,τ]²}(1-|t-s|/a)_+ = τa-a²/3 ≥ (2/3)τa (a ≤ τ). With the factor 1/2 for the branch, the eigenvalue at T is at least

 ½ · (1/4π²) · ¼ · (2.5τ)^{-4} · ¼ · (2/3)τa = [ (1/2)(1/4π²)(1/16)(2.5)^{-4}(2/3)·10^{-3}·4/√π ] r^{-2}n^{-1/2},

and the bracket is 3.04…·10^{-8} ≥ 3·10^{-8}. This proves (a). ∎

*Remark.* No oscillation of ψ is needed to treat degrees on both sides of n/2: once |ψ| ≤ 1/(4n) on the band, all degrees are handled at once. No quasi-analytic (Beurling–Malliavin) input is needed either, because ψ only has to drop from about 1 to n^{-1} across a band of length comparable to log n.

---

## 4. Lemmas for the upper bound

Fix w ∈ [-1,1]^n, w ≠ 0, and set

 σ² = (1/n)Σw_i², ψ(u) = (1/n)Σcos(w_iu), D(v) = 1-ψ(2v) = (2/n)Σsin²(w_iv), κ = 1/(σ√n).

Here ψ is the transform of the *empirical* measure of the single weight vector w; no independence or symmetry of the law is used.

**Lemma 5 (properties of D).** (i) √D is even and subadditive; hence D(v_1±v_2) ≤ 2D(v_1)+2D(v_2) for all real v_1, v_2, and D(jv) ≤ j²D(v) for all real v and every integer j. (ii) D(v) ≥ σ²v² for |v| ≤ 1. (iii) |ψ(2t)-ψ(2t')| ≤ √(2D(t-t')).

*Proof.* √(2D(v)) is the L² norm, over uniform i, of e^{2iw_iv}-1, and |e^{i(α+β)}-1| ≤ |e^{iα}-1|+|e^{iβ}-1|; so √D is subadditive, and it is even because D is. Induction on |j| gives √D(jv) ≤ |j|√D(v) for j ∈ Z, which completes (i). For |y| ≤ 1, sin²y ≥ (sin 1)²y² ≥ y²/2, giving (ii). For (iii), |ψ(2t)-ψ(2t')| ≤ (1/n)Σ|e^{2iw_i(t-t')}-1| ≤ √(2D(t-t')). ∎

**Lemma 6 (unit intervals).** For every interval I of length at most 1, ∫_Ie^{-nD(v)/4}dv ≤ 2√π κ.

*Proof.* If v_1,v_2 ∈ I and D(v_j) ≤ x, Lemma 5 gives σ|v_1-v_2| ≤ √D(v_1-v_2) ≤ 2√x. So {v∈I: D(v) ≤ x} has measure at most 2√x/σ, and
∫_Ie^{-nD/4} = ∫_0^∞e^{-y}|{v∈I: nD(v)/4 ≤ y}|dy ≤ (4/(σ√n))∫_0^∞e^{-y}√y dy = 2√π κ. ∎

**Lemma 7 (small values of ψ).** Let R ≥ 1, 0 < η ≤ 1 and N = ⌈2eR⌉. Then |{u∈[0,R]: |ψ(u)| ≤ η}| ≤ 2eR(2η)^{1/N}. Consequently, with E = {u ≥ 0: |ψ(u)| ≤ n^{-1/3}},

 |E∩[0,R]| ≤ 4eR·exp(-ℓ/(20R)).

*Proof.* Let F be the (closed) set in question and δ = |F| > 0. Let u_j be the least u ∈ F with |F∩[0,u]| ≥ jδ/N, j = 0,…,N. Then u_0<…<u_N lie in F and |u_i-u_j| ≥ |i-j|δ/N. Lagrange interpolation at these N+1 points, evaluated at 0, gives, for some ξ ∈ [0,R],

 1 = ψ(0) = Σ_jψ(u_j)L_j(0) + ψ^{(N+1)}(ξ)/(N+1)! · Π_j(0-u_j).

As |w_i| ≤ 1, all derivatives of ψ are bounded by 1, so the last term is at most R^{N+1}/(N+1)! ≤ (eR/(N+1))^{N+1} ≤ 1/2. Also |L_j(0)| ≤ R^N/[(δ/N)^Nj!(N-j)!], so Σ_j|L_j(0)| ≤ (RN/δ)^N2^N/N! ≤ (2eR/δ)^N. Hence 1/2 ≤ η(2eR/δ)^N, the first claim. For η = n^{-1/3}: 2^{1/N} ≤ 2 and 3N ≤ 3(2e+1)R ≤ 20R. ∎

**Lemma 8 (multiplier and kernel).** Let m(d) = (sin(x/2)/(x/2))² with x = (d-n/2)/√n, read as 1 at x = 0 (that is, at d = n/2, which occurs for even n). Then m ≥ 0, m(d) ≥ 0.9 if |d-n/2| ≤ √n, and

 K(t,s) := Σ_Tm(|T|)P_T(t)P_T(s) satisfies |K(t,s)| ≤ e^{1/8}exp(-nD(t-s)/4).

*Proof.* (sin(1/2)/(1/2))² = 0.919…. m(d) = E e^{iθ(d-n/2)}, where θ has the triangular density on [-n^{-1/2},n^{-1/2}]. So K(t,s) = E_θ e^{-iθn/2}Π_i(cos α_i cos β_i+e^{iθ}sin α_i sin β_i) with α_i = w_it, β_i = w_is. Now

 |cos α cos β+e^{iθ}sin α sin β|² = cos²(α-β) - ½(1-cos θ)sin 2α sin 2β ≤ 1-sin²(α-β)+θ²/4 ≤ exp(-sin²(α-β)+θ²/4).

Multiply over i, take square roots, and use nθ² ≤ 1 and Σsin²(w_i(t-s)) = nD(t-s)/2. ∎

From Lemmas 6 and 8, for every t and every interval I of length ≤ 1,

 ∫_I|K(t,s)|ds ≤ 2√π e^{1/8}κ ≤ 5κ. (4.1)

---

## 5. Proof of (b) and (c)

Let n ≥ e^{100} and 𝒯 = {T: ||T|-n/2| ≤ √n}; every T ∈ 𝒯 has |T| ≥ 2. By Chebyshev's inequality for Bin(n,1/2) (variance n/4), |𝒯| ≥ (3/4)2^n. By Lemma 3, (b) follows from (c). By Lemma 2, (c) follows once we show, for all w ∈ [-1,1]^n and b ∈ R,

 Σ_{T∈𝒯}H_{T,w}(b)² ≤ (3/4)·10^8 n^{-1/2}ℓ^{-2}. (5.1)

If w = 0 the left side is 0. Let w ≠ 0 and use the notation of Section 4. Put

 μ = 4√(ℓ/n), G = {t ≥ 1/4: |ψ(2t)| ≤ μ}.

As μ ≤ 1/2, for t ∈ G: 1/2 ≤ 1-ψ(2t) = (1/n)Σ(1-cos 2w_it) ≤ 2σ²t², so

 G ⊂ [1/(2σ),∞) ⊂ [1/2,∞). (5.2)

Since P_T(-t) = (-1)^{|T|}P_T(t), Lemma 1 gives |H_T(b)| ≤ (1/2π)Σ_±(|q_±(T)|+|f_±(T)|), where

 f_±(T) = ∫_Gt^{-2}e^{∓itb}P_T(t)dt, q_±(T) = ∫_{(0,∞)∖G}t^{-2}e^{∓itb}P_T(t)dt,

hence

 Σ_𝒯H_T(b)² ≤ (1/π²)Σ_±(Σ_𝒯|q_±|²+Σ_𝒯|f_±|²). (5.3)

### 5.1 The part off G
By Minkowski's inequality (Σ_𝒯|q_±|²)^{1/2} ≤ ∫_{(0,∞)∖G}t^{-2}ω(t)^{1/2}dt, with ω(t) = Σ_{T∈𝒯}P_T(t)² = Pr(|S_t-n/2| ≤ √n), where S_t is a sum of independent Bernoulli variables with parameters sin²(w_it).

*t ≤ 1/4.* Let k = ⌈n/2-√n⌉. By a union bound over k-subsets, ω(t) ≤ Pr(S_t ≥ k) ≤ 2^nt^{2k}, so this range contributes at most 2^{n/2}∫_0^{1/4}t^{k-2}dt ≤ 2^{n/2}4^{-(k-1)} ≤ 2^{-n/2+2√n+2}.

*t > 1/4, |ψ(2t)| > μ.* E S_t = (n/2)(1-ψ(2t)), so |E S_t-n/2| > 2√(nℓ), and Hoeffding's inequality gives ω(t) ≤ exp(-2(2√(nℓ)-√n)²/n) ≤ n^{-4}, because 2√ℓ-1 ≥ √(2ℓ) for ℓ ≥ 3. This range contributes at most 4n^{-2}.

In total Σ_𝒯|q_±|² ≤ 25n^{-4} ≤ n^{-1/2}ℓ^{-2}.

### 5.2 The quadratic form on G
For measurable G' ⊂ G let S(G') = ∬_{G'×G'}t^{-2}s^{-2}|K(t,s)|dt ds. By Lemma 8,

 Σ_𝒯|∫_{G'}t^{-2}e^{∓itb}P_T(t)dt|² ≤ (1/0.9)Σ_{all T}m(|T|)|∫_{G'}…|² ≤ S(G')/0.9. (5.4)

**Crude bound.** If G' ⊂ [M',∞) with M' ≥ 1/2, then by symmetry, (4.1) on the intervals [t+j,t+j+1], and Σ_{j≥0}(t+j)^{-2} ≤ t^{-2}+t^{-1} ≤ 3/t,

 S(G') ≤ 2∫_{M'}^∞t^{-2}·5κ·(3/t)dt = 15κM'^{-2}. (5.5)

**Case σ < n^{-1/20}.** By (5.2) and (5.5) with M' = 1/(2σ), S(G) ≤ 60σ²κ = 60σn^{-1/2} ≤ 60n^{-11/20} ≤ 10^6n^{-1/2}ℓ^{-2}.

**Case σ ≥ n^{-1/20}.** Let M = n^{1/10}, G_1 = G∩[0,M], G_2 = G∖G_1. By (5.5), S(G_2) ≤ 15κM^{-2} ≤ 15n^{-13/20} ≤ 10^6n^{-1/2}ℓ^{-2}. It remains to bound S(G_1).

### 5.3 Near-recurrences
Let ε = 16ℓ/n. The part of S(G_1) with D(t-s) > ε is at most e^{1/8}n^{-4}(∫_{1/2}^∞t^{-2}dt)² ≤ 5n^{-4}. For the rest let

 R = {v∈[0,M]: D(v) ≤ ε}, R_4 = {v∈[0,M]: D(v) ≤ 4ε}, v_0 = min(R_4∩[1,M]),

with v_0 = ∞ if that (closed) set is empty. By Lemma 5(ii), v ∈ R_4∩[0,1] implies v ≤ √(4ε)/σ ≤ 8n^{1/20}√(ℓ/n) ≤ 1/8. So R_4 ⊂ [0,1/8]∪[v_0,M].

If v<v' are in R then D(v'-v) ≤ 4ε, so v'-v ∈ R_4, i.e. v'-v ≤ 1/8 or v'-v ≥ v_0 ≥ 1. Hence "differ by at most 1/8" is an equivalence relation on R; its classes lie in intervals of length ≤ 1/8, and elements of different classes differ by at least v_0. As 0 ∈ R, the j-th class (j = 0,1,2,…, in increasing order) lies in [jv_0,∞). (If v_0 = ∞ there is only the class j = 0.) By symmetry and (4.1),

 S(G_1) ≤ 5n^{-4}+2∫_{G_1}t^{-2}·5κΣ_{j≥0}(t+jv_0)^{-2}dt ≤ 5n^{-4}+10κ∫_{G_1}(t^{-4}+t^{-3}v_0^{-1})dt. (5.6)

Since t^{-3}v_0^{-1} ≤ t^{-4} for t ≤ v_0, the last integral is at most

 Q := 2∫_{G_1}t^{-4}dt + ∫_{G_1∩[v_0,∞)}t^{-3}v_0^{-1}dt.

**Shift property.** Let t ∈ G_1, t ≥ v_0, j = ⌊t/v_0⌋ and t' = t-jv_0 ∈ [0,v_0). Then j ≤ M, and by Lemma 5(i),(iii), |ψ(2t)-ψ(2t')| ≤ √(2D(jv_0)) ≤ M√(8ε) = n^{1/10}√(128ℓ/n) ≤ ½n^{-1/3}. As μ ≤ ½n^{-1/3}, we get |ψ(2t')| ≤ n^{-1/3}, i.e. 2t' ∈ E∩[0,2v_0]. (5.7)

### 5.4 Bounding Q
**Case σ < 1/ℓ.** By (5.2), ∫_Gt^{-4} ≤ (2σ)³/3. If G_1∩[v_0,∞) is nonempty, (5.7) gives t' < v_0 with |ψ(2t')| ≤ n^{-1/3} ≤ 1/2, and the computation before (5.2) gives t' ≥ 1/(2σ); so v_0 > 1/(2σ) and the second integral is at most v_0^{-3}/2 ≤ 4σ³. So Q ≤ (28/3)σ³ and 10κQ ≤ 94σ²n^{-1/2} ≤ 94n^{-1/2}ℓ^{-2}.

**Case σ ≥ 1/ℓ.** Here κ ≤ ℓn^{-1/2}.

*First integral.* If t ∈ G then 2t ∈ E, so for R' ≥ 1/2 Lemma 7 (with R = 2R') gives |G∩[0,R']| ≤ ½·4e·2R'·e^{-ℓ/(40R')} ≤ 11R'e^{-ℓ/(40R')}; for R' < 1/2 the left side is 0. By Fubini,

 ∫_Gt^{-4}dt = ∫_0^∞4R'^{-5}|G∩[0,R']|dR' ≤ 44∫_0^∞R'^{-4}e^{-ℓ/(40R')}dR' = 44(40/ℓ)³Γ(3) = 5 632 000 ℓ^{-3}.

*Second integral.* Let v_0 < ∞. By (5.7) and Lemma 7 with R = 2v_0, for j ≥ 1 the set G_1∩[jv_0,(j+1)v_0) has measure at most ½|E∩[0,2v_0]| ≤ 11v_0e^{-ℓ/(40v_0)}. Hence the second integral is at most

 Σ_{j≥1}(jv_0)^{-3}v_0^{-1}·11v_0e^{-ℓ/(40v_0)} = 11ζ(3)v_0^{-3}e^{-ℓ/(40v_0)} ≤ 11ζ(3)(40/ℓ)³·27e^{-3},

using x³e^{-x} ≤ 27e^{-3} with x = ℓ/(40v_0).

So Q ≤ (11 264 000+1 137 700)ℓ^{-3} ≤ 1.25·10^7ℓ^{-3} and 10κQ ≤ 1.25·10^8n^{-1/2}ℓ^{-2}.

### 5.5 Conclusion
In every case, using |f_±|² ≤ 2|f_{±,1}|²+2|f_{±,2}|² for the parts on G_1 and G_2 (not needed when σ < n^{-1/20}), (5.4) gives

 Σ_𝒯|f_±|² ≤ (2/0.9)(1.25·10^8+10^6+1)n^{-1/2}ℓ^{-2}.

Inserting this and 5.1 in (5.3),

 Σ_𝒯H_T(b)² ≤ (2/π²)[1+(2/0.9)(1.25·10^8+10^6+1)]n^{-1/2}ℓ^{-2} ≤ 5.7·10^7n^{-1/2}ℓ^{-2} ≤ (3/4)·10^8n^{-1/2}ℓ^{-2}.

This is (5.1). Hence (c) holds, and λ_min(K_ν) ≤ (4/3)(3/4)10^8n^{-1/2}ℓ^{-2}, which is (b).

**Side conditions.** Besides ℓ ≥ 3 and μ ≤ 1/2, the inequalities needed from n ≥ e^{100} were: 8n^{1/20}√(ℓ/n) ≤ 1/8; n^{1/10}√(128ℓ/n) ≤ ½n^{-1/3}; μ ≤ ½n^{-1/3}; ℓ ≤ n^{1/20}; 15n^{-13/20} and 60n^{-11/20} ≤ 10^6n^{-1/2}ℓ^{-2}; 25n^{-4} and 5n^{-4} ≤ n^{-1/2}ℓ^{-2}; and 2^{-n/2+2√n+2} ≤ n^{-2}. Each except the last has the form const·ℓ^p ≤ n^q with 0 < p ≤ 2 and q ≥ 1/20. Each holds at ℓ = 100, and qℓ-p ln ℓ increases for ℓ > p/q; here p/q ≤ 40 < 100 in all cases, so each holds for all ℓ ≥ 100. For the last, √n ≥ 16 gives 2√n+2 ≤ 4√n ≤ n/4, and (n/4)ln 2 ≥ 2ℓ because n/ℓ increases for n ≥ e and e^{100}/100 ≥ 8/ln 2; so 2^{-n/2+2√n+2} ≤ 2^{-n/4} ≤ n^{-2}. ∎

---

## 6. The consequence

For 2 ≤ n < e^{100} the quantity B_n is positive by (a). It is finite because Lemma 3 with 𝒯 = {T}, |T| = 2, together with Lemma 2 and |H_T(b)| ≤ 2n for |b| ≤ n (and H_T(b) = 0 otherwise) gives B_n ≤ 2^n·4n². So c ≤ √n(ln n)²B_n ≤ C for all n ≥ 2 with absolute constants; the lower bound uses that ln n/(⌈ln n⌉+8) is bounded below for n ≥ 2. Since B_n^ReLU ≤ B_n and (a) is proved with ReLU units, the same holds for B_n^ReLU. Therefore ln(√n B_n) = -2 ln ln n+O(1), which gives B_n = n^{-1/2}(log n)^{-2+o(1)}, B_n = n^{-1/2+o(1)} and √n B_n → 0. ∎

*Scaling remark.* Let the weights range over [-a,a]^n with a > 0. The map g ↦ g_a := g(a·)/a is a bijection of A onto itself, because g_a' = g'(a·) almost everywhere has the same total variation, and the inverse is h ↦ a·h(·/a). If w = aw' with w' ∈ [-1,1]^n, then g(<w,x>) = a·g_a(<w',x>), so the Gram matrices are multiplied by a² and the optimum is exactly a²B_n. If a = 0, then w = 0 and the output vector of every neuron is the constant vector g(0)(1,…,1). So K_ν is E[g(0)²] times the all-ones matrix, which has rank at most 1 < 2^n; hence λ_min(K_ν) = 0 for every law, and the optimum is 0.

## 7. What `verify.py` does

It evaluates the main explicit constants of (a), of (4.1) and of 5.3–5.5, and the inequalities in the list of side conditions at sampled ℓ ≥ 100, which supplements the monotonicity argument above. The last of these, 2^{-n/2+2√n+2} ≤ n^{-2}, is evaluated through the two inequalities 4√n ≤ n/4 and (n/4)ln 2 ≥ 2ℓ used there.

In floating point and on finitely many instances it also tests:

- the formula of Lemma 1, the integral formula and the inequality of Lemma 2, and the diagonalisation in Lemma 3, for n ≤ 5;
- Lemma 4 for seven values of n from 2 to 10^6, with (ii) sampled only for 20r ≤ u ≤ 60r;
- the product formula for Φ_d at n = 4 with a discrete weight law, and identity (3.2) for n ≤ 4;
- the lower bound for the eigenvalue at degree d ≥ 2, as a double integral in t and s, for the same seven n, for all d if n ≤ 100 and for selected d otherwise; for n = d = 2 also directly in the bias variable;
- all parts of Lemma 5, with integers |j| ≤ 9, and the estimate |ψ(2t)-ψ(2(t-jv))| ≤ |j|√(2D(v)) on which (5.7) rests;
- Lemma 6 with its constant 2√π κ, the first inequality of Lemma 7, both bounds of Lemma 8, and Hoeffding's bound for ω(t) from 5.1.

It does not test the general inequality of Lemma 3, the second inequality of Lemma 7, the reductions (5.3)–(5.6), statement (5.7) with its constants for n ≥ e^{100}, the estimates of Q in 5.4 beyond their numerical constants, or (b) and (c) themselves. These are floating-point consistency tests; the theorem rests on the proof above.
