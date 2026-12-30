#!/usr/bin/env python3
"""Checks for: B_n is of exact order n^(-1/2) (log n)^(-2)  (see target.md, proof.md).

The theorem is proved in proof.md.  This script (a) evaluates the main explicit constants and, at
sampled ln n >= 100, the side conditions listed there, and (b) tests on finitely many instances, in
floating point: Lemma 1, Lemma 2, the diagonalisation in Lemma 3, Lemma 4 (psi only on [20r,60r]),
the product formula, (3.2) and the eigenvalue minorant of Section 3, Lemma 5 and the shift
inequality behind (5.7), Lemma 6, the first inequality of Lemma 7, Lemma 8 and the Hoeffding bound
of 5.1.  It does not test the inequality of Lemma 3, the second inequality of Lemma 7,
(5.3)-(5.6), (5.7) with its constants for n >= e^100, the estimates of Q beyond their numerical
constants, or the upper bounds (b), (c) themselves.
It is a consistency check of the proof, not a substitute for it.  Exit code 0 iff all checks pass.
"""
import itertools, math, os, sys, time
for _k in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ.setdefault(_k, "1")           # one thread: less overhead on a busy machine
import numpy as np

T0 = time.time()
rng = np.random.default_rng(12345)
FAILS = []
NCHK = 0


def check(name, ok, info=""):
    global NCHK
    NCHK += 1
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {info}", flush=True)
    if not ok:
        FAILS.append(name)


def gl(a, b, panels, order=20):
    """composite Gauss-Legendre nodes, weights"""
    x, w = np.polynomial.legendre.leggauss(order)
    e = np.linspace(a, b, panels + 1)
    h = (e[1:] - e[:-1]) / 2
    m = (e[1:] + e[:-1]) / 2
    return (m[:, None] + h[:, None] * x).ravel(), (h[:, None] * w).ravel()


def cube(n):
    return np.array(list(itertools.product([-1, 1], repeat=n)), float)


def sinc(x):
    return np.sinc(np.asarray(x) / math.pi)


# ---------------------------------------------------------------- 1. Fourier formula (proof, Lemma 1)
def P(T, w, t):
    n = len(w)
    out = np.ones_like(t)
    for i in range(n):
        out = out * (np.sin(w[i] * t) if i in T else np.cos(w[i] * t))
    return out


worst = 0.0
L = 4000.0
tq, tw = gl(0, L, 8000)
for n in (3, 4, 5):
    X = cube(n)
    for _ in range(2):
        w = rng.uniform(-1, 1, n)
        b = rng.uniform(-1, 1)
        r = np.maximum(X @ w - b, 0)
        for d in range(2, n + 1):
            T = tuple(range(d))
            direct = np.mean(r * np.prod(X[:, :d], axis=1))
            # P_T(-t) = (-1)^d P_T(t)
            f = P(T, w, tq) / tq ** 2
            I = np.sum(tw * f * np.exp(-1j * tq * b)) + (-1) ** d * np.sum(tw * f * np.exp(1j * tq * b))
            val = -(1j ** d) / (2 * math.pi) * I
            worst = max(worst, abs(val - direct))
# truncation error of the integral is at most (1/pi)/L
check("Fourier formula for ReLU Walsh coefficients", worst < 1 / (math.pi * L) + 1e-9, f"max err {worst:.2e}")

# Lemma 2: g' = c0 + al/(1+exp(-be(u-c1))) + ga 1{u>c2}, |al|+|ga| <= 1; mu = density of the smooth part + ga delta_{c2}
worst, exc = 0.0, -9.0
for n in (3, 4, 5):
    X = cube(n)
    bb, bw = gl(-n, n, 3000, 6)
    for _ in range(4):
        w = rng.uniform(-1, 1, n)
        al = rng.uniform(-1, 1); ga = rng.choice([-1, 1]) * (1 - abs(al))
        be = rng.uniform(0.5, 6); c0, c1, c2, g0 = rng.uniform(-2, 2, 4)
        u = X @ w
        g = g0 + c0 * u + al / be * np.logaddexp(0, be * (u - c1)) + ga * np.maximum(u - c2, 0)
        dens_mu = al * be / (4 * np.cosh(be * (bb - c1) / 2) ** 2)
        ramp = np.maximum(u[:, None] - bb, 0)
        for d in range(2, n + 1):
            for T in itertools.combinations(range(n), d):
                ch = np.prod(X[:, list(T)], axis=1) / 2 ** n
                H = ch @ ramp; H2 = ch @ np.maximum(u - c2, 0)
                gh = ch @ g
                worst = max(worst, abs(gh - np.sum(bw * H * dens_mu) - ga * H2))
                exc = max(exc, gh ** 2 - np.sum(bw * H ** 2 * np.abs(dens_mu)) - abs(ga) * H2 ** 2)
check("Lemma 2: ghat_w(T) = int H_T dmu and ghat^2 <= int H_T^2 d|mu|", worst < 1e-6 and exc < 1e-6,
      f"max err {worst:.1e}, max excess {exc:.1e}")

# ---------------------------------------------------------------- 2. Diagonalisation: symmetric law -> eigenvalues 2^n E|ghat(T)|^2
n = 4
X = cube(n)
K = np.zeros((2 ** n, 2 ** n))
bs = [-0.7, 0.3, 1.1]
W3 = list(itertools.product([-0.8, -0.3, 0.3, 0.8], repeat=n))
for w in W3:
    for b in bs:
        g = np.maximum(X @ np.array(w) - b, 0)
        K += np.outer(g, g) / (len(W3) * len(bs))
chars = [(T, np.prod(X[:, list(T)], axis=1) if T else np.ones(2 ** n))
         for d in range(n + 1) for T in itertools.combinations(range(n), d)]
off = max(np.max(np.abs(K @ c - (c @ K @ c) / 2 ** n * c)) for _, c in chars)
lam = min((c @ K @ c) / 2 ** n for _, c in chars)
check("symmetric law: characters are eigenvectors", off < 1e-10, f"residual {off:.1e}")
check("symmetric law: lambda_min = min over characters", abs(np.linalg.eigvalsh(K)[0] - lam) < 1e-10)

# product formula 2^n E P_T(t)P_T(s) = (psi(t-s)-psi(t+s))^d (psi(t-s)+psi(t+s))^(n-d)
psi4 = lambda u: 0.5 * np.cos(0.8 * u) + 0.5 * np.cos(0.3 * u)
e = 0
for d in range(n + 1):
    T = tuple(range(d))
    for _ in range(4):
        t, s = rng.uniform(0, 20, 2)
        lhs = 2 ** n * np.mean([P(T, w, np.float64(t)) * P(T, w, np.float64(s)) for w in W3])
        rhs = (psi4(t - s) - psi4(t + s)) ** d * (psi4(t - s) + psi4(t + s)) ** (n - d)
        e = max(e, abs(lhs - rhs))
check("iid product formula", e < 1e-10, f"max err {e:.1e}")

# ---------------------------------------------------------------- 3. Lower bound law
def law(n):
    """r, A, tau, and rho = W J / Z tabulated by quadrature on [0,1] (even density)"""
    r = math.ceil(math.log(n)) + 8
    A = 4 * r
    # W(w) = (1/pi) int_0^inf sinc(u/r)^r cos(uw) du ; tail beyond U=40 r is < 40^(1-r) r/(r-1) < 2e-13
    u, uw = gl(0, 40 * r, 20 * r, 12)
    Wh = sinc(u / r) ** r
    w, ww = gl(0, 1, 20 * r, 12)
    W = np.empty_like(w)
    for i in range(0, len(w), 400):
        W[i:i + 400] = np.cos(np.outer(w[i:i + 400], u)) @ (uw * Wh) / math.pi
    W0 = float(np.sum(uw * Wh) / math.pi)
    return r, A, w, ww, W, W0


NS = [2, 3, 10, 100, 1000, 10 ** 4, 10 ** 6]
bounds_ok = True
for n in NS:
    r, A, w, ww, W, W0 = law(n)
    J = sinc(A * w) ** 4
    Z = 2 * np.sum(ww * W * J)
    s2 = 2 * np.sum(ww * W * J * w * w) / Z
    ok = (abs(2 * np.sum(ww * W) - 1) < 1e-9 and W.min() > -1e-11 and W0 <= r / 2 + 1e-12 and W0 >= 0.5
          and Z >= W0 / (2 * A) and s2 <= math.pi / A ** 2)
    check(f"lower-bound law n={n}: normalisation, Z >= W(0)/2A, E w^2 <= pi/A^2", ok,
          f"r={r} A*sigma={A*math.sqrt(s2):.3f}")
    rho = W * J / Z
    psi = lambda u: 2 * (np.cos(np.outer(np.atleast_1d(u), w)) @ (ww * rho))
    uu = np.linspace(20 * r, 60 * r, 3000)
    psi_uu = psi(uu)
    mx = np.max(np.abs(psi_uu))
    check(f"  |psi(u)| <= 16 r 4^-r <= 1/(4n) on [20r,60r]",
          mx <= 16 * r * 4.0 ** -r + 1e-12 and 16 * r * 4.0 ** -r <= 1 / (4 * n), f"max {mx:.2e} vs {1/(4*n):.2e}")
    # t-space value of the eigenvalue contribution for all / many degrees d
    tau = 10 * r
    a = 4 * r / math.sqrt(math.pi * n)
    # variables t, v=t-s ; triangle in v resolved exactly by panels
    t, tw_ = gl(tau, 3 * tau, 60, 10)
    v, vw = gl(-a, a, 2 if n > 100 else 40, 10)
    pv = psi(v)
    tt = np.repeat(t, len(v)); vv = np.tile(v, len(t)); s = tt - vv
    ppl = np.interp(tt + s, uu, psi_uu)          # t+s >= 2 tau = 20r wherever Lam(t)Lam(s) > 0; psi is band-limited
    pmi = np.tile(pv, len(t))
    Lam = lambda x: np.maximum(1 - np.abs(x - 2 * tau) / tau, 0)
    base = Lam(tt) * Lam(s) / tt ** 2 / np.maximum(s, 1e-9) ** 2 * (1 - np.abs(vv) / a) * np.outer(tw_, vw).ravel()
    claimed = 3e-8 / (math.sqrt(n) * r * r)
    ds = range(2, n + 1) if n <= 100 else sorted({2, 3, n // 100, n // 4, n // 2 - 5, n // 2, n // 2 + 7, 3 * n // 4, n - 1, n})
    vals = []
    for d in ds:
        Phi = np.exp(d * np.log(pmi - ppl) + (n - d) * np.log(pmi + ppl))
        vals.append(0.5 / (4 * math.pi ** 2) * float(np.sum(base * Phi)))
    check(f"  min_d lambda_d minorant >= 3e-8 n^-1/2 r^-2", min(vals) >= claimed,
          f"ratio {min(vals)/claimed:.1f}  minorant*sqrt(n)*r^2={min(vals)*math.sqrt(n)*r*r:.2e}")

# explicit constant of the lower bound
c_low = 0.5 / (4 * math.pi ** 2) * 0.25 * 2.5 ** -4 * 0.25 * (2 / 3) * 10 ** -3 * 4 / math.sqrt(math.pi)
check("explicit lower constant >= 3e-8", c_low >= 3e-8, f"{c_low:.3e}")
check("(1-3/(4n))^n >= 1/4 for n>=2", all((1 - 3 / (4 * n)) ** n >= 0.25 for n in range(2, 5000)))
check("16 r 4^-r <= 1/(4n)", all(64 * r * 4.0 ** -r * n <= 1 for n in [2 ** k for k in range(1, 400)]
                                for r in [math.ceil(math.log(n)) + 8]))
check("sin(1)^4 >= 1/2, int sin^4x/x^2 = pi/2", math.sin(1) ** 4 >= 0.5 and
      abs(2 * np.sum((lambda x, w: w * np.sin(x) ** 4 / x ** 2)(*gl(0, 2000 * math.pi, 8000))) - math.pi / 2) < 2e-3)

# ---------------------------------------------------------------- 4. End-to-end physical-space check, n=2, d=2
# Compute the coefficient directly from ReLU values. The weight and bias densities still use numerical Fourier inversion.
n = 2
r, A, w, ww, W, W0 = law(n)
rho = W * sinc(A * w) ** 4; rho /= 2 * np.sum(ww * rho)
tau = 10 * r; a = 4 * r / math.sqrt(math.pi * n)
# b-density = h * phi0 with characteristic function (1-|v|/a)_+ (1-|v|/tau)_+
cv, cw = gl(0, a, 200)
cf = (1 - cv / a) * np.maximum(1 - cv / tau, 0)
bg = np.linspace(-2, 2, 1601); db = bg[1] - bg[0]
dens = np.cos(np.outer(bg, cv)) @ (cw * cf) / math.pi
xg, xw = gl(0, 1, 60, 6)
rg = np.interp(xg, w, rho)
val = 0.0
# by symmetry b -> each sign pattern of (w1,w2) gives |ghat| up to sign (relabel x), so w1,w2 >= 0 suffices;
# |ghat| is symmetric in (w1,w2), so w2 <= w1 with weight 2 off the diagonal suffices
for i, w1 in enumerate(xg):
    x2 = xg[:i + 1]; c2 = xw[:i + 1] * rg[:i + 1] * np.where(np.arange(i + 1) < i, 2, 1)
    S = w1 + x2; Dl = w1 - x2
    B = bg[:, None]
    gh = 0.25 * (np.maximum(S - B, 0) + np.maximum(-S - B, 0) - np.maximum(Dl - B, 0) - np.maximum(-Dl - B, 0))
    val += xw[i] * rg[i] * 4 * np.sum((dens @ gh ** 2) * db * c2)
lam2 = 0.5 * 4 * val
claimed = 3e-8 / (math.sqrt(2) * r * r)
check("n=2 physical-space lambda_2 >= claimed bound", lam2 >= claimed, f"{lam2:.3e} vs {claimed:.3e}")
check("b-density nonnegative", dens.min() > -1e-9)

# exact identity behind the lower bound (proof, eq. (3.2)): physical space vs Fourier space
worst = 0
for n_, tau_ in ((2, 3.0), (3, 4.0), (4, 2.5)):
    Xs = cube(n_)
    for _ in range(3):
        w_ = rng.uniform(-1, 1, n_); b0 = rng.uniform(-1, 1); d = int(rng.integers(2, n_ + 1)); T = tuple(range(d))
        bb, bw = gl(-n_, n_, 4000, 6)
        Hb = np.mean(np.maximum((Xs @ w_)[:, None] - bb, 0) * np.prod(Xs[:, :d], axis=1)[:, None], axis=0)
        y = bb - b0
        lhs = np.sum(bw * Hb * tau_ / (2 * math.pi) * sinc(tau_ * y / 2) ** 2 * np.exp(2j * tau_ * y))
        tt_, ww_ = gl(tau_, 3 * tau_, 200)
        rhs = -(1j ** d) / (2 * math.pi) * np.sum(ww_ * P(T, w_, tt_) / tt_ ** 2 * (1 - np.abs(tt_ - 2 * tau_) / tau_) * np.exp(-1j * tt_ * b0))
        worst = max(worst, abs(lhs - rhs))
check("filtered-ReLU identity (physical vs Fourier)", worst < 1e-6, f"max err {worst:.1e}")

# ---------------------------------------------------------------- 5. Multiplier and kernel bound (upper bound)
xs = np.linspace(-1, 1, 2001)
check("m >= 0.9 on the window", np.min(sinc(xs / 2) ** 2) >= 0.9)


def Kker(w, t, s):
    n = len(w)
    pol = np.array([1.0])
    for wi in w:
        pol = np.convolve(pol, [math.cos(wi * t) * math.cos(wi * s), math.sin(wi * t) * math.sin(wi * s)])
    d = np.arange(n + 1)
    return float(np.sum(pol * sinc((d - n / 2) / math.sqrt(n) / 2) ** 2))


viol = -9
for n in (5, 12, 40, 200):
    for trial in range(150):
        kind = trial % 4
        w = [rng.uniform(-1, 1, n), rng.choice([-1, 0, 1], n), 0.1 * rng.normal(size=n).clip(-3, 3),
             rng.choice([0.5, 1.0], n)][kind]
        t = rng.uniform(0, 12)
        s = t + rng.choice([0, 0.01, 0.1, 1, math.pi, 2 * math.pi]) * rng.uniform(0.98, 1.02)
        D = 2 / n * np.sum(np.sin(w * (t - s)) ** 2)
        viol = max(viol, abs(Kker(w, t, s)) - math.exp(1 / 8 - n * D / 4))
check("|K(t,s)| <= e^{1/8} exp(-nD(t-s)/4)", viol <= 1e-12, f"max excess {viol:.2e}")

# Hoeffding tail for the window: sum_{| |T|-n/2|<=sqrt n} P_T(t)^2 <= exp(-2((n/2)|psi(2t)|-sqrt n)_+^2/n)
bad = -9
for n in (20, 100, 400):
    for _ in range(150):
        w = rng.uniform(-1, 1, n) * rng.uniform(0.1, 1); t = rng.uniform(0, 6)
        p = np.sin(w * t) ** 2
        pol = np.array([1.0])
        for q in p:
            pol = np.convolve(pol, [1 - q, q])
        d = np.arange(n + 1)
        mass = pol[np.abs(d - n / 2) <= math.sqrt(n)].sum()
        ps = np.mean(np.cos(2 * w * t))
        bad = max(bad, mass - math.exp(-2 * max(n / 2 * abs(ps) - math.sqrt(n), 0) ** 2 / n))
check("window mass bound", bad <= 1e-12, f"max excess {bad:.2e}")

# ---------------------------------------------------------------- 6a. Lemma 5 and the shift inequality behind (5.7)
psi_w = lambda w, u: float(np.mean(np.cos(w * u)))
D_w = lambda w, v: float(2 * np.mean(np.sin(w * v) ** 2))
ex = {"D(v1+-v2) <= 2D(v1)+2D(v2), D even": -9.0, "D(jv) <= j^2 D(v), integer |j| <= 9": -9.0,
      "D(v) >= sigma^2 v^2, |v| <= 1": -9.0, "|psi(2t)-psi(2t')| <= sqrt(2D(t-t'))": -9.0,
      "|psi(2t)-psi(2(t-jv))| <= |j| sqrt(2D(v))": -9.0}
k1, k2, k3, k4, k5 = ex
for trial in range(4000):
    n = int(rng.integers(1, 40))
    q = int(rng.integers(1, 8))
    w = [rng.uniform(-1, 1, n), rng.integers(-q, q + 1, n) / q, np.ones(n), rng.uniform(-.1, .1, n)][trial % 4]
    # odd rounds: v near q*pi, a common near-period of the weights k/q (and of w = (1,...,1))
    v = q * math.pi + rng.normal() * 10 ** rng.uniform(-6, 0) if trial // 4 % 2 else rng.uniform(-15, 15)
    v2, t, t2 = rng.uniform(-15, 15, 3)
    v3 = rng.choice([1.0, -1.0, rng.uniform(-1, 1)])
    j = int(rng.integers(-9, 10))
    Dv = D_w(w, v)
    ex[k1] = max(ex[k1], D_w(w, v + v2) - 2 * Dv - 2 * D_w(w, v2), D_w(w, v - v2) - 2 * Dv - 2 * D_w(w, v2),
                 abs(D_w(w, -v) - Dv))
    ex[k2] = max(ex[k2], D_w(w, j * v) - j * j * Dv)
    ex[k3] = max(ex[k3], np.mean(w ** 2) * v3 ** 2 - D_w(w, v3))
    ex[k4] = max(ex[k4], abs(psi_w(w, 2 * t) - psi_w(w, 2 * t2)) - math.sqrt(2 * D_w(w, t - t2)))
    ex[k5] = max(ex[k5], abs(psi_w(w, 2 * t) - psi_w(w, 2 * (t - j * v))) - abs(j) * math.sqrt(2 * Dv))
for name, val_ in ex.items():
    check("Lemma 5 / shift: " + name, val_ <= 1e-12, f"max excess {val_:.1e}")

# ---------------------------------------------------------------- 6b. Lemma 6: int_I exp(-nD/4) <= 2 sqrt(pi) kappa, kappa = 1/(sigma sqrt n)
mxr = 0
hv = 1 / 4000                                    # grid v0 + hv*(64p+q), 4001 points on [v0, v0+1]
for trial in range(120):
    n = int(rng.choice([50, 500, 5000]))
    w = [rng.uniform(-1, 1, n), rng.choice([-1, 0, 1], n), rng.choice([0, 1.0], n, p=[.97, .03]),
         rng.uniform(-.1, .1, n)][trial % 4]
    if not np.any(w):
        continue
    sg = math.sqrt(np.mean(w ** 2))
    v0 = rng.choice([0, math.pi, 2 * math.pi, rng.uniform(0, 10)]) - 0.5
    vals_, cnt = np.unique(np.abs(w), return_counts=True)
    # D(v) = 1 - (1/n) sum cos(2 w_i v), with exp(2iw(a+b)) = exp(2iwa) exp(2iwb)
    left = np.exp(2j * np.outer(v0 + 64 * hv * np.arange(63), vals_)) * (cnt / n)
    right = np.exp(2j * np.outer(vals_, hv * np.arange(64)))
    D = 1 - (left @ right).real.ravel()[:4001]
    I = np.mean(np.exp(-n * D / 4))
    mxr = max(mxr, I / (2 * math.sqrt(math.pi) / (sg * math.sqrt(n))))
check("unit-interval bound with constant 2 sqrt(pi)", mxr <= 1, f"max ratio {mxr:.3f}")

# ---------------------------------------------------------------- 7. Lemma: small-value set |{u<=R:|psi|<=eta}| <= 2eR (2 eta)^{1/N}, N=ceil(2eR)
mxr = 0
for trial in range(400):
    k = int(rng.integers(1, 7))
    q = rng.dirichlet(np.ones(k)); om = rng.uniform(0, 1, k)
    if trial % 3 == 0:                       # high-order zeros: psi(u)=cos(u/k)^k
        k = trial // 3 % 8 + 1; f = lambda u: np.cos(u / k) ** k
    else:
        f = lambda u: np.cos(np.outer(u, om)) @ q
    R = rng.uniform(1, 12); eta = 10 ** rng.uniform(-6, -0.5)
    u = np.linspace(0, R, 20001)
    meas = R * np.mean(np.abs(f(u)) <= eta)
    N = math.ceil(2 * math.e * R)
    mxr = max(mxr, meas / (2 * math.e * R * (2 * eta) ** (1 / N)))
check("small-value set lemma", mxr <= 1, f"max ratio {mxr:.3f}")

# ---------------------------------------------------------------- 8. Direct test of the upper-bound quantity: middle Fourier weight of single ReLUs
best = 0
for n in (8, 10, 12):
    X = cube(n)
    H = np.array([[1, 1], [1, -1]], float)
    for trial in range(60):
        w = [rng.uniform(-1, 1, n), rng.choice([-1, 0, 1], n), rng.choice([-1, 1], n), rng.uniform(-.4, .4, n)][trial % 4]
        b = rng.normal() * math.sqrt(np.sum(np.asarray(w) ** 2) + 1e-9)
        g = np.maximum(X @ w - b, 0).reshape((2,) * n)
        for ax in range(n):
            g = np.moveaxis(np.tensordot(H, g, axes=(1, ax)), 0, ax)
        g = g.ravel() / 2 ** n
        deg = np.sum((1 - X) / 2 == 0, axis=1)       # index bit 1 <-> character includes coordinate
        mid = np.abs(deg - n / 2) <= math.sqrt(n)
        mid &= (deg >= 2)
        best = max(best, np.sum(g[mid] ** 2) * math.sqrt(n) * math.log(n) ** 2)
print(f"       largest sqrt(n) ln(n)^2 * (middle weight, degrees >=2) seen for n<=12: {best:.3f} (informative)")

# ---------------------------------------------------------------- 9. Side conditions and constants for n >= n0 = e^100 (in logs)
def cond(l):
    """l = ln n; the side conditions of proof.md, in logarithms"""
    ll = math.log(l)
    mu = math.log(4) + ll / 2 - l / 2
    c = [
        l >= 3 and 2 * math.sqrt(l) - 1 >= math.sqrt(2 * l),
        mu <= math.log(0.5),
        # 8 n^{1/20} sqrt(ln n/n) <= 1/8
        math.log(64) + l / 20 + ll / 2 - l / 2 <= 0,
        # M sqrt(8 eps) <= n^{-1/3}/2 with eps = 16 ln n/n, M=n^{1/10};  mu <= n^{-1/3}/2
        l / 10 + 0.5 * math.log(128) + ll / 2 - l / 2 <= -l / 3 - math.log(2),
        mu <= -l / 3 - math.log(2),
        # 1/ln n >= n^{-1/20}
        ll <= l / 20,
        # tail terms: 15 n^{-13/20} and 60 n^{-11/20} are <= 1e6 n^{-1/2} (ln n)^{-2}
        math.log(15) - 0.65 * l <= math.log(1e6) - l / 2 - 2 * ll,
        math.log(60) - 0.55 * l <= math.log(1e6) - l / 2 - 2 * ll,
        # beta^2 <= (5 n^{-2})^2 and 5 n^{-4}
        math.log(25) - 4 * l <= -l / 2 - 2 * ll,
        # 2^(-n/2+2 sqrt n+2) <= n^-2 :  2 sqrt n+2 <= 4 sqrt n <= n/4  and  (n/4) ln 2 >= 2 ln n
        math.log(16) <= l / 2 and math.log(8 / math.log(2)) + ll <= l,
    ]
    return all(c)


check("side conditions at n0=e^100 and beyond", all(cond(l) for l in np.concatenate([np.linspace(100, 2000, 3000), np.geomspace(2000, 1e12, 300)])))
check("2^(-n/2+2 sqrt n+2) <= n^-2 evaluated directly, 100 <= ln n <= 600",
      all((-math.exp(l) / 2 + 2 * math.exp(l / 2) + 2) * math.log(2) <= -2 * l for l in np.linspace(100, 600, 501)))
check("4 e^{1/8} <= 5 (first term of (5.6))", 4 * math.exp(1 / 8) <= 5)
zeta3 = 1.2020569031595942
I1 = 2 * 44 * 40 ** 3 * 2 + 11 * zeta3 * 40 ** 3 * 27 * math.exp(-3)
check("integral constant <= 1.25e7", I1 <= 1.25e7, f"{I1:.4e}")
S = 10 * 1.25e7 + 1e6 + 1
tot = (4 / 3) * (1 / math.pi ** 2) * (2 * 1 + 2 * (2 / 0.9) * S)
check("explicit upper constant <= 1e8", tot <= 1e8, f"{tot:.3e}")
check("2 sqrt(pi) e^{1/8} <= 5", 2 * math.sqrt(math.pi) * math.exp(1 / 8) <= 5)

print(f"\n{NCHK - len(FAILS)}/{NCHK} checks passed in {time.time()-T0:.1f}s")
sys.exit(1 if FAILS else 0)
