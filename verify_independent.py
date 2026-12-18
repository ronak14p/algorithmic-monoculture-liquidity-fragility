"""Independent referee verification (R1) for the algorithmic-monoculture paper.

Written from scratch; does not import or reuse verify_primary.py. Every quantity
is re-derived from model primitives (covariance matrices built from independent
shocks, Bayes' rule for quotes, explicit matrix powers for cascades) and compared
with the closed forms printed in manuscript.tex and encoded in the Lean defs.

Run:  python3 -I verify_independent.py > independent.log
Needs: sympy (tested 1.14.0), numpy (tested 2.x).
"""
from fractions import Fraction as Q
import math
import random

import numpy as np
import sympy as sp

random.seed(20261217)
RNG = np.random.default_rng(20261217)

N_CHECKS = 0
SECTION = {}
_cur = None


def section(name):
    global _cur
    _cur = name
    SECTION[name] = 0
    print(f"\n=== {name} ===")


def check(ok, msg):
    global N_CHECKS
    if not bool(ok):
        raise AssertionError(f"[{_cur}] FAILED: {msg}")
    N_CHECKS += 1
    SECTION[_cur] += 1


def zero(expr, msg):
    check(sp.simplify(sp.together(expr)) == 0, f"{msg}: {sp.simplify(expr)}")


def note(msg):
    print("  " + msg)


# ---------------------------------------------------------------------------
# A. Correlated linear auction
# ---------------------------------------------------------------------------
F, t, rho, U = sp.symbols("F t rho U", positive=True)
lam, beta, z, s = sp.symbols("lambda beta z s", real=True)


def closed_forms(n, F=F, t=t, rho=rho, U=U):
    D = F + t
    B = n * F + (1 + (n - 1) * rho) * t
    A = (n + 1) * F + (2 + (n - 1) * rho) * t
    b = U / sp.sqrt(n * D)
    l = F * sp.sqrt(n * D) / (U * A)
    V = F * (F + (2 + (n - 1) * rho) * t) / A
    P = F * U * sp.sqrt(n * D) / A
    return D, B, A, b, l, V, P


def primitive_cov(n):
    """Covariance of (v, s_1..s_n, u) built from independent shocks
    v, eta, eps_1..eps_n, u with variances F, rho t, (1-rho) t, U^2."""
    k = n + 3  # v, eta, eps_1..n, u
    var = [F, rho * t] + [(1 - rho) * t] * n + [U**2]
    L = sp.zeros(n + 2, k)  # rows: v, s_1..s_n, u
    L[0, 0] = 1
    for i in range(n):
        L[1 + i, 0] = 1
        L[1 + i, 1] = 1
        L[1 + i, 2 + i] = 1
    L[n + 1, k - 1] = 1
    return L * sp.diag(*var) * L.T


section("A1 auction: projections, FOC, regression and closed forms from primitives (n=1..5)")
for n in range(1, 6):
    S = primitive_cov(n)
    D, B, A, b0, l0, V0, P0 = closed_forms(n)
    Var_si = S[1, 1]
    zero(Var_si - D, f"n={n} Var(s_i)=F+t")
    rowsum = sum(S[1, 1 + j] for j in range(n))
    zero(rowsum - B, f"n={n} covariance row sum = B")
    zero(A - B - D, f"n={n} A-B=D")
    # scalar Gaussian projections onto s_i
    c_v = S[0, 1] / Var_si
    c_peer = sum(S[1, 1 + j] for j in range(1, n)) / Var_si
    zero(c_v - F / D, f"n={n} E[v|s_i]=Fs/D")
    zero(c_peer - (B - D) / D, f"n={n} E[sum_peers|s_i]=(B-D)s/D")
    # trader i's conditional profit from order z (others play beta s_j)
    prof = z * (c_v * s - lam * (z + beta * c_peer * s))
    zero(sp.expand(prof * D) - sp.expand(z * ((F - lam * beta * (B - D)) * s - lam * D * z)),
         f"n={n} scaled objective in proof of Thm 1")
    check(sp.diff(prof, z, 2) == -2 * lam, f"n={n} second derivative -2 lambda (strict concavity iff lambda>0)")
    zstar = sp.solve(sp.diff(prof, z), z)[0]
    foc = sp.simplify(zstar - beta * s)  # must vanish for all s
    foc_cond = sp.solve(sp.Eq(sp.simplify(foc / s), 0), lam)[0]
    zero(foc_cond - F / (beta * A), f"n={n} FOC lambda*beta*A=F")
    # market maker regression from full covariance: Y = beta*sum s + u
    w = sp.Matrix([0] + [beta] * n + [1])
    e0 = sp.Matrix([1] + [0] * (n + 1))
    covvY = (e0.T * S * w)[0]
    varY = (w.T * S * w)[0]
    zero(covvY - n * beta * F, f"n={n} Cov(v,Y)=n beta F")
    zero(varY - (n * beta**2 * B + U**2), f"n={n} Var(Y)=n beta^2 B+U^2")
    sols = sp.solve([sp.Eq(lam, covvY / varY), sp.Eq(lam * beta * A, F)], [lam, beta], dict=True)
    pos = [d for d in sols if sp.simplify(d[beta] - b0) == 0]
    check(len(pos) == 1, f"n={n} positive root beta*=U/sqrt(nD) is a solution")
    check(any(sp.simplify(d[beta] + b0) == 0 for d in sols), f"n={n} the other root is -beta* (lambda<0, excluded by concavity)")
    zero(pos[0][lam] - l0, f"n={n} lambda* closed form")
    for d in sols:
        if sp.simplify(d[beta] + b0) == 0:
            check(sp.simplify(d[lam] + l0) == 0, f"n={n} negative root has lambda=-lambda*<0")
    # posterior variance and profits from covariance algebra at equilibrium
    sub = {beta: b0, lam: l0}
    post = (S[0, 0] - covvY**2 / varY).subs(sub)
    zero(post - V0, f"n={n} V_n = Var(v|Y)")
    zero((S[0, 0] - l0 * covvY.subs(sub)) - V0, f"n={n} V_n = F - lambda n beta F")
    covsiY = (sp.Matrix([0] + [1] + [0] * n).T * S * w)[0]
    zero(covsiY - beta * B, f"n={n} Cov(s_i,Y)=beta B")
    Pi = n * b0 * (F - l0 * b0 * B)
    zero(Pi - P0, f"n={n} aggregate profit formula")
    zero(Pi - l0 * U**2, f"n={n} Pi_n = lambda U^2 (noise execution loss)")
    zero(Pi - n * l0 * b0**2 * D, f"n={n} Pi_n = n lambda beta^2 D")
    zero(sp.diff(b0, rho), f"n={n} beta* independent of rho")
    if n >= 2:
        dl = sp.simplify(sp.diff(l0, rho))
        check(sp.simplify(dl * (U * A**2) / (F * sp.sqrt(n * D) * t)) == -(n - 1),
              f"n={n} d lambda*/d rho = -(n-1) t F sqrt(nD)/(U A^2) < 0")
note(f"closed forms rederived from primitives for n=1..5; checks={SECTION[_cur]}")

section("A2 auction: global optimality, residual floor, depth, blocks, precision (symbolic)")
n = sp.symbols("n", positive=True)
D, B, A, b0, l0, V0, P0 = closed_forms(n)
a_, c_ = rho * t, F + (2 - rho) * t
zero(V0 - F * (n * a_ + c_) / (n * (F + a_) + c_), "V_n in (a,c) form (Thm 2)")
zero(A - (n * (F + a_) + c_), "A = n(F+a)+c (Lean bridge)")
zero(V0 - F * a_ / (F + a_) - F**2 * c_ / ((F + a_) * A), "excess over floor = F^2 c/[(F+a)A]")
check(sp.simplify(sp.limit(V0, n, sp.oo) - F * a_ / (F + a_)) == 0, "lim V_n = Fa/(F+a)")
check(sp.limit(l0, n, sp.oo) == 0, "lim lambda* = 0")
check(sp.simplify(sp.limit(V0.subs(rho, 0), n, sp.oo)) == 0, "rho=0 => perfect aggregation")
# deviation loss identity: scaled loss of any deviation is lambda D (z-beta s)^2
xs, ps = sp.symbols("x p", positive=True)
d_, bb = sp.symbols("d b", positive=True)
pay = lambda zz: zz * ((F - ps * xs * (bb - d_)) * s - ps * d_ * zz)
expr = (pay(xs * s) - pay(z)).subs(F, ps * xs * (bb + d_))
zero(expr - ps * d_ * (z - xs * s) ** 2, "deviation loss = lambda D (z - beta s)^2 under FOC")
# randomized global optimality at numeric equilibria
for _ in range(300):
    nn = random.randint(1, 30)
    vals = {F: random.uniform(0.1, 5), t: random.uniform(0.01, 5), rho: random.uniform(0, 1), U: random.uniform(0.1, 5)}
    Dn, Bn, An, bn, ln, Vn, Pn = [float(sp.sympify(e)) for e in closed_forms(nn, *[vals[k] for k in (F, t, rho, U)])]
    ss = random.uniform(-5, 5)
    f = lambda zz: zz * ((vals[F] - ln * bn * (Bn - Dn)) * ss - ln * Dn * zz)
    best = f(bn * ss)
    for zz in np.linspace(-20, 20, 81):
        check(f(zz) <= best + 1e-9, "global best response at numeric equilibrium")
    fl = vals[F] * vals[rho] * vals[t] / (vals[F] + vals[rho] * vals[t])
    check(Vn > fl - 1e-15 and (vals[rho] * vals[t] == 0 or Vn > fl), "V_n strictly above floor")
# block replication: explicit covariance for m blocks of k copies
for m in range(1, 4):
    for k in range(1, 5):
        nn = m * k
        Lm = sp.zeros(nn, 1 + m)
        for i in range(nn):
            Lm[i, 0] = 1
            Lm[i, 1 + i // k] = 1
        Sb = Lm * sp.diag(F, *([t] * m)) * Lm.T
        rows = {sp.simplify(sum(Sb[i, :]) - (m * k * F + k * t)) for i in range(nn)}
        check(rows == {0}, f"m={m},k={k} every row sums to mkF+kt")
        zero(sum(Sb) - ((m * k) ** 2 * F + m * k**2 * t), f"m={m},k={k} Var(sum s)")
        Bk = m * k * F + k * t
        Dk = F + t
        Ak = Bk + Dk
        Vk = F * (Ak - nn * F) / Ak
        zero(Vk - F * (k * t + Dk) / (k * (m * F + t) + Dk), f"m={m},k={k} V_mk formula")
        zero(Vk - F * t / (m * F + t) - m * F**2 * Dk / ((m * F + t) * (k * (m * F + t) + Dk)), f"m={m},k={k} block excess")
        if nn > 1:
            rr = sp.Rational(k - 1, nn - 1)
            zero(Bk - (nn * F + (1 + (nn - 1) * rr) * t), f"m={m},k={k} equicorrelated rho=(k-1)/(n-1) has same row sum")
kk, mm = sp.symbols("k m", positive=True)
Vk = F * (kk * t + F + t) / (kk * (mm * F + t) + F + t)
check(sp.simplify(sp.limit(Vk, kk, sp.oo) - F * t / (mm * F + t)) == 0, "lim_k V_mk = Ft/(mF+t)")
# precision limit sigma -> 0+
sg = sp.symbols("sigma", positive=True)
lims = [sp.limit(e.subs(t, sg**2), sg, 0, "+") for e in (b0, l0, V0, P0)]
tgt = [U / sp.sqrt(n * F), sp.sqrt(n * F) / (U * (n + 1)), F / (n + 1), U * sp.sqrt(n * F) / (n + 1)]
for e, g, nm in zip(lims, tgt, ["beta", "lambda", "V", "Pi"]):
    zero(e - g, f"precision limit of {nm}")
# common error b>0 remains: t=b, rho=1 floor
bcom = sp.symbols("bc", positive=True)
check(sp.simplify(sp.limit(V0.subs({rho: 1, t: bcom}), n, sp.oo) - F * bcom / (F + bcom)) == 0, "common-error floor Fb/(F+b)")
note(f"checks={SECTION[_cur]}")

section("A3 auction: Monte Carlo of the Gaussian model at a numeric equilibrium")
for (nn, Fv, tv, rv, Uv) in [(3, 1.0, 1.0, 0.5, 2.0), (8, 1.0, 1.0, 1.0, 2.0), (5, 2.0, 0.5, 0.0, 1.0)]:
    vals = {F: Fv, t: tv, rho: rv, U: Uv}
    Dn, Bn, An, bn, ln, Vn, Pn = [float(e.subs(vals)) for e in closed_forms(nn)]
    M = 400_000
    v = RNG.normal(0, math.sqrt(Fv), M)
    eta = RNG.normal(0, math.sqrt(rv * tv), M)
    eps = RNG.normal(0, math.sqrt((1 - rv) * tv), (M, nn))
    u = RNG.normal(0, Uv, M)
    sig = v[:, None] + eta[:, None] + eps
    Y = bn * sig.sum(1) + u
    lam_hat = np.cov(v, Y)[0, 1] / Y.var()
    resid = v - lam_hat * Y
    prof = (bn * sig * (v - ln * Y)[:, None]).sum(1).mean()
    check(abs(lam_hat - ln) < 0.02 * ln + 0.003, f"n={nn} MC regression slope {lam_hat:.4f} vs {ln:.4f}")
    check(abs(resid.var() - Vn) < 0.02 * Vn + 0.003, f"n={nn} MC residual variance {resid.var():.4f} vs {Vn:.4f}")
    check(abs(prof - Pn) < 0.03 * Pn + 0.01, f"n={nn} MC total informed profit {prof:.4f} vs {Pn:.4f}")
    note(f"n={nn},rho={rv}: lambda MC {lam_hat:.4f} (exact {ln:.4f}), V MC {resid.var():.4f} (exact {Vn:.4f}), Pi MC {prof:.4f} (exact {Pn:.4f})")

section("A4 auction table (F=t=1, U=2) exact")
table = {(2, 0): (1, Q(1, 5), Q(3, 5), Q(4, 5)), (2, Q(1, 2)): (1, Q(2, 11), Q(7, 11), Q(8, 11)),
         (2, 1): (1, Q(1, 6), Q(2, 3), Q(2, 3)), (8, 0): (Q(1, 2), Q(2, 11), Q(3, 11), Q(8, 11)),
         (8, Q(1, 2)): (Q(1, 2), Q(4, 29), Q(13, 29), Q(16, 29)), (8, 1): (Q(1, 2), Q(1, 9), Q(5, 9), Q(4, 9))}
for (nn, rr), row in table.items():
    _, _, _, bq, lq, Vq, Pq = closed_forms(nn, 1, 1, sp.Rational(rr), 2)
    got = [sp.nsimplify(sp.simplify(e)) for e in (bq, lq, Vq, Pq)]
    exp = [sp.Rational(x.numerator, x.denominator) if isinstance(x, Q) else sp.Integer(x) for x in row]
    check(got == exp, f"table row n={nn}, rho={rr}: {got} vs {exp}")
    note(f"n={nn} rho={rr}: beta={got[0]} lambda={got[1]} V={got[2]} Pi={got[3]}")
check(Q(5, 9) > Q(1, 2) and Q(3, 11) < Q(1, 3) and Q(2, 11) > Q(1, 9), "table narrative inequalities")
# Lean auctionWitness numbers
check(Q(1) * (2 * Q(1, 2) + Q(5, 2)) / (2 * (1 + Q(1, 2)) + Q(5, 2)) == Q(7, 11), "residual 2 1 (1/2) (5/2) = 7/11")
check(2 * 1 * (1 - Q(2, 11) * 1 * Q(7, 2)) == Q(8, 11), "witness aggregate profit 8/11")
check(2 * 1 + (1 + 1 * Q(1, 2)) * 1 == Q(7, 2), "row 2 1 1 (1/2) = 7/2")

# ---------------------------------------------------------------------------
# B. Dealer market with voluntary participation
# ---------------------------------------------------------------------------
section("B1 dealer: Bayes quote from primitives and Monte Carlo order flow")
for _ in range(200):
    V = Q(random.randint(1, 20)); q = Q(random.randint(51, 100), 100); I = Q(random.randint(1, 30), 7); L = Q(random.randint(0, 30), 3)
    pbuy_hi = (q * I + L / 2) / (I + L)
    pbuy_lo = ((1 - q) * I + L / 2) / (I + L)
    post = pbuy_hi * Q(1, 2) / (pbuy_hi * Q(1, 2) + pbuy_lo * Q(1, 2))
    check(post == (q * I + L / 2) / (I + L), "P(high|buy) Bayes")
    check(V * post - V / 2 == V * (2 * q - 1) * I / (2 * (I + L)), "half-spread h(L)")
    pbid = (1 - q) * I + L / 2
    postsell = (((1 - q) * I + L / 2) / (I + L)) * Q(1, 2) / Q(1, 2)
    check(V / 2 - V * postsell == V * (2 * q - 1) * I / (2 * (I + L)), "bid symmetric")
# Monte Carlo: P(high | buy)
Iv, Lv, qv = 1.0, 3.0, 0.8
M = 1_000_000
hi = RNG.random(M) < 0.5
informed = RNG.random(M) < Iv / (Iv + Lv)
correct = RNG.random(M) < qv
liq_buy = RNG.random(M) < 0.5
buy = np.where(informed, np.where(correct, hi, ~hi), liq_buy)
mc = hi[buy].mean()
check(abs(mc - (qv * Iv + Lv / 2) / (Iv + Lv)) < 0.003, f"MC P(high|buy) {mc:.4f}")
note(f"MC P(high|buy)={mc:.4f} exact={(qv*Iv+Lv/2)/(Iv+Lv):.4f}")
# participation map from primitives: fraction of uniform[0,H] benefits >= h(L)
for _ in range(200):
    H = random.uniform(0.2, 3); V = random.uniform(0.5, 5); q = random.uniform(0.51, 1); I = random.uniform(0.1, 3); L0 = random.uniform(0.1, 5)
    x = random.uniform(0, 1)
    h = V * (2 * q - 1) * I / (2 * (I + x * L0))
    frac = min(1.0, max(0.0, 1 - h / H))
    p, g = I / L0, V * (2 * q - 1) / (2 * H)
    check(abs(frac - max(0.0, 1 - g * p / (p + x))) < 1e-12, "T(x) is the uniform-benefit participation map")


def T(p, g, x):
    return max(0.0, 1 - g * p / (p + x))


def Tq(p, g, x):
    return max(Q(0), 1 - g * p / (p + x))


section("B2 dealer: exact fixed-point diagram (symbolic + exhaustive classification)")
p_, g_, x_ = sp.symbols("p g x", positive=True)
bsym = (1 - p_) / 2
Csym = (1 + p_) ** 2 / (4 * p_)
Jsym = p_ * (Csym - g_)
zero(sp.expand((1 - x_) * (p_ + x_) - g_ * p_ + (x_**2 - (1 - p_) * x_ + p_ * (g_ - 1))), "fixed point <=> x^2-(1-p)x+p(g-1)=0")
zero(sp.expand((x_ - bsym) ** 2 - Jsym - (x_**2 - (1 - p_) * x_ + p_ * (g_ - 1))), "(x-b)^2 = J form")
zero(Jsym - (bsym**2 - p_ * (g_ - 1)), "J = b^2 - p(g-1)")
zero((p_ + x_) * (1 - g_ * p_ / (p_ + x_) - x_) - (Jsym - (x_ - bsym) ** 2), "fold normal form (foldForm)")
zero(sp.discriminant(x_**2 - (1 - p_) * x_ + p_ * (g_ - 1), x_) - 4 * Jsym, "discriminant = 4J")
zero(((1 - x_) / (p_ + x_) - 1) - 2 * (bsym - x_) / (p_ + x_), "multiplier minus one = 2(b-x)/(p+x)")
zero(((1 - bsym) / (p_ + bsym)) - 1, "multiplier = 1 at fold point b")
check(sp.factor(Csym - 1) == (p_ - 1) ** 2 / (4 * p_), "C - 1 = (1-p)^2/(4p) >= 0")


def positive_fixed_points(p, g):
    """exact positive fixed points of the clipped map (Fractions; sympy for sqrt)."""
    out = []
    for r in sp.solve(sp.Eq(x_**2 - (1 - p) * x_ + p * (g - 1), 0), x_):
        r = sp.nsimplify(r)
        if r.is_real and r > 0:
            val = 1 - g * p / (p + r)
            if sp.simplify(val - r) == 0:
                out.append(sp.simplify(r))
    return sorted(set(out), key=lambda e: float(e))


grid_p = [Q(1, 8), Q(1, 4), Q(1, 2), Q(3, 4), Q(1), Q(3, 2), Q(3)]
grid_g = [Q(0), Q(1, 4), Q(1, 2), Q(9, 10), Q(1), Q(11, 10), Q(5, 4), Q(3, 2), Q(2), Q(3)]
for p in grid_p:
    C = (1 + p) ** 2 / (4 * p)
    b = (1 - p) / 2
    gs = sorted(set(grid_g + [C, (1 + C) / 2]))
    for g in gs:
        pos = positive_fixed_points(sp.Rational(p.numerator, p.denominator), sp.Rational(g.numerator, g.denominator))
        zero_fixed = Tq(p, g, Q(0)) == 0
        check(zero_fixed == (g >= 1), f"p={p},g={g}: zero fixed iff g>=1")
        J = p * (C - g)
        if g < 1:
            check(len(pos) == 1 and abs(float(pos[0]) - (float(b) + math.sqrt(float(J)))) < 1e-12, f"p={p},g={g}: unique x+")
        elif g == 1:
            exp = [1 - p] if p < 1 else []
            check([sp.Rational(e.numerator, e.denominator) for e in exp] == pos, f"p={p},g=1 positive root 1-p iff p<1")
        elif p >= 1:
            check(pos == [], f"p={p},g={g}: frozen when p>=1,g>=1")
        elif g < C:
            lo, hi_ = float(b) - math.sqrt(float(J)), float(b) + math.sqrt(float(J))
            check(len(pos) == 2 and abs(float(pos[0]) - lo) < 1e-12 and abs(float(pos[1]) - hi_) < 1e-12, f"p={p},g={g}: two branches")
            check(0 < lo < float(b) < hi_ < 1, f"p={p},g={g}: ordering 0<x-<b<x+<1")
        elif g == C:
            check(len(pos) == 1 and sp.simplify(pos[0] - sp.Rational(b.numerator, b.denominator)) == 0, f"p={p}: collision at b")
        else:
            check(pos == [], f"p={p},g={g}: only zero above C")
# brute-force float scan of T(x)-x sign changes against the classification
for _ in range(400):
    p = random.uniform(0.02, 2.5); g = random.uniform(0, 3)
    C = (1 + p) ** 2 / (4 * p); b = (1 - p) / 2
    xs_ = np.linspace(1e-9, 1.2, 24001)
    fvals = np.array([T(p, g, xx) - xx for xx in xs_])
    nroots = int(np.sum(np.sign(fvals[:-1]) * np.sign(fvals[1:]) < 0))
    if abs(g - 1) < 1e-3 or abs(g - C) < 1e-3:
        continue
    if g < 1:
        expected = 1
    elif p >= 1 or g > C:
        expected = 0
    else:
        expected = 2
    check(nroots == expected, f"scan p={p:.3f},g={g:.3f}: {nroots} vs {expected}")
note(f"checks={SECTION[_cur]}")

section("B3 dealer: dynamics, basins, multiplier, fold and jump")
for _ in range(150):
    p = random.uniform(0.02, 0.95)
    C = (1 + p) ** 2 / (4 * p)
    g = random.uniform(1 + 1e-3, C - 1e-3)
    b = (1 - p) / 2; J = p * (C - g)
    lo, hi_ = b - math.sqrt(J), b + math.sqrt(J)
    # multiplier via finite difference
    for xf, branch in ((lo, "low"), (hi_, "high")):
        hstep = 1e-7 * max(1e-3, xf)
        der = (T(p, g, xf + hstep) - T(p, g, xf - hstep)) / (2 * hstep)
        check(abs(der - (1 - xf) / (p + xf)) < 1e-5 * max(1, der), f"multiplier at {branch}")
        check((der > 1) if branch == "low" else (der < 1), f"{branch} branch multiplier side")
    for x0 in [0.0, lo * 0.5, lo * 0.99, lo * 1.01, (lo + hi_) / 2, hi_ * 1.01, 0.999, 1.5]:
        x = x0
        xs_path = [x]
        for _ in range(20000):
            x = T(p, g, x)
            xs_path.append(x)
        mono = all(a <= c + 1e-15 for a, c in zip(xs_path, xs_path[1:])) or all(a >= c - 1e-15 for a, c in zip(xs_path, xs_path[1:]))
        check(mono, "path monotone (first step orders all)")
        if x0 < lo:
            check(abs(x) < 1e-9, f"x0<x- converges to 0 (p={p:.3f},g={g:.3f},x0={x0:.4f}) got {x}")
        else:
            check(abs(x - hi_) < 1e-6, f"x0>x- converges to x+ (p={p:.3f},g={g:.3f},x0={x0:.4f}) got {x} vs {hi_}")
# at the fold g = C: from above b -> b, from strictly below b -> 0
for p in [0.1, 0.25, 0.5, 0.8]:
    C = (1 + p) ** 2 / (4 * p); b = (1 - p) / 2
    for x0 in [b * 1.5, 0.99]:
        x = x0
        for _ in range(200000):
            x = T(p, C, x)
        check(x >= b - 1e-12 and x - b < 1e-4, f"fold from above -> b (p={p}) got {x}")
    for x0 in [b * 0.9, b * 0.5]:
        x = x0
        for _ in range(200000):
            x = T(p, C, x)
        check(x < 1e-9, f"fold from below -> 0 (p={p}) got {x}")
    # jump: high-branch mass limit and spread jump
    L0 = 4.0
    for eps in [1e-4, 1e-6, 1e-8]:
        g = C - eps
        hi_ = b + math.sqrt(p * (C - g))
        check(abs(L0 * hi_ - L0 * b) < 4 * L0 * math.sqrt(p * eps) + 1e-12, "high branch mass -> L0 b")
    H = 1.0
    half_before = H * C * p / (p + b)
    check(abs(half_before - H * (1 - b)) < 1e-12, "half-spread at fold = H(1-b)")
    check(H * C > H * (1 - b), "frozen half-spread HC exceeds H(1-b) for p<1")
note(f"checks={SECTION[_cur]}")

section("B4 dealer: numerical example and accuracy intervention")
I, L0, V, H = Q(1), Q(4), Q(4), Q(1)
p = I / L0
C = (1 + p) ** 2 / (4 * p)
b = (1 - p) / 2
check(C == Q(25, 16) and b == Q(3, 8), "C=25/16, b=3/8")
Gam = lambda q: V * (2 * q - 1) / (2 * H)
check(Gam(Q(7, 8)) == Q(3, 2) and Gam(Q(57, 64)) == Q(25, 16) and Gam(Q(1)) == 2, "table Gamma values")
for xx in (Q(1, 4), Q(1, 2)):
    check(Tq(p, Q(3, 2), xx) == xx, f"q=7/8 fixed point {xx}")
check(Tq(p, Q(3, 2), Q(0)) == 0, "q=7/8 zero fixed")
check(Tq(p, C, b) == b and Tq(p, C, Q(0)) == 0, "fold fixed points 0,3/8")
check(Tq(p, Q(2), Q(0)) == 0 and Q(2) > C, "q=1 freeze")
thr = lambda q, zz: q - (Q(1, 2) + H * zz / V)
check(thr(Q(1), C) == Q(7, 64) and thr(Q(1), Q(1)) == Q(1, 4), "intervention thresholds 7/64 and 1/4")
check(L0 * b == Q(3, 2), "fold mass loss 3/2")
# equivalence Gamma_eff < z <=> delta > threshold, randomized exact
for _ in range(500):
    Vv = Q(random.randint(1, 30), random.randint(1, 5)); Hv = Q(random.randint(1, 30), random.randint(1, 5))
    q = Q(random.randint(51, 100), 100); d = Q(random.randint(0, 100), 200); zz = Q(random.randint(1, 50), 10)
    lhs = Vv * (2 * (q - d) - 1) / (2 * Hv) < zz
    rhs = d > q - (Q(1, 2) + Hv * zz / Vv)
    check(lhs == rhs, "rescue equivalence")
# delta just above / below 7/64 for p=1/4: does a strictly attracting positive branch exist?
for dd, expect in ((Q(7, 64) + Q(1, 1000), True), (Q(7, 64), False), (Q(7, 64) - Q(1, 1000), False)):
    g = Gam(Q(1) - dd)
    pos = positive_fixed_points(sp.Rational(1, 4), sp.Rational(g.numerator, g.denominator))
    attracting = [r for r in pos if (1 - float(r)) / (0.25 + float(r)) < 1 - 1e-12]
    check(bool(attracting) == expect, f"delta={dd}: strictly attracting branch {bool(attracting)}")
for dd, expect in ((Q(1, 4) + Q(1, 1000), True), (Q(1, 4), False)):
    g = float(Gam(Q(1) - dd))
    x = 0.0
    for _ in range(5000):
        x = T(0.25, g, x)
    check((x > 0.1) == expect, f"delta={dd}: re-entry from zero {x > 0.1}")
note(f"checks={SECTION[_cur]}")

# ---------------------------------------------------------------------------
# C. Synchronized deleveraging
# ---------------------------------------------------------------------------
section("C1 cascade: balance sheet, spectrum, norm and sharp bound")
for _ in range(200):
    E = Q(random.randint(1, 50)); ell = Q(random.randint(11, 60), 10); d = Q(random.randint(0, 100), 100) * E
    check(ell * E - d - ell * (E - d) == (ell - 1) * d, "sales to restore leverage = (ell-1)d")
for Nn in range(2, 11):
    for rv in [0, 0.1, 0.25, 0.5, 0.9, 1.0]:
        W = (1 - rv) * np.eye(Nn) + rv * np.ones((Nn, Nn))
        ev = np.sort(np.linalg.eigvalsh(W))
        Mv = 1 + (Nn - 1) * rv
        check(abs(ev[-1] - Mv) < 1e-10, f"N={Nn},r={rv} top eigenvalue M")
        check(np.allclose(ev[:-1], 1 - rv) or (rv == 0 and np.allclose(ev, 1)), f"N={Nn},r={rv} N-1 eigenvalues 1-r")
        check(abs(np.abs(W).sum(1).max() - Mv) < 1e-12, "max abs row sum = M")
        check(np.allclose(W @ np.ones(Nn), Mv * np.ones(Nn)), "common mode")
        y = RNG.normal(size=Nn); y -= y.mean()
        check(np.allclose(W @ y, (1 - rv) * y), "zero-sum mode")
# exact symbolic spectrum for small N
rs = sp.symbols("r", nonnegative=True)
for Nn in range(2, 6):
    W = (1 - rs) * sp.eye(Nn) + rs * sp.ones(Nn, Nn)
    evs = W.eigenvals()
    check(sp.simplify(sum(mult for e, mult in evs.items() if sp.simplify(e - (1 - rs)) == 0) - (Nn - 1)) == 0, f"N={Nn} mult(1-r)=N-1")
    check(any(sp.simplify(e - (1 + (Nn - 1) * rs)) == 0 for e in evs), f"N={Nn} eigenvalue 1+(N-1)r")
# random seeds: cumulative loss bound and attainment; divergence when G>=1
for _ in range(300):
    Nn = random.randint(2, 12); rv = random.random(); a = random.uniform(0.01, 1.2)
    Mv = 1 + (Nn - 1) * rv; G = a * Mv
    W = (1 - rv) * np.eye(Nn) + rv * np.ones((Nn, Nn))
    sv = random.uniform(0.1, 2)
    x0 = RNG.uniform(-sv, sv, Nn)
    if G < 0.98:
        tot = np.zeros(Nn); xx = x0.copy()
        for _ in range(3000):
            tot += xx; xx = a * W @ xx
        check(np.all(tot <= sv / (1 - G) + 1e-9), "cumulative bound s/(1-G)")
        tot1 = np.zeros(Nn); xx = sv * np.ones(Nn)
        for _ in range(3000):
            tot1 += xx; xx = a * W @ xx
        check(np.allclose(tot1, sv / (1 - G), rtol=1e-8), "attained by common seed")
        check(max(abs(np.linalg.eigvals(a * W))) < 1, "spectral radius aM < 1")
    elif G >= 1:
        xx = sv * np.ones(Nn)
        for _ in range(50):
            check(np.all(xx >= sv - 1e-12), "common waves never below seed when G>=1")
            xx = a * W @ xx
note(f"checks={SECTION[_cur]}")

section("C2 cascade: radius, caps, robust solvency and separation")
for _ in range(2000):
    Nn = random.randint(2, 20); rv = Q(random.randint(0, 20), 20); al = Q(random.randint(1, 60), 40); ell = Q(random.randint(11, 60), 10)
    Mv = 1 + (Nn - 1) * rv; G = al * (ell - 1) * Mv
    check((G < 1) == (al < Q(1) / (ell - 1) / Mv), "radius equivalence")
    for zz in (Q(1), 1 - Q(random.randint(1, 9), 10)):
        check((G < zz) == (ell < 1 + zz / (al * Mv)), "leverage cap equivalence")
        check((G < zz) == (rv < (zz / (al * (ell - 1)) - 1) / (Nn - 1)), "overlap cap equivalence")
check(Q(1) / (1 + (5 - 1) * 1) == Q(1, 5), "full sync boundary is 1/N of diverse (N=5)")
# robust: sharp threshold G < 1 - s/E, worst seed is common seed
for _ in range(300):
    Nn = random.randint(2, 8); rv = random.random(); E = 1.0; sv = random.uniform(0.05, 0.9)
    Mv = 1 + (Nn - 1) * rv; thrG = 1 - sv / E
    for G, expect in ((thrG * 0.97, True), (thrG * 1.03, False)):
        a = G / Mv
        W = (1 - rv) * np.eye(Nn) + rv * np.ones((Nn, Nn))
        worst = -np.inf
        for trial in range(6):
            x0 = sv * np.ones(Nn) if trial == 0 else RNG.uniform(0, sv, Nn)
            tot = np.zeros(Nn); xx = x0.copy()
            for _ in range(4000):
                tot += xx; xx = a * W @ xx
                if tot.max() > 10 * E:
                    break
            worst = max(worst, tot.max())
            if trial > 0:
                check(tot.max() <= sv / (1 - G) + 1e-9 if G < 1 else True, "random seed no worse than common")
        check((E - worst > 0) == expect, f"robust threshold G={G:.4f} vs {thrG:.4f}")
# worked example N=3, E=1, ell=3, alpha=1/4, D_i=1/2, c=1/4
E, ell, al, Di, c, Nn = Q(1), Q(3), Q(1, 4), Q(1, 2), Q(1, 4), 3
s0 = max(Di - c, Q(0))
check(s0 == Q(1, 4), "net seed 1/4")
a = al * (ell - 1)


def waves_to_exhaust(rv, maxw=100):
    W = [[(1 - rv) * (i == j) + rv for j in range(Nn)] for i in range(Nn)]
    x = [s0] * Nn; tot = [Q(0)] * Nn; seq = []
    for w in range(1, maxw + 1):
        tot = [tt + xx for tt, xx in zip(tot, x)]; seq.append(x[0])
        if tot[0] >= E:
            return w, seq, tot[0]
        x = [a * sum(W[i][j] * x[j] for j in range(Nn)) for i in range(Nn)]
    return None, seq, tot[0]


for rv, Gexp, conv, conseq in ((Q(0), Q(1, 2), True, Q(1, 2)), (Q(1, 4), Q(3, 4), True, Q(0)), (Q(1, 2), Q(1), False, 4), (Q(1), Q(3, 2), False, 3)):
    G = a * (1 + (Nn - 1) * rv)
    check(G == Gexp, f"r={rv}: G={G}")
    check((G < 1) == conv, f"r={rv}: converges={conv}")
    if conv:
        check(E - s0 / (1 - G) == conseq, f"r={rv}: terminal equity {E - s0/(1-G)}")
        w, _, _ = waves_to_exhaust(rv, 200)
        check(w is None, f"r={rv}: no finite exhaustion")
    else:
        w, seq, tot = waves_to_exhaust(rv)
        check(w == conseq, f"r={rv}: exhaustion in {w} waves (claimed {conseq})")
        note(f"r={rv}: wave losses {[str(x) for x in seq]} cumulative {tot}")
_, seq, tot = waves_to_exhaust(Q(1))
check(seq == [Q(1, 4), Q(3, 8), Q(9, 16)] and tot == Q(19, 16), "r=1 losses 1/4,3/8,9/16 sum 19/16")
check(Q(1, 4) + Q(3, 8) < 1, "crosses equity during third round")
# interval 1/4 <= r < 1/2
for rv in [Q(k, 100) for k in range(0, 101)]:
    G = a * (1 + 2 * rv)
    check((G < 1) == (rv < Q(1, 2)), "convergence iff r<1/2")
    check((G < 1 - s0 / E) == (rv < Q(1, 4)), "robust solvency iff r<1/4")
# separation corollary witness (Lean lossWitness)
check(a < 1 - s0 / E and 1 <= a * (1 + (Nn - 1) * 1), "separation hypotheses non-vacuous")
check(a * 1 == Q(1, 2) and a * 3 == Q(3, 2), "gain 3 0 = 1/2, gain 3 1 = 3/2")
check(1 - Q(1, 4) / (1 - Q(1, 2)) > 0, "isolated terminal equity positive")
check(sum(Q(1, 4) * Q(3, 2) ** k for k in range(3)) >= 1, "three waves reach equity")
note(f"checks={SECTION[_cur]}")

print("\n=== SUMMARY ===")
for k, v in SECTION.items():
    print(f"  {v:6d}  {k}")
print(f"PASS {N_CHECKS} independent checks")
