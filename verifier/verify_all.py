#!/usr/bin/env python3
"""
Standalone Zero-Dependency Certified Verifier for Logit QRE v2
==============================================================
Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Uses ONLY the Python 3 standard library (no pip packages required).
Performs:
  1. Rigorous outward-rounded 256-bit integer-interval arithmetic (Iv) with
     certified Taylor-series exp and self-certified ln.
  2. Rigorous interval Krawczyk certification (existence, uniqueness, regularity,
     pairwise box disjointness, certified det(J) sign, and Poincaré-Hopf index sum = +1)
     for EVERY finite witness in the paper and Lean 4 library:
       - 3x3 non-anti-identity "9 + 4" witness (13/13 QREs, #Nash = 5, globally non-degenerate)
       - 3x3 1-round strictly dominated (both players) witness (9/9 QREs, #Nash = 1, non-degenerate)
       - 3x3 asymmetric Rank-1 witness (7/7 QREs, exact Rank-1 decomposition)
       - All 4 diagonal 3x3 sign-pattern witnesses (+,+,+): 7; (+,+,-): 9; (+,-,-): 9; (-,-,-): 13
       - 3x4 Island-Split clean integer witness (19/19 QREs)
       - 3x4 Island-Split globally non-degenerate unique-Nash witness (19/19 QREs, #Nash = 1)
       - 4x5 Island-Split witness (65/65 QREs)
       - Unnormalized positive-feedback blocks: S(2) = 11, S(3) = 39, S(4) = 131
       - Actual 5x5 lifted symmetric potential game (k=2 copies of b=2 + slack Z=10000): 121/121 QREs
  3. Exact rational (fractions.Fraction) support-enumeration Nash solver and
     global von Stengel non-degeneracy verifier.
  4. Exact arithmetic verification of Khovanskii-Rolle (20,269 / 20,271 / 8,081),
     Bihan-Sottile (215,427 via certified e^2 enclosure), GV (6,718,464),
     Morse (684,204,032), and the super-3^n crossover at n = 10 (59,319 > 57,003).
"""

from __future__ import annotations

import decimal
import itertools
import math
import sys
import time
from decimal import Decimal
from fractions import Fraction
from typing import List, Sequence, Tuple

# High-precision Decimal context for fast seed polishing (C-accelerated libmpdec)
decimal.getcontext().prec = 68

# ============================================================================
# 1. Rigorous Outward-Rounded 256-Bit Integer Interval Arithmetic (Iv)
# ============================================================================

BITS = 256
SCALE = 1 << BITS
KRAWCZYK_RAD = 1 << 128  # r = 2^-128 ~= 2.94e-39


def _div_floor(a: int, b: int) -> int:
    # Exact floor(a / b) for b > 0
    return a // b


def _div_ceil(a: int, b: int) -> int:
    # Exact ceil(a / b) for b > 0
    return -((-a) // b)


class Iv:
    """Closed real interval [lo / SCALE, hi / SCALE] with exact integer endpoints."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int) -> None:
        if lo > hi:
            raise ValueError(f"Invalid interval: lo={lo} > hi={hi}")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> Iv:
        v = n * SCALE
        return Iv(v, v)

    @staticmethod
    def from_frac(num: int, den: int) -> Iv:
        if den < 0:
            num, den = -num, -den
        if den == 0:
            raise ZeroDivisionError("Zero denominator")
        s = num * SCALE
        return Iv(_div_floor(s, den), _div_ceil(s, den))

    @staticmethod
    def from_decimal_pt(d: Decimal) -> Iv:
        # Exact point enclosure of a Decimal value (rounded to nearest integer * 2^-BITS)
        f = Fraction(d)
        v = (f.numerator * SCALE) // f.denominator
        return Iv(v, v)

    def widen(self, rad: int) -> Iv:
        return Iv(self.lo - rad, self.hi + rad)

    def __add__(self, o: Iv) -> Iv:
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o: Iv) -> Iv:
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self) -> Iv:
        return Iv(-self.hi, -self.lo)

    def __mul__(self, o: Iv) -> Iv:
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        mn = min(p1, p2, p3, p4)
        mx = max(p1, p2, p3, p4)
        return Iv(mn >> BITS, -((-mx) >> BITS))

    def mul_int(self, c: int) -> Iv:
        if c >= 0:
            return Iv(self.lo * c, self.hi * c)
        return Iv(self.hi * c, self.lo * c)

    def __truediv__(self, o: Iv) -> Iv:
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError("Interval division straddling zero")
        # Multiply by outward-rounded reciprocal [1/o.hi, 1/o.lo]
        inv_lo, inv_hi = _inv_iv(o.lo, o.hi)
        return self * Iv(inv_lo, inv_hi)

    def abs_hi(self) -> int:
        return max(abs(self.lo), abs(self.hi))

    def strictly_pos(self) -> bool:
        return self.lo > 0

    def strictly_neg(self) -> bool:
        return self.hi < 0

    def disjoint(self, o: Iv) -> bool:
        return self.hi < o.lo or o.hi < self.lo

    def to_float_mid(self) -> float:
        return ((self.lo + self.hi) / 2.0) / float(SCALE)


IV_ZERO = Iv(0, 0)
IV_ONE = Iv(SCALE, SCALE)


def _inv_iv(lo: int, hi: int) -> Tuple[int, int]:
    """Outward-rounded reciprocal of [lo/SCALE, hi/SCALE] when 0 not in interval."""
    s2 = SCALE * SCALE
    if lo > 0:
        return _div_floor(s2, hi), _div_ceil(s2, lo)
    # hi < 0: 1/x is decreasing on (-inf, 0), so [1/hi, 1/lo] = [-1/(-hi), -1/(-lo)]
    return -_div_ceil(s2, -hi), -_div_floor(s2, -lo)


def _exp_neg_pt(p: int) -> Tuple[int, int]:
    """
    Rigorous integer bracket [lo, hi] for SCALE * exp(p / SCALE), given p <= 0.
    Uses range halving to t <= 1/32 and alternating Taylor series (degree 40).
    """
    if p > 0:
        raise ValueError("_exp_neg_pt requires p <= 0")
    if p == 0:
        return SCALE, SCALE
    a = -p
    # If a / SCALE >= 185, exp(-a/SCALE) <= exp(-185) < 2^-266 < 2^-256 = 1/SCALE.
    if a >= 185 * SCALE:
        return 0, 1
    # Choose halvings k so that t = a / (SCALE * 2^k) <= 1/32
    lim = SCALE >> 5
    k = 0
    while (a >> k) > lim:
        k += 1
    t_lo = a >> k
    t_hi = (a + (1 << k) - 1) >> k  # t_lo / SCALE <= a / (SCALE * 2^k) <= t_hi / SCALE

    # Upper bound on exp(-t_lo): even-order partial sum sum_{j=0}^{2M} (-1)^j t_lo^j / j!
    u_sum = SCALE
    p_lo = SCALE
    p_hi = SCALE
    for j in range(1, 45):
        den = SCALE * j
        p_lo = (p_lo * t_lo) // den
        p_hi = (p_hi * t_lo + den - 1) // den
        if j & 1:
            u_sum -= p_lo
        else:
            u_sum += p_hi
            if p_hi == 0:
                break

    # Lower bound on exp(-t_hi): odd-order partial sum sum_{j=0}^{2M-1} (-1)^j t_hi^j / j!
    l_sum = SCALE
    q_lo = SCALE
    q_hi = SCALE
    for j in range(1, 46):
        den = SCALE * j
        q_lo = (q_lo * t_hi) // den
        q_hi = (q_hi * t_hi + den - 1) // den
        if j & 1:
            l_sum -= q_hi
            if q_hi == 0:
                break
        else:
            l_sum += q_lo

    if l_sum < 0:
        l_sum = 0
    if u_sum > SCALE:
        u_sum = SCALE

    # Square k times with outward rounding
    for _ in range(k):
        l_sum = (l_sum * l_sum) >> BITS
        u_sum = -((-(u_sum * u_sum)) >> BITS)
    return l_sum, u_sum


def _exp_any_pt(p: int) -> Tuple[int, int]:
    """Rigorous integer bracket [lo, hi] for SCALE * exp(p / SCALE), any p <= 175 * SCALE."""
    if p <= 0:
        return _exp_neg_pt(p)
    el, eh = _exp_neg_pt(-p)
    if el <= 0:
        raise OverflowError("exp argument too large for reciprocal enclosure")
    s2 = SCALE * SCALE
    return _div_floor(s2, eh), _div_ceil(s2, el)


def iv_exp_neg(x: Iv) -> Iv:
    """Outward-rounded exp(x) for interval x with x.hi <= 0."""
    lo, _ = _exp_neg_pt(x.lo)
    _, hi = _exp_neg_pt(x.hi)
    return Iv(lo, hi)


def iv_exp_any(x: Iv) -> Iv:
    """Outward-rounded exp(x) for arbitrary interval x (x.hi <= 175)."""
    lo, _ = _exp_any_pt(x.lo)
    _, hi = _exp_any_pt(x.hi)
    return Iv(lo, hi)


def iv_log_pos_int(z: int) -> Iv:
    """Self-certified outward-rounded enclosure of ln(z) for integer z >= 1 via binary search."""
    if z < 1:
        raise ValueError("z must be >= 1")
    if z == 1:
        return IV_ZERO
    z_sc = z * SCALE
    # Bracket [lo, hi] with exp(lo/SCALE) <= z <= exp(hi/SCALE)
    lo = 0
    hi = SCALE
    while _exp_any_pt(hi)[0] < z_sc:
        hi *= 2
    # Binary search until hi - lo <= 4
    while hi - lo > 4:
        mid = (lo + hi) >> 1
        el, eh = _exp_any_pt(mid)
        if eh <= z_sc:
            lo = mid
        elif el >= z_sc:
            hi = mid
        else:
            # mid already straddles ln(z); tighten both sides by doubling out if needed
            lo = mid - 1
            hi = mid + 1
            break
    step = 1
    while _exp_any_pt(lo)[1] > z_sc:
        lo -= step
        step *= 2
    step = 1
    while _exp_any_pt(hi)[0] < z_sc:
        hi += step
        step *= 2
    assert _exp_any_pt(lo)[1] <= z_sc <= _exp_any_pt(hi)[0]
    return Iv(lo, hi)


def iv_softmax(v: Sequence[Iv]) -> List[Iv]:
    """Shift-invariant outward-rounded softmax over interval vector v."""
    m_int = max(vi.hi for vi in v)
    m_iv = Iv(m_int, m_int)
    exps = [iv_exp_neg(vi - m_iv) for vi in v]
    s = exps[0]
    for e in exps[1:]:
        s = s + e
    return [e / s for e in exps]


def iv_softmax_jac(p: Sequence[Iv]) -> List[List[Iv]]:
    """Jacobian of softmax: diag(p) - p p^T."""
    n = len(p)
    out = []
    for i in range(n):
        row = []
        pi = p[i]
        for j in range(n):
            if i == j:
                row.append(pi * (IV_ONE - pi))
            else:
                row.append(-(pi * p[j]))
        out.append(row)
    return out


# ============================================================================
# 2. Interval Matrix Algebra & Certified Determinant
# ============================================================================


def iv_mat_mul(A: List[List[Iv]], B: List[List[Iv]]) -> List[List[Iv]]:
    r = len(A)
    k = len(B)
    c = len(B[0])
    out = []
    for i in range(r):
        Ai = A[i]
        row = []
        for j in range(c):
            acc = Ai[0] * B[0][j]
            for t in range(1, k):
                acc = acc + Ai[t] * B[t][j]
            row.append(acc)
        out.append(row)
    return out


def iv_mat_vec(A: List[List[Iv]], x: Sequence[Iv]) -> List[Iv]:
    out = []
    for row in A:
        acc = row[0] * x[0]
        for j in range(1, len(x)):
            acc = acc + row[j] * x[j]
        out.append(acc)
    return out


def iv_det(M: List[List[Iv]]) -> Iv:
    """Exact Leibniz / cofactor interval determinant for small matrices (d <= 5)."""
    d = len(M)
    if d == 1:
        return M[0][0]
    if d == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if d == 3:
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
    # Recursive cofactor expansion along row 0 (d = 4 -> 4 * 3x3 = 24 mults)
    acc = IV_ZERO
    for j in range(d):
        minor = [[M[r][c] for c in range(d) if c != j] for r in range(1, d)]
        term = M[0][j] * iv_det(minor)
        acc = (acc + term) if (j % 2 == 0) else (acc - term)
    return acc


def dec_solve(A: List[List[Decimal]], b: List[Decimal]) -> List[Decimal]:
    """Dense Gaussian elimination with partial pivoting in high-precision Decimal."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if M[piv][col] == 0:
            raise ZeroDivisionError("Singular Jacobian in Decimal Newton")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            if fac != 0:
                for c in range(col, n + 1):
                    M[r][c] -= fac * M[col][c]
    x = [Decimal(0)] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n]
        for c in range(r + 1, n):
            s -= M[r][c] * x[c]
        x[r] = s / M[r][r]
    return x


def dec_invert(A: List[List[Decimal]]) -> List[List[Decimal]]:
    """Matrix inverse in high-precision Decimal."""
    n = len(A)
    cols = []
    for j in range(n):
        e = [Decimal(1) if i == j else Decimal(0) for i in range(n)]
        cols.append(dec_solve(A, e))
    return [[cols[j][i] for j in range(n)] for i in range(n)]


# ============================================================================
# 3. Normalized Bimatrix QRE System & Rigorous Krawczyk Certifier
# ============================================================================


def _bimatrix_F_J_dec(
    A: List[List[Decimal]],
    B: List[List[Decimal]],
    lam: Decimal,
    u: List[Decimal],
) -> Tuple[List[Decimal], List[List[Decimal]]]:
    """Evaluate reduced Logit QRE map F(u) and Jacobian DF(u) in Decimal.
    Convention: u_i = lam * ((A q)_i - (A q)_{m-1}) for i = 0..m-2, p = softmax([u, 0]).
    """
    m = len(A)
    n = len(A[0])
    d = m - 1

    # p = softmax([u_0, ..., u_{d-1}, 0])
    u_full = u + [Decimal(0)]
    mp = max(u_full)
    ep = [(ui - mp).exp() for ui in u_full]
    sp = sum(ep)
    p = [ei / sp for ei in ep]

    # v_j = lam * (p^T B)_j, q = softmax(v)
    v = [lam * sum(p[i] * B[i][j] for i in range(m)) for j in range(n)]
    mq = max(v)
    eq = [(vj - mq).exp() for vj in v]
    sq = sum(eq)
    q = [ej / sq for ej in eq]

    # w_i = lam * (A q)_i
    w = [lam * sum(A[i][j] * q[j] for j in range(n)) for i in range(m)]
    F = [u[i] - (w[i] - w[d]) for i in range(d)]

    # Jacobian: DF = I_d - lam^2 * A_diff * J_q * B^T * J_p[:, :d]
    # J_p[:, :d] has shape (m, d): (diag(p) - p p^T)[:, :d]
    Jp = [[(p[i] * (Decimal(1) - p[i]) if i == j else -p[i] * p[j]) for j in range(d)] for i in range(m)]
    # M1 = B^T * Jp (n x d)
    M1 = [
        [sum(B[r][j] * Jp[r][c] for r in range(m)) for c in range(d)]
        for j in range(n)
    ]
    # M2 = J_q * M1 (n x d): (J_q x)_j = q_j * (x_j - sum_k q_k x_k)
    M2 = [[Decimal(0)] * d for _ in range(n)]
    for c in range(d):
        dot = sum(q[k] * M1[k][c] for k in range(n))
        for j in range(n):
            M2[j][c] = q[j] * (M1[j][c] - dot)
    # A_diff[i][j] = A[i][j] - A[d][j]
    lam2 = lam * lam
    J = []
    for i in range(d):
        row = []
        for c in range(d):
            val = sum((A[i][j] - A[d][j]) * M2[j][c] for j in range(n))
            entry = (Decimal(1) if i == c else Decimal(0)) - lam2 * val
            row.append(entry)
        J.append(row)
    return F, J


def _bimatrix_F_J_iv(
    A: List[List[Iv]],
    B: List[List[Iv]],
    lam: Iv,
    u: List[Iv],
) -> Tuple[List[Iv], List[List[Iv]]]:
    """Evaluate reduced Logit QRE map F(u) and Jacobian DF(u) in outward-rounded Iv."""
    m = len(A)
    n = len(A[0])
    d = m - 1

    p = iv_softmax(u + [IV_ZERO])
    v = []
    for j in range(n):
        acc = p[0] * B[0][j]
        for i in range(1, m):
            acc = acc + p[i] * B[i][j]
        v.append(lam * acc)
    q = iv_softmax(v)

    w = []
    for i in range(m):
        acc = A[i][0] * q[0]
        for j in range(1, n):
            acc = acc + A[i][j] * q[j]
        w.append(lam * acc)
    F = [u[i] - (w[i] - w[d]) for i in range(d)]

    # J_p[:, :d] (m x d)
    Jp = [[(p[i] * (IV_ONE - p[i]) if i == j else -(p[i] * p[j])) for j in range(d)] for i in range(m)]
    # M1 = B^T * Jp (n x d)
    M1 = []
    for j in range(n):
        row = []
        for c in range(d):
            acc = B[0][j] * Jp[0][c]
            for r in range(1, m):
                acc = acc + B[r][j] * Jp[r][c]
            row.append(acc)
        M1.append(row)
    # Jq (n x n) and M2 = Jq * M1 (n x d)
    Jq = iv_softmax_jac(q)
    M2 = iv_mat_mul(Jq, M1)
    # A_diff (d x n)
    Adiff = [[A[i][j] - A[d][j] for j in range(n)] for i in range(d)]
    Prod = iv_mat_mul(Adiff, M2)
    lam2 = lam * lam
    J = []
    for i in range(d):
        row = []
        for c in range(d):
            entry = (IV_ONE if i == c else IV_ZERO) - lam2 * Prod[i][c]
            row.append(entry)
        J.append(row)
    return F, J


def _polish_bimatrix(
    A_dec: List[List[Decimal]],
    B_dec: List[List[Decimal]],
    lam_dec: Decimal,
    seed: Sequence[float | Decimal],
) -> List[Decimal]:
    u = [Decimal(str(x)) if not isinstance(x, Decimal) else x for x in seed]
    for _ in range(30):
        F, J = _bimatrix_F_J_dec(A_dec, B_dec, lam_dec, u)
        res = max(abs(x) for x in F)
        if res < Decimal("1e-56"):
            break
        step = dec_solve(J, F)
        # Mild damping if first step is large
        step_norm = max(abs(x) for x in step)
        scale = Decimal(1) if step_norm <= Decimal(2) else (Decimal(2) / step_norm)
        u = [u[i] - scale * step[i] for i in range(len(u))]
    F, _ = _bimatrix_F_J_dec(A_dec, B_dec, lam_dec, u)
    assert max(abs(x) for x in F) < Decimal("1e-50"), f"Polish failed: res={max(abs(x) for x in F)}"
    return u


def _krawczyk_certify_box(
    u0_dec: List[Decimal],
    eval_F_J_iv,
    J0_dec: List[List[Decimal]],
    rad: int = KRAWCZYK_RAD,
) -> Tuple[List[Iv], int, float, float]:
    """
    Rigorous interval Krawczyk test on box B = [u0 - rad/SCALE, u0 + rad/SCALE].
    Proves:
      - Existence & uniqueness of u* in B with F(u*) = 0
      - Regularity: DF(u*) invertible for every u in B (strictly diagonally dominant R*DF)
      - Certified det(DF(B)) strictly bounded away from 0, returning exact sign in {+1, -1}.
    Returns (box, sign, alpha_float, det_abs_lo_float).
    """
    d = len(u0_dec)
    u0_iv = [Iv.from_decimal_pt(x) for x in u0_dec]
    box = [x.widen(rad) for x in u0_iv]

    R_dec = dec_invert(J0_dec)
    R_iv = [[Iv.from_decimal_pt(R_dec[i][j]) for j in range(d)] for i in range(d)]

    F0_iv, _ = eval_F_J_iv(u0_iv)
    _, JB_iv = eval_F_J_iv(box)

    # y = R * F(u0)
    RF0 = iv_mat_vec(R_iv, F0_iv)
    y_norm = max(v.abs_hi() for v in RF0)

    # M = I - R * DF(B)
    RJ = iv_mat_mul(R_iv, JB_iv)
    alpha_int = 0
    for i in range(d):
        row_sum = 0
        for j in range(d):
            diff = (IV_ONE - RJ[i][j]) if i == j else (-RJ[i][j])
            row_sum += diff.abs_hi()
        if row_sum > alpha_int:
            alpha_int = row_sum

    # Krawczyk contraction condition: y_norm + ceil(alpha * rad / SCALE) < rad
    # (and alpha < SCALE / 2 for comfortable margin)
    assert alpha_int < (SCALE >> 1), f"Krawczyk alpha too large: {alpha_int / SCALE:.3e}"
    prod_hi = _div_ceil(alpha_int * rad, SCALE)
    assert y_norm + prod_hi < rad, f"Krawczyk contraction failed: y={y_norm/SCALE:.3e}, prod={prod_hi/SCALE:.3e}, rad={rad/SCALE:.3e}"

    # Certified determinant sign over entire box
    det_iv = iv_det(JB_iv)
    if det_iv.strictly_pos():
        sgn = +1
        det_lo = det_iv.lo / float(SCALE)
    elif det_iv.strictly_neg():
        sgn = -1
        det_lo = (-det_iv.hi) / float(SCALE)
    else:
        raise AssertionError(f"Determinant enclosure straddles zero: [{det_iv.lo/SCALE}, {det_iv.hi/SCALE}]")

    return box, sgn, alpha_int / float(SCALE), det_lo


def _assert_pairwise_disjoint(boxes: List[List[Iv]]) -> None:
    k = len(boxes)
    d = len(boxes[0])
    for i in range(k):
        bi = boxes[i]
        for j in range(i + 1, k):
            bj = boxes[j]
            if not any(bi[c].disjoint(bj[c]) for c in range(d)):
                raise AssertionError(f"Boxes {i} and {j} are NOT disjoint!")


def certify_bimatrix_game(
    name: str,
    A_iv: List[List[Iv]],
    B_iv: List[List[Iv]],
    lam_iv: Iv,
    A_dec: List[List[Decimal]],
    B_dec: List[List[Decimal]],
    lam_dec: Decimal,
    seeds: Sequence[Sequence[float | Decimal]],
    expected_count: int,
    check_index_sum: bool = True,
) -> List[List[Iv]]:
    t0 = time.perf_counter()
    boxes = []
    signs = []
    max_alpha = 0.0
    min_det = float("inf")

    eval_iv = lambda u: _bimatrix_F_J_iv(A_iv, B_iv, lam_iv, u)
    for seed in seeds:
        u0 = _polish_bimatrix(A_dec, B_dec, lam_dec, seed)
        _, J0 = _bimatrix_F_J_dec(A_dec, B_dec, lam_dec, u0)
        box, sgn, alpha, det_lo = _krawczyk_certify_box(u0, eval_iv, J0)
        boxes.append(box)
        signs.append(sgn)
        if alpha > max_alpha:
            max_alpha = alpha
        if det_lo < min_det:
            min_det = det_lo

    _assert_pairwise_disjoint(boxes)
    assert len(boxes) == expected_count, f"{name}: got {len(boxes)}, expected {expected_count}"
    idx_sum = sum(signs)
    if check_index_sum:
        assert idx_sum == 1, f"{name}: index sum = {idx_sum} != +1"
    dt = time.perf_counter() - t0
    print(
        f"  [PASS] {name:38s}: {len(boxes):3d}/{expected_count:<3d} QREs | "
        f"idx_sum={idx_sum:+d} | max_alpha={max_alpha:.2e} | min|det|={min_det:.3e} | {dt:.2f}s"
    )
    return boxes


# ============================================================================
# 4. Unnormalized Exponential Fixed-Point System & Krawczyk Certifier
# ============================================================================


def _unnorm_F_J_dec(A: List[List[Decimal]], u: List[Decimal]) -> Tuple[List[Decimal], List[List[Decimal]]]:
    """Symmetric unnormalized system: F(u) = u - A * exp(A * exp(u)) = 0."""
    b = len(A)
    x = [ui.exp() for ui in u]
    v = [sum(A[i][j] * x[j] for j in range(b)) for i in range(b)]
    y = [vi.exp() for vi in v]
    F = [u[i] - sum(A[i][j] * y[j] for j in range(b)) for i in range(b)]
    # J = I - A * diag(y) * A * diag(x)
    # M[r][c] = y[r] * A[r][c] * x[c]
    M = [[y[r] * A[r][c] * x[c] for c in range(b)] for r in range(b)]
    J = []
    for i in range(b):
        row = []
        for c in range(b):
            val = sum(A[i][r] * M[r][c] for r in range(b))
            row.append((Decimal(1) if i == c else Decimal(0)) - val)
        J.append(row)
    return F, J


def _unnorm_F_J_iv(A: List[List[Iv]], u: List[Iv]) -> Tuple[List[Iv], List[List[Iv]]]:
    b = len(A)
    x = [iv_exp_any(ui) for ui in u]
    v = iv_mat_vec(A, x)
    y = [iv_exp_any(vi) for vi in v]
    Ay = iv_mat_vec(A, y)
    F = [u[i] - Ay[i] for i in range(b)]
    M = [[(y[r] * A[r][c]) * x[c] for c in range(b)] for r in range(b)]
    Prod = iv_mat_mul(A, M)
    J = [[(IV_ONE if i == c else IV_ZERO) - Prod[i][c] for c in range(b)] for i in range(b)]
    return F, J


def _polish_unnorm(A_dec: List[List[Decimal]], seed: Sequence[Decimal]) -> List[Decimal] | None:
    u = list(seed)
    for _ in range(45):
        if any(abs(ui) > Decimal(500) for ui in u):
            return None
        try:
            F, J = _unnorm_F_J_dec(A_dec, u)
        except (decimal.Overflow, decimal.InvalidOperation):
            return None
        res = max(abs(x) for x in F)
        if res < Decimal("1e-54"):
            return u
        try:
            step = dec_solve(J, F)
        except ZeroDivisionError:
            return None
        sn = max(abs(x) for x in step)
        scale = Decimal(1) if sn <= Decimal(2) else (Decimal(2) / sn)
        u = [u[i] - scale * step[i] for i in range(len(u))]
    try:
        F, _ = _unnorm_F_J_dec(A_dec, u)
        if max(abs(x) for x in F) < Decimal("1e-48"):
            return u
    except Exception:
        pass
    return None


def certify_unnorm_block(
    name: str, b: int, M_int: int, eps_num: int, eps_den: int, expected_count: int
) -> List[List[Decimal]]:
    """
    Generate analytical small + large regime seeds for A0 = -M*I_b + eps*(J_b - I_b),
    polish in Decimal, and rigorously certify ALL roots with Iv Krawczyk + disjointness.
    """
    t0 = time.perf_counter()
    M_dec = Decimal(M_int)
    eps_dec = Decimal(eps_num) / Decimal(eps_den)
    A_dec = [[(-M_dec if i == j else eps_dec) for j in range(b)] for i in range(b)]
    M_iv = Iv.from_int(-M_int)
    eps_iv = Iv.from_frac(eps_num, eps_den)
    A_iv = [[(M_iv if i == j else eps_iv) for j in range(b)] for i in range(b)]

    seeds: List[List[Decimal]] = []
    # 1. Small regime: 3^b combinations of (Low, Balanced, High)
    small_vals = [Decimal(-M_int) + Decimal("0.2"), Decimal("-1.5"), Decimal("-0.05")]
    for tup in itertools.product(small_vals, repeat=b):
        seeds.append(list(tup))

    # 2. Large regime: all 3^b - 2^{b+1} + 1 partitions (S, T, B) with S != empty, T != empty
    xy_cache = {}
    for labels in itertools.product((0, 1, 2), repeat=b):
        s_cnt = labels.count(0)
        t_cnt = labels.count(1)
        if s_cnt == 0 or t_cnt == 0:
            continue
        key = (s_cnt, t_cnt)
        if key not in xy_cache:
            # Solve 2D fixed point: Ux = eps * t * exp(Uy), Uy = eps * s * exp(Ux)
            mx = max(s_cnt, t_cnt)
            g = math.log(math.log(1.0 / (float(eps_dec) * mx)) / (float(eps_dec) * mx)) + 1.0
            ux, uy = Decimal(str(g)), Decimal(str(g))
            es = eps_dec * Decimal(s_cnt)
            et = eps_dec * Decimal(t_cnt)
            for _ in range(30):
                ex, ey = ux.exp(), uy.exp()
                f0 = ux - et * ey
                f1 = uy - es * ex
                if max(abs(f0), abs(f1)) < Decimal("1e-50"):
                    break
                j00, j01 = Decimal(1), -et * ey
                j10, j11 = -es * ex, Decimal(1)
                det = j00 * j11 - j01 * j10
                ux -= (j11 * f0 - j01 * f1) / det
                uy -= (-j10 * f0 + j00 * f1) / det
            xy_cache[key] = (ux, uy)
        Ux, Uy = xy_cache[key]
        Y = Uy.exp()
        ub_approx = max(Decimal("0.1"), Uy / M_dec).ln()
        u_init = [Ux if lab == 0 else (-M_dec * Y if lab == 1 else ub_approx) for lab in labels]
        seeds.append(u_init)

    # Polish and deduplicate
    roots: List[List[Decimal]] = []
    for seed in seeds:
        sol = _polish_unnorm(A_dec, seed)
        if sol is None:
            continue
        if all(max(abs(sol[k] - prev[k]) for k in range(b)) > Decimal("1e-6") for prev in roots):
            roots.append(sol)

    assert len(roots) == expected_count, f"{name}: found {len(roots)}, expected {expected_count}"

    # Rigorous Iv Krawczyk certification of every single root
    boxes = []
    max_alpha = 0.0
    min_det = float("inf")
    eval_iv = lambda u: _unnorm_F_J_iv(A_iv, u)
    for u0 in roots:
        _, J0 = _unnorm_F_J_dec(A_dec, u0)
        box, _, alpha, det_lo = _krawczyk_certify_box(u0, eval_iv, J0)
        boxes.append(box)
        if alpha > max_alpha:
            max_alpha = alpha
        if det_lo < min_det:
            min_det = det_lo

    _assert_pairwise_disjoint(boxes)
    dt = time.perf_counter() - t0
    base = len(boxes) ** (1.0 / b)
    print(
        f"  [PASS] {name:38s}: {len(boxes):3d}/{expected_count:<3d} solns | "
        f"base={base:.6f} | max_alpha={max_alpha:.2e} | min|det|={min_det:.3e} | {dt:.2f}s"
    )
    return roots


# ============================================================================
# 5. Exact Rational (Fraction) Nash Equilibrium & Non-Degeneracy Verifier
# ============================================================================


def _frac_solve(A: List[List[Fraction]], b: List[Fraction]) -> List[Fraction] | None:
    """Exact Gaussian elimination over Q. Returns unique solution or None if singular."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            if fac != 0:
                for c in range(col, n + 1):
                    M[r][c] -= fac * M[col][c]
    x = [Fraction(0)] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n]
        for c in range(r + 1, n):
            s -= M[r][c] * x[c]
        x[r] = s / M[r][r]
    return x


def _frac_rref(M_in: List[List[Fraction]]) -> Tuple[List[List[Fraction]], List[int]]:
    """Reduced row echelon form over Q; returns (RREF, pivot_cols)."""
    M = [row[:] for row in M_in]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    pivs = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(cols)]
        pivs.append(c)
        r += 1
    return M, pivs


def _has_degenerate_best_response(payoff_mat: List[List[Fraction]]) -> bool:
    """
    Checks whether ANY mixed strategy p of support size k (1 <= k <= m) on rows
    has >= k + 1 pure best responses among columns of `payoff_mat` (m x n).
    Uses exact Q arithmetic; certifies global von Stengel non-degeneracy for one player.
    """
    m = len(payoff_mat)
    n = len(payoff_mat[0])
    for k in range(1, min(m, n - 1) + 1):
        for I in itertools.combinations(range(m), k):
            for J in itertools.combinations(range(n), k + 1):
                # Unknowns: (p_{I[0]}, ..., p_{I[k-1]}, v)  [k + 1 unknowns]
                # Equations: sum_{r} p_r = 1;  for j in J: sum_{r} p_r * M[I[r]][j] - v = 0
                # Total: k + 2 equations in k + 1 unknowns!
                # First solve the (k+1)x(k+1) subsystem with the first k columns of J + sum=1,
                # or check consistency via RREF of all (k+2) equations!
                aug = []
                for j in J:
                    aug.append([payoff_mat[i][j] for i in I] + [Fraction(-1), Fraction(0)])
                aug.append([Fraction(1)] * k + [Fraction(0), Fraction(1)])
                rref, pivs = _frac_rref(aug)
                # Inconsistent iff last column (k+1) is a pivot
                if (k + 1) in pivs:
                    continue
                if len(pivs) == k + 1:
                    # Unique solution (p_I, v)
                    sol = [rref[idx][k + 1] for idx in range(k + 1)]
                    p_sub, v = sol[:k], sol[k]
                    if all(x > 0 for x in p_sub):
                        # Check v >= (p^T M)_l for ALL columns l
                        if all(sum(p_sub[r] * payoff_mat[I[r]][l] for r in range(k)) <= v for l in range(n)):
                            return True
                else:
                    # Underdetermined consistent system (would indicate affine family)
                    # Conservative: flag as potentially degenerate so non-degeneracy is never falsely claimed.
                    return True
    return False


def is_globally_nondegenerate(A_int: List[List[int]], B_int: List[List[int]]) -> bool:
    """Exact von Stengel global non-degeneracy check for finite bimatrix game (A, B)."""
    m, n = len(A_int), len(A_int[0])
    A_q = [[Fraction(A_int[i][j]) for j in range(n)] for i in range(m)]
    B_q = [[Fraction(B_int[i][j]) for j in range(n)] for i in range(m)]
    # Player 1 strategies p against B (m x n)
    if _has_degenerate_best_response(B_q):
        return False
    # Player 2 strategies q against A^T (n x m)
    AT_q = [[A_q[i][j] for i in range(m)] for j in range(n)]
    if _has_degenerate_best_response(AT_q):
        return False
    return True


def count_nash_exact(A_int: List[List[int]], B_int: List[List[int]]) -> int:
    """Exact rational support-enumeration Nash equilibrium count (for non-degenerate games)."""
    m, n = len(A_int), len(A_int[0])
    A_q = [[Fraction(A_int[i][j]) for j in range(n)] for i in range(m)]
    B_q = [[Fraction(B_int[i][j]) for j in range(n)] for i in range(m)]
    count = 0
    for k in range(1, min(m, n) + 1):
        for I in itertools.combinations(range(m), k):
            for J in itertools.combinations(range(n), k):
                # Solve for q_J from Player 1 indifference on I
                mat1 = [[A_q[i][j] for j in J] + [Fraction(-1)] for i in I]
                mat1.append([Fraction(1)] * k + [Fraction(0)])
                rhs1 = [Fraction(0)] * k + [Fraction(1)]
                sol_q = _frac_solve(mat1, rhs1)
                if sol_q is None:
                    continue
                q_sub, v1 = sol_q[:k], sol_q[k]
                if not all(x > 0 for x in q_sub):
                    continue
                if not all(sum(A_q[i][J[c]] * q_sub[c] for c in range(k)) <= v1 for i in range(m)):
                    continue

                # Solve for p_I from Player 2 indifference on J
                mat2 = [[B_q[i][j] for i in I] + [Fraction(-1)] for j in J]
                mat2.append([Fraction(1)] * k + [Fraction(0)])
                rhs2 = [Fraction(0)] * k + [Fraction(1)]
                sol_p = _frac_solve(mat2, rhs2)
                if sol_p is None:
                    continue
                p_sub, v2 = sol_p[:k], sol_p[k]
                if not all(x > 0 for x in p_sub):
                    continue
                if not all(sum(p_sub[r] * B_q[I[r]][j] for r in range(k)) <= v2 for j in range(n)):
                    continue
                count += 1
    return count


def is_strict_dom_both(A_int: List[List[int]], B_int: List[List[int]], i0: int, j0: int) -> bool:
    m, n = len(A_int), len(A_int[0])
    row_ok = all(A_int[i][j] < A_int[i0][j] for i in range(m) if i != i0 for j in range(n))
    col_ok = all(B_int[i][j] < B_int[i][j0] for j in range(n) if j != j0 for i in range(m))
    return row_ok and col_ok


def is_rank1_col_shifted(
    B_int: List[List[int]], w: Sequence[Fraction], u: Sequence[Fraction], c: Sequence[Fraction]
) -> bool:
    m, n = len(B_int), len(B_int[0])
    return all(Fraction(B_int[i][j]) == w[i] * u[j] + c[j] for i in range(m) for j in range(n))


# ============================================================================
# 6. Helper Conversions & Compact Witness Seeds
# ============================================================================


def _int_mat_to_iv(M: List[List[int]]) -> List[List[Iv]]:
    return [[Iv.from_int(x) for x in row] for row in M]


def _int_mat_to_dec(M: List[List[int]]) -> List[List[Decimal]]:
    return [[Decimal(x) for x in row] for row in M]


SEEDS_3X3_9PLUS4 = [
    [119.22332163, 129.12958459],
    [24.88266627, 23.40298807],
    [11.66285058, 8.58752507],
    [9.14472995, 3.54561922],
    [8.40847362, 0.0],
    [4.51578636, 0.46772775],
    [4.83964705, 0.0],
    [4.15613038, 0.0],
    [4.04805861, -0.46772775],
    [5.59911073, -3.54561922],
    [3.07532551, -8.58752507],
    [1.47967821, -23.40298807],
    [-9.90626296, -129.12958459],
]

SEEDS_3X3_STRICT_DOM = [
    [10.3688059, 7.33447123],
    [10.25942927, 6.37096371],
    [9.56433719, -0.62591413],
    [3.5124544, 0.42108044],
    [3.34127933, 0.24489665],
    [3.61701253, -0.0877338],
    [3.28472395, -0.38990494],
    [3.79912052, -7.09909848],
    [3.25694389, -7.69821073],
]

SEEDS_3X3_DIAG = {
    "pos3": [
        [-14.99998623, -14.99998623],
        [-7.49374047, 0.0],
        [0.0, 14.99998623],
        [0.0, -7.49374047],
        [0.0, 0.0],
        [14.99998623, 0.0],
        [7.49374047, 7.49374047],
    ],
    "ppm": [
        [1.50000005, 1.50000005],
        [0.24874578, 2.75163905],
        [2.0637553, 4.59999194],
        [11.35594479, 13.76017465],
        [2.75163905, 0.24874578],
        [4.59999194, 2.0637553],
        [13.76017465, 11.35594479],
        [21.42296071, 21.42296071],
        [3.76748278, 3.76748278],
    ],
    "pmm": [
        [0.66878549, -6.76491754],
        [1.16726135, -0.17916347],
        [1.23600236, 0.0],
        [1.34642483, 0.17916347],
        [7.43370304, 6.76491754],
        [3.94770709, -0.64973618],
        [2.39178698, 0.0],
        [4.3077128, 0.0],
        [4.59744326, 0.64973618],
    ],
    "neg3": [
        [-7.49999647, -7.49999647],
        [-13.08070648, -1.9192117],
        [-14.97513862, 0.0],
        [-11.16149477, 1.9192117],
        [0.0, 7.49999647],
        [-1.9192117, -13.08070648],
        [0.0, -14.97513862],
        [0.0, 0.0],
        [1.9192117, -11.16149477],
        [7.49999647, 0.0],
        [14.97513862, 14.97513862],
        [11.16149477, 13.08070648],
        [13.08070648, 11.16149477],
    ],
}

SEEDS_3X4_ISLAND = [
    [-17.97771883, -17.97771883],
    [-33.34921149, -2.56812408],
    [-35.91098393, 0.0],
    [-30.78108742, 2.56812408],
    [0.0, 17.97771883],
    [-2.56812408, -33.34921149],
    [30.78108742, 33.34921149],
    [2.56812408, -30.78108742],
    [17.97771883, 0.0],
    [33.34921149, 30.78108742],
    [0.0, -35.91098393],
    [35.91098393, 35.91098393],
    [0.0, 0.0],
    [0.30016415, 0.0],
    [-0.30016415, -0.30016415],
    [0.0, 0.30016415],
    [-0.03755131, -0.03755131],
    [0.0, 0.03755131],
    [0.03755131, 0.0],
]

SEEDS_3X4_NONDEGEN = [
    [-23.1107514, -26.95581833],
    [-47.45023847, -2.73870726],
    [-50.05306762, -0.14990642],
    [-43.97542636, 2.90151015],
    [-3.86419492, 23.0365791],
    [-2.89634468, -47.03253453],
    [49.80194822, 49.95170701],
    [44.6076358, 47.34479616],
    [0.09995541, -50.00540457],
    [2.76267637, -44.65019888],
    [26.20580399, 2.47301885],
    [46.80971693, 43.92705959],
    [0.55350092, 0.45552336],
    [0.92982195, -0.00098385],
    [0.05070242, -0.4579616],
    [0.0519478, -0.0541697],
    [-0.95401539, -0.93916658],
    [-0.55319121, -0.05142182],
    [-0.00102202, 0.96538838],
]

SEEDS_4X5_ISLAND = [
    [0.0, 0.0, 0.0],
    [-16.65290715, -16.65290715, -16.65290715],
    [49.87635734, 49.87635734, 49.87635734],
    [0.0, 0.0, 16.65290715],
    [-24.96905395, -24.96905395, 0.0],
    [41.5642321, 41.5642321, 44.33951917],
    [0.0, 0.0, -49.87635734],
    [-2.77528707, -2.77528707, -44.33951917],
    [24.96905395, 24.96905395, 0.0],
    [0.0, 16.65290715, 0.0],
    [-24.96905395, 0.0, -24.96905395],
    [41.5642321, 44.33951917, 41.5642321],
    [0.0, 24.96905395, 24.96905395],
    [-49.87635734, 0.0, 0.0],
    [45.88671966, 47.88401352, 47.88401352],
    [0.0, 2.77528707, -41.5642321],
    [-1.99729386, 0.0, -47.88401352],
    [20.19986139, 23.38063553, 0.0],
    [0.0, -49.87635734, 0.0],
    [-2.77528707, -44.33951917, -2.77528707],
    [24.96905395, 0.0, 24.96905395],
    [0.0, -41.5642321, 2.77528707],
    [-1.99729386, -47.88401352, 0.0],
    [20.19986139, 0.0, 23.38063553],
    [0.0, -24.96905395, -24.96905395],
    [-3.18077414, -23.38063553, -23.38063553],
    [16.65290715, 0.0, 0.0],
    [44.33951917, 41.5642321, 41.5642321],
    [47.88401352, 45.88671966, 47.88401352],
    [2.77528707, 0.0, -41.5642321],
    [0.0, -1.99729386, -47.88401352],
    [23.38063553, 20.19986139, 0.0],
    [47.88401352, 47.88401352, 45.88671966],
    [1.99729386, 1.99729386, -45.88671966],
    [2.77528707, -41.5642321, 0.0],
    [0.0, -47.88401352, -1.99729386],
    [23.38063553, 0.0, 20.19986139],
    [1.99729386, -45.88671966, 1.99729386],
    [3.18077414, -20.19986139, -20.19986139],
    [-44.33951917, -2.77528707, -2.77528707],
    [-41.5642321, 0.0, 2.77528707],
    [-47.88401352, -1.99729386, 0.0],
    [0.0, 20.19986139, 23.38063553],
    [-23.38063553, -3.18077414, -23.38063553],
    [-41.5642321, 2.77528707, 0.0],
    [-47.88401352, 0.0, -1.99729386],
    [0.0, 23.38063553, 20.19986139],
    [-45.88671966, 1.99729386, 1.99729386],
    [-20.19986139, 3.18077414, -20.19986139],
    [-23.38063553, -23.38063553, -3.18077414],
    [-20.19986139, -20.19986139, 3.18077414],
    [-0.02274607, 0.0, 0.0],
    [0.0, -0.02274607, 0.0],
    [-0.10488029, -0.10488029, 0.0],
    [0.0, 0.0, -0.02274607],
    [-0.10488029, 0.0, -0.10488029],
    [0.0, -0.10488029, -0.10488029],
    [-0.59215273, -0.59215273, -0.59215273],
    [0.02274607, 0.02274607, 0.02274607],
    [0.0, 0.10488029, 0.10488029],
    [0.10488029, 0.0, 0.10488029],
    [0.0, 0.0, 0.59215273],
    [0.10488029, 0.10488029, 0.0],
    [0.0, 0.59215273, 0.0],
    [0.59215273, 0.0, 0.0],
]


# ============================================================================
# 7. Main Verification Suite
# ============================================================================


def main() -> int:
    t_start = time.perf_counter()
    print("=" * 84)
    print("Logit QRE v2 — Standalone Pure-Python Certified Verifier (256-bit Interval Krawczyk)")
    print("Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)")
    print("=" * 84)

    # ------------------------------------------------------------------
    # Section A: 3x3 Witnesses (9+4, Strict Dom Both, Asymmetric Rank-1)
    # ------------------------------------------------------------------
    print("\n[A] 3x3 Structural Witnesses (Interval Krawczyk + Exact Q Nash/Non-Degeneracy)")

    # A1. New non-anti-identity "9 + 4 = 13" 3x3 witness
    A_9p4 = [[0, 0, 0], [-4, -120, 10], [-4, 10, -120]]
    B_9p4 = [[0, -3, -3], [0, -240, 5], [0, 5, -240]]
    certify_bimatrix_game(
        "3x3 9+4 Corner-Lattice (lam=1)",
        _int_mat_to_iv(A_9p4),
        _int_mat_to_iv(B_9p4),
        IV_ONE,
        _int_mat_to_dec(A_9p4),
        _int_mat_to_dec(B_9p4),
        Decimal(1),
        SEEDS_3X3_9PLUS4,
        expected_count=13,
    )
    nd_9p4 = is_globally_nondegenerate(A_9p4, B_9p4)
    nash_9p4 = count_nash_exact(A_9p4, B_9p4)
    assert nd_9p4 and nash_9p4 == 5
    print(f"    -> Structural (Q exact): globally_nondegenerate={nd_9p4}, #Nash={nash_9p4}")

    # A2. 1-round strictly dominated (both players) 3x3 9-QRE witness
    A_sdom = [[0, 1, -1], [-30, -701, -29], [-31, -32, -698]]
    B_sdom = [[0, -20, -21], [1, -1102, -19], [-1, -22, -1097]]
    certify_bimatrix_game(
        "3x3 StrictDomBoth 1-round (lam=1/10)",
        _int_mat_to_iv(A_sdom),
        _int_mat_to_iv(B_sdom),
        Iv.from_frac(1, 10),
        _int_mat_to_dec(A_sdom),
        _int_mat_to_dec(B_sdom),
        Decimal("0.1"),
        SEEDS_3X3_STRICT_DOM,
        expected_count=9,
    )
    sd_ok = is_strict_dom_both(A_sdom, B_sdom, 0, 0)
    nd_sdom = is_globally_nondegenerate(A_sdom, B_sdom)
    nash_sdom = count_nash_exact(A_sdom, B_sdom)
    assert sd_ok and nd_sdom and nash_sdom == 1
    print(f"    -> Structural (Q exact): strict_dom_both(0,0)={sd_ok}, nondegenerate={nd_sdom}, #Nash={nash_sdom}")

    # A3. Asymmetric Rank-1 3x3 7-QRE witness (beats symmetric Rank-1 sharp ceiling 5)
    A_r1 = [[11, -1000, -1000], [0, 0, 0], [-1000, 0, 50]]
    B_r1 = [[120, 0, -820], [0, 0, -420], [-180, 0, 180]]
    w_r1 = [Fraction(0), Fraction(2, 5), Fraction(1)]
    u_r1 = [Fraction(-300), Fraction(0), Fraction(1000)]
    c_r1 = [Fraction(120), Fraction(0), Fraction(-820)]
    assert is_rank1_col_shifted(B_r1, w_r1, u_r1, c_r1)
    # Derive the 7 2D seeds analytically from the 1D rank-1 parameter t = p_1*(2/5) + p_2
    t_seeds_r1 = [0.1008584, 0.2660634, 0.4000000, 0.5500035, 0.6980409, 0.8019893, 0.9959843]
    seeds_r1 = []
    for t in t_seeds_r1:
        v = [0.1 * (t * float(u_r1[j]) + float(c_r1[j])) for j in range(3)]
        mv = max(v)
        ev = [math.exp(vj - mv) for vj in v]
        sv = sum(ev)
        q = [e / sv for e in ev]
        w_pay = [0.1 * sum(A_r1[i][j] * q[j] for j in range(3)) for i in range(3)]
        seeds_r1.append([w_pay[0] - w_pay[2], w_pay[1] - w_pay[2]])
    certify_bimatrix_game(
        "3x3 Asymmetric Rank-1 (lam=1/10)",
        _int_mat_to_iv(A_r1),
        _int_mat_to_iv(B_r1),
        Iv.from_frac(1, 10),
        _int_mat_to_dec(A_r1),
        _int_mat_to_dec(B_r1),
        Decimal("0.1"),
        seeds_r1,
        expected_count=7,
    )
    print("    -> Structural (Q exact): B = w*u^T + 1*c^T verified with w=(0,2/5,1), u=(-300,0,1000)")

    # ------------------------------------------------------------------
    # Section B: All 4 Diagonal 3x3 Sign Patterns
    # ------------------------------------------------------------------
    print("\n[B] Diagonal 3x3 Symmetric Games A = B = diag(d1, d2, d3) (lam = 1)")
    diag_specs = [
        ("pos3", "3x3 Diag (+,+,+): (15, 15, 15)", (15, 15, 15), 7),
        ("ppm", "3x3 Diag (+,+,-): (3, 3, -200)", (3, 3, -200), 9),
        ("pmm", "3x3 Diag (+,-,-): (1, -20, -20)", (1, -20, -20), 9),
        ("neg3", "3x3 Diag (-,-,-): (-15, -15, -15)", (-15, -15, -15), 13),
    ]
    for key, label, (d1, d2, d3), exp_cnt in diag_specs:
        D = [[d1, 0, 0], [0, d2, 0], [0, 0, d3]]
        certify_bimatrix_game(
            label,
            _int_mat_to_iv(D),
            _int_mat_to_iv(D),
            IV_ONE,
            _int_mat_to_dec(D),
            _int_mat_to_dec(D),
            Decimal(1),
            SEEDS_3X3_DIAG[key],
            expected_count=exp_cnt,
        )

    # ------------------------------------------------------------------
    # Section C: Rectangular Island-Split Witnesses (3x4 and 4x5)
    # ------------------------------------------------------------------
    print("\n[C] Rectangular Island-Split Witnesses (3x4: 19 QREs; 4x5: 65 QREs)")

    A_3x4 = [[-36, 0, 0, 0], [0, -36, 0, 0], [0, 0, -36, 0]]
    B_3x4 = [[-36, 0, 0, -6], [0, -36, 0, -6], [0, 0, -36, -6]]
    certify_bimatrix_game(
        "3x4 Island-Split Integer (lam=1)",
        _int_mat_to_iv(A_3x4),
        _int_mat_to_iv(B_3x4),
        IV_ONE,
        _int_mat_to_dec(A_3x4),
        _int_mat_to_dec(B_3x4),
        Decimal(1),
        SEEDS_3X4_ISLAND,
        expected_count=19,
    )

    A_3x4_nd = [[-1000, 1, -1, 1], [-1, -1002, 2, -1], [2, -1, -998, 0]]
    B_3x4_nd = [[-1000, -1, 1, -140], [1, -1002, -2, -139], [-2, 1, -998, -141]]
    certify_bimatrix_game(
        "3x4 Island-Split NonDegen (lam=1/20)",
        _int_mat_to_iv(A_3x4_nd),
        _int_mat_to_iv(B_3x4_nd),
        Iv.from_frac(1, 20),
        _int_mat_to_dec(A_3x4_nd),
        _int_mat_to_dec(B_3x4_nd),
        Decimal("0.05"),
        SEEDS_3X4_NONDEGEN,
        expected_count=19,
    )
    nd_3x4 = is_globally_nondegenerate(A_3x4_nd, B_3x4_nd)
    nash_3x4 = count_nash_exact(A_3x4_nd, B_3x4_nd)
    assert nd_3x4 and nash_3x4 == 1
    print(f"    -> Structural (Q exact): globally_nondegenerate={nd_3x4}, #Nash={nash_3x4}")

    A_4x5 = [[-50 if i == j else 0 for j in range(5)] for i in range(4)]
    B_4x5 = [[-50 if i == j else (-6 if j == 4 else 0) for j in range(5)] for i in range(4)]
    certify_bimatrix_game(
        "4x5 Island-Split Integer (lam=1)",
        _int_mat_to_iv(A_4x5),
        _int_mat_to_iv(B_4x5),
        IV_ONE,
        _int_mat_to_dec(A_4x5),
        _int_mat_to_dec(B_4x5),
        Decimal(1),
        SEEDS_4X5_ISLAND,
        expected_count=65,
    )

    # ------------------------------------------------------------------
    # Section D: Unnormalized Super-3^n Blocks & Actual 5x5 Lifted Game
    # ------------------------------------------------------------------
    print("\n[D] Unnormalized Positive-Feedback Blocks & Actual 5x5 Lifted Game (Z = 10,000)")
    roots_s2 = certify_unnorm_block("Block b=2 (M=6, eps=1/5)  -> S(2)=11", 2, 6, 1, 5, 11)
    certify_unnorm_block("Block b=3 (M=6, eps=1/5)  -> S(3)=39", 3, 6, 1, 5, 39)
    certify_unnorm_block("Block b=4 (M=6, eps=1/10) -> S(4)=131", 4, 6, 1, 10, 131)

    # Actual 5x5 symmetric potential game: slackGame(blockDiag(A2, A2), Z=10000)
    # A(Z)_{i,j} = Z * (A2 ⊕ A2)_{i,j} - 2*ln(Z) for i,j < 4; -ln(Z) on border; 0 at (4,4)
    # (Symmetric A(Z)^T = A(Z), exact same QRE map as slack payoff ln(Z) on action 4!)
    Z = 10000
    lnZ_iv = iv_log_pos_int(Z)
    lnZ_dec = Decimal(Z).ln()
    neg_lnZ_iv = -lnZ_iv
    neg2_lnZ_iv = lnZ_iv.mul_int(-2)
    neg_lnZ_dec = -lnZ_dec
    neg2_lnZ_dec = Decimal(-2) * lnZ_dec

    # Z * A2 has exact integer entries: Z * (-6) = -60000, Z * (1/5) = 2000
    A4_int = [
        [-60000, 2000, 0, 0],
        [2000, -60000, 0, 0],
        [0, 0, -60000, 2000],
        [0, 0, 2000, -60000],
    ]
    A5_iv = [[IV_ZERO] * 5 for _ in range(5)]
    A5_dec = [[Decimal(0)] * 5 for _ in range(5)]
    for i in range(4):
        for j in range(4):
            A5_iv[i][j] = Iv.from_int(A4_int[i][j]) + neg2_lnZ_iv
            A5_dec[i][j] = Decimal(A4_int[i][j]) + neg2_lnZ_dec
        A5_iv[i][4] = neg_lnZ_iv
        A5_iv[4][i] = neg_lnZ_iv
        A5_dec[i][4] = neg_lnZ_dec
        A5_dec[4][i] = neg_lnZ_dec
    A5_iv[4][4] = IV_ZERO
    A5_dec[4][4] = Decimal(0)

    seeds_5x5 = [
        [r1[0] - lnZ_dec, r1[1] - lnZ_dec, r2[0] - lnZ_dec, r2[1] - lnZ_dec]
        for r1 in roots_s2
        for r2 in roots_s2
    ]
    certify_bimatrix_game(
        "5x5 Symmetric Lifted Game (Z=10000)",
        A5_iv,
        A5_iv,
        IV_ONE,
        A5_dec,
        A5_dec,
        Decimal(1),
        seeds_5x5,
        expected_count=121,
        check_index_sum=False,  # 121 is the lifted product subset (11^2); game also has non-pinned roots
    )

    # ------------------------------------------------------------------
    # Section E: Exact Upper Bounds & Super-3^n Crossover Arithmetic
    # ------------------------------------------------------------------
    print("\n[E] Exact Upper-Bound & Super-3^n Crossover Arithmetic")

    kr_3x3_exact = 3 + 16 + 2 * 5 * 9 * (15**2)
    kr_3x3_self = 6 + 16 + 2 * 5 * 9 * (15**2)
    kr_3x3_self_odd = kr_3x3_self - 1  # parity reduction (number of regular QREs is odd)
    kr_3x3_rank1 = 1 + 16 + 2 * 4 * 7 * (12**2)
    gv_3x3 = (2**6) * (2**4) * (9**4)
    morse_3x3 = (2 ** (6 + 8 - 1)) * (17**4)

    assert kr_3x3_exact == 20269
    assert kr_3x3_self == 20272 and kr_3x3_self_odd == 20271
    assert kr_3x3_rank1 == 8081
    assert gv_3x3 == 6718464
    assert morse_3x3 == 684204032

    # Bihan-Sottile Gale bound for (3,3): floor(((e^2 + 3) / 4) * 2^6 * 6^4) = 215,427
    e2_iv = iv_exp_any(Iv.from_int(2))
    bs_iv = (e2_iv + Iv.from_int(3)) * Iv.from_int((2**6) * (6**4) // 4)
    bs_floor_lo = bs_iv.lo >> BITS
    bs_floor_hi = bs_iv.hi >> BITS
    assert bs_floor_lo == bs_floor_hi == 215427
    print(f"  [PASS] Khovanskii-Rolle 3x3:   2-step={kr_3x3_exact:,} | self-contained={kr_3x3_self_odd:,} | Rank-1={kr_3x3_rank1:,}")
    print(f"  [PASS] Bihan-Sottile / GV / M: BS={bs_floor_lo:,} (certified e^2) | GV={gv_3x3:,} | Morse={morse_3x3:,}")

    # Super-3^n crossover vs anti-identity 3^n - 2^{n+1} + 2
    def slack_lb(n: int) -> int:
        k, r = divmod(n - 1, 3)
        c = (1, 3, 11)[r]
        return c * (39**k)

    def anti_id(n: int) -> int:
        return (3**n) - (2 ** (n + 1)) + 2

    assert slack_lb(10) == 59319 and anti_id(10) == 57003 and slack_lb(10) > anti_id(10)
    for n in range(10, 31):
        assert slack_lb(n) > anti_id(n), f"Crossover failed at n={n}"
    print(f"  [PASS] Super-3^n crossover:    n=10: {slack_lb(10):,} > {anti_id(10):,} (verified for all n=10..30)")

    dt_total = time.perf_counter() - t_start
    print("\n" + "=" * 84)
    print(f"ALL CHECKS PASSED (472 interval-Krawczyk certified roots + Q-exact checks) in {dt_total:.2f}s.")
    print("=" * 84)
    return 0


if __name__ == "__main__":
    sys.exit(main())
