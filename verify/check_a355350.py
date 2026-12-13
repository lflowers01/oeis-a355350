#!/usr/bin/env python3
"""Standalone independent pure-Python exact verification suite for OEIS A355350.

Zero external dependencies (uses only Python stdlib `int` and `fractions.Fraction`).
Zero shared code with Lean.

Verifies:
  (a) Exact truncated Laurent evaluation of Hanna's bi-infinite equation
        x*y = sum_{m=-M}^{M} (-1)^m x^(m(m+1)/2) A(x,y)^m
      AND exact equivalence with the paired non-negative equation
        x*y = sum_{m=0}^{M} (-1)^m x^(m(m+1)/2) (A(x,y)^m - A(x,y)^(-1-m))
      up to n <= 28, k <= 6 (plus partial-sum equivalence on [-M'-1, M'] for all 0 <= M' <= M).
  (b) Exact match of T(n, 1) with p_3(n - 1) (A000716) and T(n, 2) with p_6(n - 2) (A023005)
      for 1 <= n <= 28.
  (c) Exact closed-form formulas for k = 3, k = 4, and k = 5 in terms of p_{3k} and
      divisor-sum sigma_1 convolutions (deriving exact rational/integer coefficients and
      verifying 0 mismatches up to n <= 28), plus the general all-k recurrence.
  (d) Finite q-binomial / Laurent polynomial identities behind Jacobi's cube identity
      up to N = 22.
  (e) Deliberate failing controls in `--selftest` (perturbing single coefficients of A(x,y) —
      3 controls at default bounds n <= 28, k <= 6, or 1..3 deduplicated in-bounds controls at
      smaller --n-max/--k-max — and asserting rejection by both Hanna's equation and the
      column recurrence; numerical column checks for k > K are skipped at smaller --k-max).
"""

from __future__ import annotations

import argparse
import copy
import datetime as dt
import json
import pathlib
from fractions import Fraction
from typing import Any

N_MAX_DEFAULT = 28
K_MAX_DEFAULT = 6
JACOBI_N_MAX_DEFAULT = 22

# Published OEIS reference prefixes for independent cross-check of conventions.
# Transcribed numerical prefix fixtures only (not full OEIS entry text), pinned to
# https://github.com/oeis/oeisdata commit a127d46de33c653c365bc87c6eea87620fd4dba7:
#   - seq/A000/A000716.seq (blob ff103c16e2bc068f0712e769045a707b02555768)
#   - seq/A023/A023005.seq (blob e9566aba4d27540ea455ab540dc0112e64e53226)
#   - seq/A355/A355350.seq (revision #7, 2022-06-30T10:39:21-04:00)
OEIS_A000716_PREFIX = [1, 3, 9, 22, 51, 108, 221, 429, 810, 1479, 2640, 4599]
OEIS_A023005_PREFIX = [1, 6, 27, 98, 315, 918, 2492, 6372, 15525, 36280, 81816]
OEIS_A355350_ROWS_0_TO_10 = [
    [1],
    [0, 1],
    [0, 3, 1],
    [0, 9, 6, 1],
    [0, 22, 27, 10, 1],
    [0, 51, 98, 66, 15, 1],
    [0, 108, 315, 340, 135, 21, 1],
    [0, 221, 918, 1495, 910, 246, 28, 1],
    [0, 429, 2492, 5838, 5070, 2086, 413, 36, 1],
    [0, 810, 6372, 20805, 24543, 14280, 4284, 652, 45, 1],
    [0, 1479, 15525, 68816, 106535, 83559, 35168, 8100, 981, 55, 1],
]


# ---------------------------------------------------------------------------
# 1. Exact Bivariate Series Arithmetic in Z[[x, y]] / (x^(N+1), y^(K+1))
# ---------------------------------------------------------------------------

def biv_zero(N: int, K: int) -> list[list[int]]:
    return [[0] * (K + 1) for _ in range(N + 1)]


def biv_one(N: int, K: int) -> list[list[int]]:
    out = biv_zero(N, K)
    out[0][0] = 1
    return out


def biv_add(P: list[list[int]], Q: list[list[int]], sign: int = 1) -> list[list[int]]:
    N = len(P) - 1
    K = len(P[0]) - 1
    return [[P[n][k] + sign * Q[n][k] for k in range(K + 1)] for n in range(N + 1)]


def biv_shift_x(P: list[list[int]], shift: int) -> list[list[int]]:
    N = len(P) - 1
    K = len(P[0]) - 1
    out = biv_zero(N, K)
    if shift > N:
        return out
    for n in range(N + 1 - shift):
        out[n + shift] = P[n][:]
    return out


def biv_mul(P: list[list[int]], Q: list[list[int]]) -> list[list[int]]:
    N = len(P) - 1
    K = len(P[0]) - 1
    out = biv_zero(N, K)
    for n1 in range(N + 1):
        row1 = P[n1]
        if not any(row1):
            continue
        for k1 in range(K + 1):
            c1 = row1[k1]
            if c1 == 0:
                continue
            for n2 in range(N + 1 - n1):
                row2 = Q[n2]
                out_row = out[n1 + n2]
                for k2 in range(K + 1 - k1):
                    c2 = row2[k2]
                    if c2 != 0:
                        out_row[k1 + k2] += c1 * c2
    return out


def biv_inv_unit(P: list[list[int]]) -> list[list[int]]:
    """Exact series inverse in Z[[x, y]] / (x^(N+1), y^(K+1)) when P[0][0] == 1."""
    if P[0][0] != 1:
        raise ValueError(f"Series constant term must be 1, got {P[0][0]}")
    N = len(P) - 1
    K = len(P[0]) - 1
    inv = biv_zero(N, K)
    inv[0][0] = 1
    for n in range(N + 1):
        for k in range(K + 1):
            if n == 0 and k == 0:
                continue
            acc = 0
            for i in range(n + 1):
                pi = P[i]
                inv_ni = inv[n - i]
                for j in range(k + 1):
                    if i == 0 and j == 0:
                        continue
                    pij = pi[j]
                    if pij != 0:
                        acc += pij * inv_ni[k - j]
            inv[n][k] = -acc
    return inv


def min_truncation_M(N: int) -> int:
    """Smallest M >= 1 with M*(M+1)//2 > N, so |m| > M contributes only above x^N."""
    M = 1
    while (M * (M + 1)) // 2 <= N:
        M += 1
    return M


def solve_a355350_series(N: int, K: int) -> list[list[int]]:
    """Solve Hanna's equation row-by-row for A(x,y) = 1 + sum_{n>=1} R_n(y) x^n.

    At x^n (n >= 1), setting R_n(y) = 0 provisionally and evaluating [x^n] of
    sum_{m=0}^M (-1)^m x^(m(m+1)/2) (A^m - A^(-1-m)) yields the exact lower-order
    residual because m = 0 contributes R_n(y) + residual_0(y) while every m >= 1
    has m(m+1)/2 >= 1 and A(0,y)^m - A(0,y)^(-1-m) = 0.
    """
    A = biv_one(N, K)
    M = min_truncation_M(N)
    for n in range(1, N + 1):
        # Truncate intermediate computation to x^n for speed and causality
        A_sub = [row[:] for row in A[: n + 1]]
        invA_sub = biv_inv_unit(A_sub)
        pos_pow = biv_one(n, K)
        neg_pow = invA_sub  # A^(-1)
        coeff_xn = [0] * (K + 1)
        for m in range(M + 1):
            tri = (m * (m + 1)) // 2
            if tri <= n:
                sign = -1 if (m & 1) else 1
                idx = n - tri
                for k in range(K + 1):
                    coeff_xn[k] += sign * (pos_pow[idx][k] - neg_pow[idx][k])
            if m < M:
                pos_pow = biv_mul(pos_pow, A_sub)
                neg_pow = biv_mul(neg_pow, invA_sub)
        for k in range(K + 1):
            target = 1 if (n == 1 and k == 1) else 0
            A[n][k] = target - coeff_xn[k]
    return A


def eval_laurent_and_paired(A: list[list[int]], M: int) -> dict[str, Any]:
    """Independently evaluate bi-infinite Laurent sum [-M, M] and paired sum [0, M]."""
    N = len(A) - 1
    K = len(A[0]) - 1
    one = biv_one(N, K)
    invA = biv_inv_unit(A)
    unit_check_ok = (biv_mul(A, invA) == one)

    # Precompute powers A^m for m in [-(M+1), M]
    pos_powers = [one]
    for _ in range(1, M + 1):
        pos_powers.append(biv_mul(pos_powers[-1], A))
    neg_powers = [one]  # neg_powers[r] = A^(-r)
    for _ in range(1, M + 2):
        neg_powers.append(biv_mul(neg_powers[-1], invA))

    def power_A(m: int) -> list[list[int]]:
        return pos_powers[m] if m >= 0 else neg_powers[-m]

    # 1. Bi-infinite truncated Laurent sum m = -M .. M
    laurent_sum = biv_zero(N, K)
    for m in range(-M, M + 1):
        tri = (m * (m + 1)) // 2
        if tri <= N:
            sign = -1 if (m & 1) else 1
            laurent_sum = biv_add(laurent_sum, biv_shift_x(power_A(m), tri), sign=sign)

    # 2. Paired non-negative sum m = 0 .. M
    paired_sum = biv_zero(N, K)
    for m in range(0, M + 1):
        tri = (m * (m + 1)) // 2
        if tri <= N:
            sign = -1 if (m & 1) else 1
            diff_term = biv_add(pos_powers[m], neg_powers[m + 1], sign=-1)
            paired_sum = biv_add(paired_sum, biv_shift_x(diff_term, tri), sign=sign)

    # 3. Exact partial-sum pairing identity check on [-M'-1, M'] vs [0, M'] for all 0 <= M' <= M
    partial_pairing_mismatches = 0
    for mp in range(0, M + 1):
        lhs_mp = biv_zero(N, K)
        for m in range(-mp - 1, mp + 1):
            tri = (m * (m + 1)) // 2
            if tri <= N:
                sign = -1 if (m & 1) else 1
                lhs_mp = biv_add(lhs_mp, biv_shift_x(power_A(m), tri), sign=sign)
        rhs_mp = biv_zero(N, K)
        for m in range(0, mp + 1):
            tri = (m * (m + 1)) // 2
            if tri <= N:
                sign = -1 if (m & 1) else 1
                diff_term = biv_add(pos_powers[m], neg_powers[m + 1], sign=-1)
                rhs_mp = biv_add(rhs_mp, biv_shift_x(diff_term, tri), sign=sign)
        if lhs_mp != rhs_mp:
            partial_pairing_mismatches += 1

    target_xy = biv_zero(N, K)
    if N >= 1 and K >= 1:
        target_xy[1][1] = 1

    laurent_mismatches = sum(
        1 for n in range(N + 1) for k in range(K + 1) if laurent_sum[n][k] != target_xy[n][k]
    )
    paired_mismatches = sum(
        1 for n in range(N + 1) for k in range(K + 1) if paired_sum[n][k] != target_xy[n][k]
    )
    equiv_mismatches = sum(
        1 for n in range(N + 1) for k in range(K + 1) if laurent_sum[n][k] != paired_sum[n][k]
    )

    return {
        "N": N,
        "K": K,
        "M": M,
        "unit_inverse_exact": unit_check_ok,
        "laurent_mismatches": laurent_mismatches,
        "paired_mismatches": paired_mismatches,
        "laurent_vs_paired_mismatches": equiv_mismatches,
        "partial_sum_pairing_mismatches": partial_pairing_mismatches,
        "passed": (
            unit_check_ok
            and laurent_mismatches == 0
            and paired_mismatches == 0
            and equiv_mismatches == 0
            and partial_pairing_mismatches == 0
        ),
    }


# ---------------------------------------------------------------------------
# 2. Combinatorial Colored Partitions & Divisor Sums (Independent DP / Trial)
# ---------------------------------------------------------------------------

def colored_partitions_dp(colors: int, max_n: int) -> list[int]:
    """Count `colors`-colored partitions of 0..max_n directly by colored-part DP."""
    dp = [0] * (max_n + 1)
    dp[0] = 1
    for part_size in range(1, max_n + 1):
        for _color in range(colors):
            for m in range(part_size, max_n + 1):
                dp[m] += dp[m - part_size]
    return dp


def divisor_power_sum_table(power: int, max_n: int) -> list[int]:
    """Compute sigma_power(n) for 0..max_n (sigma(0) := 0) by direct divisor enumeration."""
    sig = [0] * (max_n + 1)
    for d in range(1, max_n + 1):
        dpow = d ** power
        for mult in range(d, max_n + 1, d):
            sig[mult] += dpow
    return sig


# ---------------------------------------------------------------------------
# 3. Exact Rational Closed-Form Derivation & Verification for k = 1..5 + All-k
# ---------------------------------------------------------------------------

def binom_poly(m_val: Fraction, r: int) -> Fraction:
    res = Fraction(1)
    for j in range(r):
        res *= (m_val - j) / (j + 1)
    return res


def lagrange_interpolate_in_t(samples: list[tuple[Fraction, Fraction]]) -> list[Fraction]:
    """Exact polynomial c_0 + c_1*t + ... + c_d*t^d through (t_i, y_i)."""
    deg = len(samples) - 1
    coeffs = [Fraction(0)] * (deg + 1)
    for i, (ti, yi) in enumerate(samples):
        # Build basis polynomial L_i(t)
        poly = [Fraction(1)]
        denom = Fraction(1)
        for j, (tj, _) in enumerate(samples):
            if i == j:
                continue
            denom *= (ti - tj)
            nxt = [Fraction(0)] * (len(poly) + 1)
            for p_idx, c in enumerate(poly):
                nxt[p_idx] -= c * tj
                nxt[p_idx + 1] += c
            poly = nxt
        scale = yi / denom
        for p_idx, c in enumerate(poly):
            coeffs[p_idx] += c * scale
    return coeffs


def derive_pairing_theta_operators(max_r: int = 6) -> dict[int, list[Fraction]]:
    """Derive exact rational polynomial Q_r(t) such that
    C(m, r) - C(-1 - m, r) = (2m + 1) * Q_r(m(m+1)/2), and verify on m = 0..25.
    Hence S_r(x) = Q_r(x d/dx) S_1(x).
    """
    operators: dict[int, list[Fraction]] = {}
    for r in range(1, max_r + 1):
        deg_t = (r - 1) // 2
        samples = []
        for m_int in range(deg_t + 1):
            m = Fraction(m_int)
            t = m * (m + 1) / 2
            diff = binom_poly(m, r) - binom_poly(-1 - m, r)
            samples.append((t, diff / (2 * m + 1)))
        q_coeffs = lagrange_interpolate_in_t(samples)
        # Verify identically on m = -20..25
        for m_test in range(-20, 26):
            mf = Fraction(m_test)
            tf = mf * (mf + 1) / 2
            lhs = binom_poly(mf, r) - binom_poly(-1 - mf, r)
            rhs = (2 * mf + 1) * sum(c * (tf ** idx) for idx, c in enumerate(q_coeffs))
            if lhs != rhs:
                raise AssertionError(f"Pairing polynomial failed at r={r}, m={m_test}")
        operators[r] = q_coeffs
    return operators


def verify_columns_and_recurrence(A: list[list[int]], N: int, K: int) -> dict[str, Any]:
    p3 = colored_partitions_dp(3, N)
    p6 = colored_partitions_dp(6, N)
    p9 = colored_partitions_dp(9, N)
    p12 = colored_partitions_dp(12, N)
    p15 = colored_partitions_dp(15, N)
    p18 = colored_partitions_dp(18, N)
    sig1 = divisor_power_sum_table(1, N)
    sig3 = divisor_power_sum_table(3, N)

    # Cross-check DP and solver against published OEIS prefixes
    m716 = min(len(OEIS_A000716_PREFIX), N + 1)
    m005 = min(len(OEIS_A023005_PREFIX), N + 1)
    oeis_a000716_ok = (p3[:m716] == OEIS_A000716_PREFIX[:m716])
    oeis_a023005_ok = (p6[:m005] == OEIS_A023005_PREFIX[:m005])
    oeis_a355350_clipped_ok = True
    for n_row, ref_row in enumerate(OEIS_A355350_ROWS_0_TO_10):
        if n_row <= N:
            for k_col, val in enumerate(ref_row):
                if k_col <= K and A[n_row][k_col] != val:
                    oeis_a355350_clipped_ok = False
    A_full_10 = A if (N >= 10 and K >= 10) else solve_a355350_series(N=10, K=10)
    oeis_a355350_full_10_ok = (
        [A_full_10[n_row][: n_row + 1] for n_row in range(11)] == OEIS_A355350_ROWS_0_TO_10
        and all(A_full_10[n_row][k_col] == 0 for n_row in range(11) for k_col in range(n_row + 1, 11))
    )

    # (b) k = 1 and k = 2 for 1 <= n <= N
    k1_mismatches = sum(
        1 for n in range(1, N + 1) if A[n][1] != (p3[n - 1] if n >= 1 else 0)
    )
    k2_mismatches = (
        sum(1 for n in range(1, N + 1) if A[n][2] != (p6[n - 2] if n >= 2 else 0))
        if K >= 2
        else 0
    )

    # (c) Derive exact rational expressions for F_k(x) := A_k(x) / A_1(x)^k
    # Represent polynomials in variables (Sigma_1, theta_Sigma_1, theta2_Sigma_1) as dict[(a,b,c) -> Fraction]
    # Using theta(S_1)/S_1 = -3*Sigma_1:
    #   theta^0(S_1)/S_1 = 1
    #   theta^1(S_1)/S_1 = -3*Sigma_1
    #   theta^2(S_1)/S_1 = 9*Sigma_1^2 - 3*theta(Sigma_1)
    theta_ratios: dict[int, dict[tuple[int, int], Fraction]] = {
        0: {(0, 0): Fraction(1)},
        1: {(1, 0): Fraction(-3)},
        2: {(2, 0): Fraction(9), (0, 1): Fraction(-3)},
    }
    q_ops = derive_pairing_theta_operators(max_r=6)

    # Also construct exact scaled integer polynomials Q_r(t) = sum_i c_{r,2i+1} (8t + 1)^i
    # from odd falling factorials F_r(U) = prod_{j=0}^{r-1} (U - (2j + 1)) and verify
    # Q_r(t) == 2^(r-1) * r! * tilde_Q_r(t) for 1 <= r <= 6.
    scaled_q_ops: dict[int, list[int]] = {}
    scaled_q_ops_match = True
    for r_ord in range(1, 7):
        f_pol = [0] * (r_ord + 1)
        f_pol[0] = 1
        for j_odd in range(r_ord):
            c_odd = -(2 * j_odd + 1)
            nxt_pol = [0] * (r_ord + 1)
            for deg_u in range(r_ord):
                nxt_pol[deg_u] += f_pol[deg_u] * c_odd
                nxt_pol[deg_u + 1] += f_pol[deg_u]
            f_pol = nxt_pol
        deg_qt = (r_ord - 1) // 2
        qt_int = [0] * (deg_qt + 1)
        pow_8t1 = [1]
        for i_odd in range(deg_qt + 1):
            ci = f_pol[2 * i_odd + 1]
            for k_idx, pk in enumerate(pow_8t1):
                qt_int[k_idx] += ci * pk
            nxt_8t1 = [0] * (len(pow_8t1) + 1)
            for k_idx, pk in enumerate(pow_8t1):
                nxt_8t1[k_idx] += pk
                nxt_8t1[k_idx + 1] += 8 * pk
            pow_8t1 = nxt_8t1
        rfac = 1
        for j_fac in range(1, r_ord + 1):
            rfac *= j_fac
        scale_r = (2 ** (r_ord - 1)) * rfac
        scaled_q_ops[r_ord] = qt_int
        if [Fraction(val) for val in qt_int] != [c * scale_r for c in q_ops[r_ord]]:
            scaled_q_ops_match = False
    if scaled_q_ops[6] != [-23040, -28416, -2304]:
        scaled_q_ops_match = False

    # s_ratio[r] = S_r / S_1 as polynomial in (Sigma_1, x*Sigma_1')
    s_ratio: dict[int, dict[tuple[int, int], Fraction]] = {}
    for r in range(1, 6):
        pol: dict[tuple[int, int], Fraction] = {}
        for deg_t, coeff in enumerate(q_ops[r]):
            for mon, tc in theta_ratios[deg_t].items():
                pol[mon] = pol.get(mon, Fraction(0)) + coeff * tc
        s_ratio[r] = {m: v for m, v in pol.items() if v != 0}

    def poly_add(p: dict[tuple[int, int], Fraction], q: dict[tuple[int, int], Fraction], scale: Fraction = Fraction(1)) -> dict[tuple[int, int], Fraction]:
        out = dict(p)
        for m, v in q.items():
            nv = out.get(m, Fraction(0)) + scale * v
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
        return out

    def poly_mul(p: dict[tuple[int, int], Fraction], q: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
        out: dict[tuple[int, int], Fraction] = {}
        for (a1, b1), v1 in p.items():
            for (a2, b2), v2 in q.items():
                key = (a1 + a2, b1 + b2)
                nv = out.get(key, Fraction(0)) + v1 * v2
                if nv == 0:
                    out.pop(key, None)
                else:
                    out[key] = nv
        return out

    # F[k] = A_k / A_1^k for k = 1..5 derived purely symbolically from recurrence:
    # F_k = - sum_{r=2}^k (S_r / S_1) * sum_{j_1 + ... + j_r = k} F_{j_1} ... F_{j_r}
    F_sym: dict[int, dict[tuple[int, int], Fraction]] = {1: {(0, 0): Fraction(1)}}
    for k in range(2, 6):
        # DP for r-fold compositions of k from 1..k-1
        # comp[r][w] = sum_{j_1+...+j_r = w} F_{j_1}...F_{j_r}
        comp: list[list[dict[tuple[int, int], Fraction]]] = [
            [{} for _ in range(k + 1)] for _ in range(k + 1)
        ]
        comp[0][0] = {(0, 0): Fraction(1)}
        for step in range(1, k + 1):
            for w in range(step, k + 1):
                acc_p: dict[tuple[int, int], Fraction] = {}
                for j in range(1, min(w, k - 1) + 1):
                    if comp[step - 1][w - j]:
                        acc_p = poly_add(acc_p, poly_mul(comp[step - 1][w - j], F_sym[j]))
                comp[step][w] = acc_p
        rhs: dict[tuple[int, int], Fraction] = {}
        for r in range(2, k + 1):
            rhs = poly_add(rhs, poly_mul(s_ratio[r], comp[r][k]), scale=Fraction(-1))
        F_sym[k] = rhs

    # Verify exact expected symbolic coefficients:
    # k=2: 1
    # k=3: 1 + Sigma_1
    # k=4: 1 + 3*Sigma_1
    # k=5: 1 + (59/10)*Sigma_1 + (27/10)*Sigma_1^2 + (1/10)*x*Sigma_1'
    expected_F = {
        1: {(0, 0): Fraction(1)},
        2: {(0, 0): Fraction(1)},
        3: {(0, 0): Fraction(1), (1, 0): Fraction(1)},
        4: {(0, 0): Fraction(1), (1, 0): Fraction(3)},
        5: {
            (0, 0): Fraction(1),
            (1, 0): Fraction(59, 10),
            (2, 0): Fraction(27, 10),
            (0, 1): Fraction(1, 10),
        },
    }
    symbolic_formulas_match = (F_sym == expected_F)

    # Precompute sigma_1 self-convolution (Sigma_1^2)[r] = sum_{j=1}^{r-1} sig1[j]*sig1[r-j]
    sig1_conv2 = [0] * (N + 1)
    for r in range(2, N + 1):
        sig1_conv2[r] = sum(sig1[j] * sig1[r - j] for j in range(1, r))

    # Verify k = 3 closed form: T(n, 3) = p_9(n-3) + sum_{r=1}^{n-3} sigma_1(r) p_9(n-3-r)
    k3_mismatches = 0
    if K >= 3:
        for n in range(1, N + 1):
            if n < 3:
                val = 0
            else:
                m = n - 3
                val = p9[m] + sum(sig1[r] * p9[m - r] for r in range(1, m + 1))
            if A[n][3] != val:
                k3_mismatches += 1

    # Verify k = 4 closed form: T(n, 4) = p_12(n-4) + 3 * sum_{r=1}^{n-4} sigma_1(r) p_12(n-4-r)
    k4_mismatches = 0
    if K >= 4:
        for n in range(1, N + 1):
            if n < 4:
                val = 0
            else:
                m = n - 4
                val = p12[m] + 3 * sum(sig1[r] * p12[m - r] for r in range(1, m + 1))
            if A[n][4] != val:
                k4_mismatches += 1

    # Verify k = 5 closed form (both sigma_1-convolution form and Ramanujan sigma_3 linear form)
    k5_sigma1_conv_mismatches = 0
    k5_sigma3_linear_mismatches = 0
    f5_integrality_failures = 0
    if K >= 5:
        for n in range(1, N + 1):
            if n < 5:
                val_conv = 0
                val_lin = 0
            else:
                m = n - 5
                acc_conv = Fraction(p15[m])
                acc_lin = Fraction(p15[m])
                for r in range(1, m + 1):
                    c_conv = (
                        Fraction(59 + r, 10) * sig1[r]
                        + Fraction(27, 10) * sig1_conv2[r]
                    )
                    c_lin = (
                        Fraction(49 - 10 * r, 8) * sig1[r]
                        + Fraction(9, 8) * sig3[r]
                    )
                    if c_conv.denominator != 1 or c_lin.denominator != 1 or c_conv != c_lin:
                        f5_integrality_failures += 1
                    acc_conv += c_conv * p15[m - r]
                    acc_lin += c_lin * p15[m - r]
                val_conv = int(acc_conv)
                val_lin = int(acc_lin)
            if A[n][5] != val_conv:
                k5_sigma1_conv_mismatches += 1
            if A[n][5] != val_lin:
                k5_sigma3_linear_mismatches += 1

    # Verify printed Corollary 4.2 examples c_5(1..6) and Eisenstein F_5 = (7203 - 1470 E_2 + 25 E_2^2 + 2 E_4)/5760
    sig1_ref = divisor_power_sum_table(1, 6)
    sig3_ref = divisor_power_sum_table(3, 6)
    c5_examples = [
        Fraction((49 - 10 * r) * sig1_ref[r] + 9 * sig3_ref[r], 8) for r in range(1, 7)
    ]
    c5_examples_match = (c5_examples == [6, 21, 41, 90, 141, 267])
    f5_eis_const = 1 + Fraction(49, 192) - Fraction(9, 1920)
    f5_eis_e2 = -Fraction(49, 192)
    f5_eis_e2sq = Fraction(5, 1152)
    f5_eis_e4 = -Fraction(5, 1152) + Fraction(9, 1920)
    f5_eisenstein_match = (
        (f5_eis_const * 5760, f5_eis_e2 * 5760, f5_eis_e2sq * 5760, f5_eis_e4 * 5760)
        == (7203, -1470, 25, 2)
    )

    # Verify Conclusion weight-4 obstruction for F_7: determinant against (Sigma_1, theta Sigma_1, Sigma_3) on r=1..4 is 1536
    A_ref_11_7 = A if (N >= 11 and K >= 7) else solve_a355350_series(N=11, K=7)
    p21_ref = colored_partitions_dp(21, 4)
    f7_pos = [0] * 5
    f7_pos[0] = 1
    for m_idx in range(1, 5):
        f7_pos[m_idx] = A_ref_11_7[7 + m_idx][7] - sum(
            p21_ref[j_idx] * f7_pos[m_idx - j_idx] for j_idx in range(1, m_idx + 1)
        )
    mat_f7 = [
        [Fraction(sig1_ref[r]), Fraction(r * sig1_ref[r]), Fraction(sig3_ref[r]), Fraction(f7_pos[r])]
        for r in range(1, 5)
    ]
    det_f7 = Fraction(1)
    for i_piv in range(4):
        piv = i_piv
        while mat_f7[piv][i_piv] == 0:
            piv += 1
        if piv != i_piv:
            mat_f7[i_piv], mat_f7[piv] = mat_f7[piv], mat_f7[i_piv]
            det_f7 = -det_f7
        det_f7 *= mat_f7[i_piv][i_piv]
        for j_row in range(i_piv + 1, 4):
            fac = mat_f7[j_row][i_piv] / mat_f7[i_piv][i_piv]
            for c_col in range(i_piv, 4):
                mat_f7[j_row][c_col] -= fac * mat_f7[i_piv][c_col]
    f7_weight4_obstruction_match = (f7_pos[1:5] == [15, 85, 302, 855] and det_f7 == 1536)

    # Also verify Section 8's explicit weight-<=4 formula F_6 = 1 + (48/5)Sigma_1 + (64/5)Sigma_1^2 + (2/5)theta Sigma_1
    # = 1 + (32/3)Sigma_1 - 6 theta Sigma_1 + (16/3)Sigma_3 across r=1..6
    A_ref_12_6 = A if (N >= 12 and K >= 6) else solve_a355350_series(N=12, K=6)
    p18_ref = colored_partitions_dp(18, 6)
    sig1_conv2_ref = [0] * 7
    for r_idx in range(2, 7):
        sig1_conv2_ref[r_idx] = sum(sig1_ref[j_idx] * sig1_ref[r_idx - j_idx] for j_idx in range(1, r_idx))
    f6_pos = [0] * 7
    f6_pos[0] = 1
    for m_idx in range(1, 7):
        f6_pos[m_idx] = A_ref_12_6[6 + m_idx][6] - sum(
            p18_ref[j_idx] * f6_pos[m_idx - j_idx] for j_idx in range(1, m_idx + 1)
        )
    f6_quasimodular_match = all(
        Fraction(f6_pos[r_idx])
        == Fraction(48, 5) * sig1_ref[r_idx] + Fraction(64, 5) * sig1_conv2_ref[r_idx] + Fraction(2, 5) * r_idx * sig1_ref[r_idx]
        == Fraction(32, 3) * sig1_ref[r_idx] - 6 * r_idx * sig1_ref[r_idx] + Fraction(16, 3) * sig3_ref[r_idx]
        for r_idx in range(1, 7)
    )

    # General all-k recursive characterization for 1 <= k <= K, 0 <= n <= N:
    #   S_r(x) = sum_{m>=0} (-1)^m (C(m,r) - C(-1-m,r)) x^(m(m+1)/2)
    #   A_1(x) = x * S_1(x)^(-1)
    #   A_k(x) = - S_1(x)^(-1) * sum_{r=2}^k S_r(x) * [y^k](sum_{j=1}^{k-1} A_j(x) y^j)^r
    def univ_mul(u: list[int], v: list[int]) -> list[int]:
        res = [0] * (N + 1)
        for i, ui in enumerate(u):
            if ui == 0:
                continue
            for j in range(N + 1 - i):
                res[i + j] += ui * v[j]
        return res

    def univ_inv_unit(u: list[int]) -> list[int]:
        assert u[0] == 1
        inv = [0] * (N + 1)
        inv[0] = 1
        for i in range(1, N + 1):
            inv[i] = -sum(u[d] * inv[i - d] for d in range(1, i + 1))
        return inv

    def int_binom(m: int, r: int) -> int:
        num = 1
        den = 1
        for j in range(r):
            num *= (m - j)
            den *= (j + 1)
        return num // den

    M_tri = min_truncation_M(N)
    S_series: dict[int, list[int]] = {}
    for r in range(1, K + 1):
        sr = [0] * (N + 1)
        for m in range(M_tri + 1):
            tri = (m * (m + 1)) // 2
            if tri <= N:
                sign = -1 if (m & 1) else 1
                sr[tri] += sign * (int_binom(m, r) - int_binom(-1 - m, r))
        S_series[r] = sr

    inv_S1 = univ_inv_unit(S_series[1])
    A_rec: dict[int, list[int]] = {}
    A_rec[1] = [0] + inv_S1[:N]  # x * S_1^(-1)

    for k in range(2, K + 1):
        # Compute [y^k] of (sum_{j=1}^{k-1} A_rec[j](x) y^j)^r for r = 2..k
        # poly_y[r][w] = series in x of degree <= N
        zero_x = [0] * (N + 1)
        dp_y = [[zero_x[:] for _ in range(k + 1)] for _ in range(k + 1)]
        dp_y[0][0][0] = 1
        for step in range(1, k + 1):
            for w in range(step, k + 1):
                acc_x = [0] * (N + 1)
                for j in range(1, min(w, k - 1) + 1):
                    prod_xj = univ_mul(dp_y[step - 1][w - j], A_rec[j])
                    for idx in range(N + 1):
                        acc_x[idx] += prod_xj[idx]
                dp_y[step][w] = acc_x
        rhs_x = [0] * (N + 1)
        for r in range(2, k + 1):
            term_x = univ_mul(S_series[r], dp_y[r][k])
            for idx in range(N + 1):
                rhs_x[idx] -= term_x[idx]
        A_rec[k] = univ_mul(inv_S1, rhs_x)

    general_recurrence_mismatches = 0
    for k in range(1, K + 1):
        for n in range(N + 1):
            if A[n][k] != A_rec[k][n]:
                general_recurrence_mismatches += 1

    # Check p18 baseline to confirm p18[0] = 1 == T(6, 6) when N >= 6 and K >= 6
    k6_leading_ok = (N < 6 or K < 6 or A[6][6] == p18[0] == 1)

    closed_forms_and_clipped_oeis_passed = (
        oeis_a000716_ok
        and oeis_a023005_ok
        and oeis_a355350_clipped_ok
        and k1_mismatches == 0
        and k2_mismatches == 0
        and k3_mismatches == 0
        and k4_mismatches == 0
        and k5_sigma1_conv_mismatches == 0
        and k5_sigma3_linear_mismatches == 0
    )

    passed = (
        closed_forms_and_clipped_oeis_passed
        and oeis_a355350_full_10_ok
        and symbolic_formulas_match
        and scaled_q_ops_match
        and c5_examples_match
        and f5_eisenstein_match
        and f6_quasimodular_match
        and f7_weight4_obstruction_match
        and f5_integrality_failures == 0
        and general_recurrence_mismatches == 0
        and k6_leading_ok
    )

    return {
        "oeis_reference_prefixes_match": {
            "A000716": oeis_a000716_ok,
            "A023005": oeis_a023005_ok,
            "A355350_rows_0_to_10_clipped_to_K": oeis_a355350_clipped_ok,
            "A355350_rows_0_to_10_full_triangle_66_entries": oeis_a355350_full_10_ok,
        },
        "k1_p3_mismatches": k1_mismatches,
        "k2_p6_mismatches": k2_mismatches,
        "symbolic_theta_derivation_k_1_to_5_matches": symbolic_formulas_match,
        "c5_examples_1_to_6": [int(x) for x in c5_examples],
        "c5_examples_match": c5_examples_match,
        "f5_eisenstein_5760_coeffs": {"1": 7203, "E2": -1470, "E2^2": 25, "E4": 2},
        "f5_eisenstein_match": f5_eisenstein_match,
        "f6_positive_coeffs_1_to_6": f6_pos[1:7],
        "f6_quasimodular_match": f6_quasimodular_match,
        "f7_positive_coeffs_1_to_4": f7_pos[1:5],
        "f7_weight4_obstruction_det": int(det_f7),
        "f7_weight4_obstruction_match": f7_weight4_obstruction_match,
        "scaled_operator_polynomials_Q_r_for_r_1_to_6": {
            str(r): coeffs for r, coeffs in scaled_q_ops.items()
        },
        "scaled_operator_polynomials_match": scaled_q_ops_match,
        "pairing_theta_polynomials_tilde_Q_r_for_r_1_to_6": {
            str(r): [str(c) for c in coeffs] for r, coeffs in q_ops.items()
        },
        "derived_F_k_over_A1_pow_k": {
            "k=1": "1",
            "k=2": "1",
            "k=3": "1 + Sigma_1(x)",
            "k=4": "1 + 3*Sigma_1(x)",
            "k=5_sigma1_convolution": "1 + (59/10)*Sigma_1(x) + (27/10)*Sigma_1(x)^2 + (1/10)*x*Sigma_1'(x)",
            "k=5_sigma3_linear": "1 + (49/8)*Sigma_1(x) - (5/4)*x*Sigma_1'(x) + (9/8)*Sigma_3(x)",
        },
        "k3_closed_form_mismatches": k3_mismatches,
        "k4_closed_form_mismatches": k4_mismatches,
        "k5_sigma1_conv_mismatches": k5_sigma1_conv_mismatches,
        "k5_sigma3_linear_mismatches": k5_sigma3_linear_mismatches,
        "f5_integrality_failures": f5_integrality_failures,
        "closed_forms_and_clipped_oeis_passed": closed_forms_and_clipped_oeis_passed,
        "general_all_k_recurrence_mismatches": general_recurrence_mismatches,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# 4. Finite q-Binomial & Laurent Polynomial Jacobi Cube Verification (N <= 22)
# ---------------------------------------------------------------------------

def poly1d_mul(a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def poly1d_add_shifted(acc: list[int], term: list[int], shift: int, scale: int = 1) -> list[int]:
    need = len(term) + shift
    if len(acc) < need:
        acc = acc + [0] * (need - len(acc))
    else:
        acc = acc[:]
    for i, c in enumerate(term):
        acc[i + shift] += scale * c
    return acc


def poly1d_trim(p: list[int]) -> list[int]:
    end = len(p)
    while end > 1 and p[end - 1] == 0:
        end -= 1
    return p[:end]


def q_binomial_table(max_m: int) -> list[list[list[int]]]:
    """Exact q-binomial polynomials [M choose k]_x for 0 <= k <= M <= max_m
    via Pascal recurrence [M, k]_x = [M-1, k]_x + x^(M-k) [M-1, k-1]_x.
    """
    tbl: list[list[list[int]]] = []
    for M in range(max_m + 1):
        row: list[list[int]] = []
        for k in range(M + 1):
            if k == 0 or k == M:
                row.append([1])
            else:
                p = poly1d_add_shifted(tbl[M - 1][k], tbl[M - 1][k - 1], shift=M - k, scale=1)
                row.append(poly1d_trim(p))
        tbl.append(row)
    return tbl


def verify_finite_qbinom_jacobi(max_N: int = JACOBI_N_MAX_DEFAULT) -> dict[str, Any]:
    """Verify for every N = 1..max_N:
    (1) Exact Laurent polynomial Cauchy q-binomial identity in Z[z, z^-1, x]:
          prod_{j=1}^N (1 - z x^j)(1 - z^-1 x^(j-1))
            == sum_{m=-N}^N (-1)^m z^m x^(m(m+1)/2) [2N choose N+m]_x
    (2) Exact z=1 differentiated univariate polynomial identity in Z[x]:
          prod_{j=1}^N (1 - x^j) * prod_{j=1}^{N-1} (1 - x^j)
            == sum_{m=-N}^N (-1)^m * m * x^(m(m+1)/2) * [2N choose N+m]_x
    (3) Exact multiplied polynomial identity with Q_{N,|m|}(x) = [2N choose N+m]_x * (x;x)_N:
          prod_{j=1}^N (1 - x^j)^2 * prod_{j=1}^{N-1} (1 - x^j)
            == sum_{m=-N}^N (-1)^m * m * x^(m(m+1)/2) * Q_{N,|m|}(x)
    (4) Exact mod x^N reduction to Jacobi's cube series:
          [x^d] prod_{j=1}^N (1 - x^j)^3 == [x^d] sum_{m=0}^{N-1} (-1)^m (2m+1) x^(m(m+1)/2)
          for all 0 <= d < N.
    """
    qbin = q_binomial_table(2 * max_N)
    cauchy_laurent_mismatches = 0
    deriv_poly_mismatches = 0
    multiplied_poly_mismatches = 0
    cube_mod_xN_mismatches = 0

    for N in range(1, max_N + 1):
        # (1) Build LHS of Cauchy in Laurent z-powers [-N, N]: dict[m -> poly in x]
        laurent_lhs: dict[int, list[int]] = {0: [1]}
        for j in range(1, N + 1):
            # Multiply by (1 - z x^j)
            nxt: dict[int, list[int]] = {}
            for m, px in laurent_lhs.items():
                nxt[m] = poly1d_add_shifted(nxt.get(m, [0]), px, shift=0, scale=1)
                nxt[m + 1] = poly1d_add_shifted(nxt.get(m + 1, [0]), px, shift=j, scale=-1)
            laurent_lhs = nxt
            # Multiply by (1 - z^-1 x^(j-1))
            nxt2: dict[int, list[int]] = {}
            for m, px in laurent_lhs.items():
                nxt2[m] = poly1d_add_shifted(nxt2.get(m, [0]), px, shift=0, scale=1)
                nxt2[m - 1] = poly1d_add_shifted(nxt2.get(m - 1, [0]), px, shift=j - 1, scale=-1)
            laurent_lhs = nxt2

        for m in range(-N, N + 1):
            lhs_p = poly1d_trim(laurent_lhs.get(m, [0]))
            tri = (m * (m + 1)) // 2
            sign = -1 if (m & 1) else 1
            rhs_p = poly1d_trim(poly1d_add_shifted([0], qbin[2 * N][N + m], shift=tri, scale=sign))
            if lhs_p != rhs_p:
                cauchy_laurent_mismatches += 1

        # Build (x; x)_N and (x; x)_{N-1}
        poch_N = [1]
        poch_Nm1 = [1]
        for j in range(1, N + 1):
            factor = [0] * (j + 1)
            factor[0] = 1
            factor[j] = -1
            poch_N = poly1d_mul(poch_N, factor)
            if j <= N - 1:
                poch_Nm1 = poly1d_mul(poch_Nm1, factor)

        # (2) Exact z=1 derivative polynomial identity
        lhs_deriv = poly1d_trim(poly1d_mul(poch_N, poch_Nm1))
        rhs_deriv = [0]
        for m in range(-N, N + 1):
            if m == 0:
                continue
            tri = (m * (m + 1)) // 2
            sign = -1 if (m & 1) else 1
            rhs_deriv = poly1d_add_shifted(rhs_deriv, qbin[2 * N][N + m], shift=tri, scale=sign * m)
        rhs_deriv = poly1d_trim(rhs_deriv)
        if lhs_deriv != rhs_deriv:
            deriv_poly_mismatches += 1

        # (3) Explicit polynomial Q_{N,|m|}(x) = prod_{k=N-|m|+1}^N (1-x^k) * prod_{k=N+|m|+1}^{2N} (1-x^k)
        lhs_mult = poly1d_trim(poly1d_mul(lhs_deriv, poch_N))
        rhs_mult = [0]
        for m in range(-N, N + 1):
            if m == 0:
                continue
            am = abs(m)
            q_nm = [1]
            for k in list(range(N - am + 1, N + 1)) + list(range(N + am + 1, 2 * N + 1)):
                fac = [0] * (k + 1)
                fac[0] = 1
                fac[k] = -1
                q_nm = poly1d_mul(q_nm, fac)
            tri = (m * (m + 1)) // 2
            sign = -1 if (m & 1) else 1
            rhs_mult = poly1d_add_shifted(rhs_mult, q_nm, shift=tri, scale=sign * m)
        rhs_mult = poly1d_trim(rhs_mult)
        if lhs_mult != rhs_mult:
            multiplied_poly_mismatches += 1

        # (4) Mod x^N congruence of prod_{j=1}^N (1 - x^j)^3 with sum_{m=0}^{N-1} (-1)^m (2m+1) x^(m(m+1)/2)
        cube_N = poly1d_mul(poly1d_mul(poch_N, poch_N), poch_N)
        s1_N = [0] * N
        for m in range(N):
            tri = (m * (m + 1)) // 2
            if tri < N:
                s1_N[tri] += (-1 if (m & 1) else 1) * (2 * m + 1)
        for d in range(N):
            c_lhs = cube_N[d] if d < len(cube_N) else 0
            if c_lhs != s1_N[d]:
                cube_mod_xN_mismatches += 1

    passed = (
        cauchy_laurent_mismatches == 0
        and deriv_poly_mismatches == 0
        and multiplied_poly_mismatches == 0
        and cube_mod_xN_mismatches == 0
    )
    return {
        "max_N": max_N,
        "cauchy_laurent_mismatches": cauchy_laurent_mismatches,
        "deriv_poly_mismatches": deriv_poly_mismatches,
        "multiplied_poly_mismatches": multiplied_poly_mismatches,
        "cube_mod_xN_mismatches": cube_mod_xN_mismatches,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# 5. Full Verification Bundle & Selftest Failing Controls
# ---------------------------------------------------------------------------

def run_full_verification(A: list[list[int]], N: int, K: int, jacobi_max_N: int) -> dict[str, Any]:
    M = min_truncation_M(N)
    res_a = eval_laurent_and_paired(A, M=M)
    res_a_plus1 = eval_laurent_and_paired(A, M=M + 1)
    res_bc = verify_columns_and_recurrence(A, N=N, K=K)
    res_d = verify_finite_qbinom_jacobi(max_N=jacobi_max_N)
    passed = (
        res_a["passed"]
        and res_a_plus1["passed"]
        and res_bc["passed"]
        and res_d["passed"]
    )
    return {
        "passed": passed,
        "part_a_laurent_and_paired": res_a,
        "part_a_stabilization_M_plus_1": {
            "M": M + 1,
            "passed": res_a_plus1["passed"],
        },
        "part_bc_columns_and_recurrence": res_bc,
        "part_d_finite_qbinom_jacobi": res_d,
    }


def run_failing_controls(A: list[list[int]], N: int, K: int) -> dict[str, Any]:
    """Perturb single coefficients of A(x,y) and assert the verifier rejects every one."""
    M = min_truncation_M(N)
    if N >= 28 and K >= 6:
        perturbations = [
            ("interior_T_4_2_plus_1", 4, 2, 1),
            ("column5_T_12_5_minus_1", 12, 5, -1),
            (f"boundary_T_{N}_{K}_plus_1", N, K, 1),
        ]
    else:
        raw_cells = [
            (min(4, N), min(2, K), 1),
            (min(12, N), min(5, K), -1),
            (N, K, 1),
        ]
        seen: set[tuple[int, int]] = set()
        perturbations = []
        for pn, pk, delta in raw_cells:
            if (pn, pk) not in seen:
                seen.add((pn, pk))
                perturbations.append((f"cell_T_{pn}_{pk}_{'plus' if delta > 0 else 'minus'}_1", pn, pk, delta))
    cases = []
    all_rejected = True
    for label, pn, pk, delta in perturbations:
        A_bad = copy.deepcopy(A)
        A_bad[pn][pk] += delta
        chk_a = eval_laurent_and_paired(A_bad, M=M)
        chk_bc = verify_columns_and_recurrence(A_bad, N=N, K=K)
        rec_mm = chk_bc["general_all_k_recurrence_mismatches"]
        rejected_eq = not chk_a["passed"]
        rejected_rec = rec_mm > 0
        rejected = rejected_eq and rejected_rec
        if not rejected:
            all_rejected = False
        cases.append({
            "label": label,
            "perturbed_cell": [pn, pk],
            "delta": delta,
            "rejected_by_hanna_equation": rejected_eq,
            "laurent_mismatches": chk_a["laurent_mismatches"],
            "paired_mismatches": chk_a["paired_mismatches"],
            "rejected_by_column_recurrence": rejected_rec,
            "general_recurrence_mismatches": rec_mm,
            "rejected_by_closed_forms_or_oeis": not chk_bc["closed_forms_and_clipped_oeis_passed"],
            "rejected": rejected,
        })
    if not all_rejected:
        raise AssertionError("Failing control FAILED: a perturbed A(x,y) table was not rejected!")
    return {
        "passed": True,
        "all_perturbations_rejected": all_rejected,
        "cases": cases,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Independent exact verifier for OEIS A355350.")
    ap.add_argument("--selftest", action="store_true", help="Run deliberate failing-control self-tests.")
    ap.add_argument("--out", type=str, default="", help="Write structured verification JSON to path.")
    ap.add_argument("--n-max", type=int, default=N_MAX_DEFAULT)
    ap.add_argument("--k-max", type=int, default=K_MAX_DEFAULT)
    ap.add_argument("--jacobi-n-max", type=int, default=JACOBI_N_MAX_DEFAULT)
    args = ap.parse_args()

    started = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    N = args.n_max
    K = args.k_max
    jacobi_N = args.jacobi_n_max
    if N < 1 or K < 1 or jacobi_N < 1:
        ap.error("--n-max, --k-max, and --jacobi-n-max must all be >= 1")

    A = solve_a355350_series(N=N, K=K)
    ver = run_full_verification(A, N=N, K=K, jacobi_max_N=jacobi_N)
    if not ver["passed"]:
        raise SystemExit(f"Verification FAILED: {json.dumps(ver, indent=2)}")

    failing_ctrl: dict[str, Any] | None = None
    if args.selftest:
        failing_ctrl = run_failing_controls(A, N=N, K=K)

    finished = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    output_payload = {
        "target": "oeis:a355350",
        "script": "verify/check_a355350.py",
        "started_utc": started,
        "finished_utc": finished,
        "bounds": {"n_max": N, "k_max": K, "jacobi_n_max": jacobi_N},
        "overall_passed": ver["passed"] and (failing_ctrl["passed"] if failing_ctrl else True),
        "verification": ver,
        "selftest_failing_control": failing_ctrl,
        "table_T_n_k_n_0_to_14_k_1_to_6": {
            str(n): A[n][1 : K + 1] for n in range(0, min(N, 14) + 1)
        },
        "spot_values_n_25_and_28": {
            str(n): A[n][1 : K + 1] for n in [25, N] if n <= N
        },
    }

    if args.out:
        out_p = pathlib.Path(args.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(output_payload, indent=2), encoding="utf-8")

    print(f"[PASS] A355350 verification passed (n <= {N}, k <= {K}, Jacobi N <= {jacobi_N}).")
    print(
        f"  (a) Laurent [-{ver['part_a_laurent_and_paired']['M']}, {ver['part_a_laurent_and_paired']['M']}] "
        f"mismatches={ver['part_a_laurent_and_paired']['laurent_mismatches']}, "
        f"paired mismatches={ver['part_a_laurent_and_paired']['paired_mismatches']}, "
        f"partial-sum pairing mismatches={ver['part_a_laurent_and_paired']['partial_sum_pairing_mismatches']}"
    )
    bc = ver["part_bc_columns_and_recurrence"]
    print(
        f"  (b) k=1 vs p_3(n-1) mismatches={bc['k1_p3_mismatches']}, "
        f"k=2 vs p_6(n-2) mismatches={bc['k2_p6_mismatches']}"
    )
    print(
        f"  (c) k=3 mismatches={bc['k3_closed_form_mismatches']}, "
        f"k=4 mismatches={bc['k4_closed_form_mismatches']}, "
        f"k=5 (sigma_1 conv / sigma_3 lin) mismatches={bc['k5_sigma1_conv_mismatches']}/{bc['k5_sigma3_linear_mismatches']}, "
        f"all-k recurrence mismatches={bc['general_all_k_recurrence_mismatches']}"
    )
    jd = ver["part_d_finite_qbinom_jacobi"]
    print(
        f"  (d) Finite q-binomial Jacobi (N=1..{jd['max_N']}): "
        f"Cauchy={jd['cauchy_laurent_mismatches']}, deriv={jd['deriv_poly_mismatches']}, "
        f"mult={jd['multiplied_poly_mismatches']}, cube_mod_xN={jd['cube_mod_xN_mismatches']}"
    )
    if failing_ctrl:
        print(
            f"  (e) Selftest failing controls: all_rejected={failing_ctrl['all_perturbations_rejected']} "
            f"({len(failing_ctrl['cases'])} perturbations tested)"
        )
    if args.out:
        print(f"  Wrote JSON results to {args.out}")


if __name__ == "__main__":
    main()
