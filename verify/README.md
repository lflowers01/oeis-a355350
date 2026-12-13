# Independent Exact-Integer Verification (`verify/`)

[`check_a355350.py`](check_a355350.py) is a standalone pure-Python exact-arithmetic verification suite (using only `int` and `fractions.Fraction`, with zero external dependencies and zero code shared with Lean) for [OEIS A355350](https://oeis.org/A355350).

## Running the Verifier and Deliberate Failing Controls

From the repository root (requires `--n-max >= 1`, `--k-max >= 1`, `--jacobi-n-max >= 1`; defaults `28`, `6`, `22`):

```bash
python verify/check_a355350.py --selftest --out verify/verification-results.json
```

## Exact Scope and Bounds of Checks

1. **Truncated bi-infinite Laurent vs. paired non-negative series (`0 ≤ n ≤ 28, 0 ≤ k ≤ 6` at `r = 0`):** Solves `x·y = ∑_{m=-M}^{M} (−1)^m x^(m(m+1)/2) A(x, y)^m` in `ℤ⟦x, y⟧ / (x^29, y^7)` (`M = 8` and stabilization check `M = 9`) and checks coefficientwise agreement with the paired equation `x·y = ∑_{m=0}^{M} (−1)^m x^(m(m+1)/2) (A^m − A^(−1−m))` and all partial sums `[−M'−1, M']` (`0 ≤ M' ≤ 8`).
2. **Hanna's Conjectures (C.1) and (C.2) (`1 ≤ n ≤ 28`) & OEIS reference fixtures:** Verifies `T(n, 1) = p₃(n − 1)` (`OEIS A000716`, `12` reference terms) and `T(n, 2) = p₆(n − 2)` (`OEIS A023005`, `11` reference terms), plus both the clipped `(n ≤ 10, k ≤ 6)` entries and a separate full-triangle `N = 10, K = 10` check across all `66` published entries of `OEIS A355350` rows `0..10` (transcribed from `oeis/oeisdata` commit `a127d46de33c653c365bc87c6eea87620fd4dba7`).
3. **Operator polynomials (`1 ≤ j ≤ 6`), symbolic `Σ₁` ratios (`1 ≤ k ≤ 5`), closed forms (`k = 3, 4, 5`), `F₆` and `F₇` weight checks, and `r = 0` column recurrence (`0 ≤ n ≤ 28, 1 ≤ k ≤ 6`):** Interpolates and checks both the normalized rational operator polynomials `Q̃_j(t)` and the odd-falling-factorial integer polynomials `Q_j(t) = 2^(j−1) j! Q̃_j(t)` (including `Q₆(t) = −2304 t² − 28416 t − 23040`) on `-20 ≤ m ≤ 25` for binomial orders `1 ≤ j ≤ 6`; derives `A_k / A₁^k` in `(Σ₁, θΣ₁)` symbolically for `1 ≤ k ≤ 5`; checks the `σ₁`-convolutions for `k = 3, 4, 5` (skipping numerical column checks for `k > K` when `--k-max < 5`), the `σ₁, σ₃` linear form (`c₅(1..6) = 6, 21, 41, 90, 141, 267`), the Eisenstein expansion `5760 F₅ = 7203 − 1470 E₂ + 25 E₂² + 2 E₄`, the weight-`≤ 4` expansion `F₆ = 1 + (32/3)Σ₁ − 6θΣ₁ + (16/3)Σ₃`, the `4 × 4` determinant `1536` witnessing `F₇ ∉ span(1, Σ₁, θΣ₁, Σ₃)`, and Proposition 4.1's `r = 0` column recurrence `A_k = −P₃ ∑_{j=2}^k S_j [y^k] B_{<k}^j` across `0 ≤ n ≤ N, 1 ≤ k ≤ K`.
4. **Finite `q`-binomial Jacobi identities (`1 ≤ N ≤ 22`):** Checks the finite Rothe/Cauchy Laurent identity, its `Z = 1` derivative extraction, denominator-cleared polynomial identity, and stabilization modulo `x^N` to `(x; x)_∞³`.
5. **`--selftest` failing controls (`3` perturbations at `N ≥ 28, K ≥ 6`; `1` to `3` deduplicated in-bounds controls at smaller `--n-max` / `--k-max`):** Perturbs `T(4, 2) + 1`, `T(12, 5) − 1`, and `T(N, K) + 1` (`T(28, 6) + 1` at defaults), asserting from the aggregate unit/Laurent/paired equation check `not chk_a["passed"]` (`69`, `7`, `1` Laurent and paired mismatches at defaults) and `general_all_k_recurrence_mismatches > 0` (`1`, `1`, `1` mismatches against the unperturbed recurrence columns `A_rec`) that both Hanna's equation and the column recurrence reject every perturbed table, while `rejected_by_closed_forms_or_oeis` measures only the `k ≤ 5` closed-form and clipped `n ≤ 10` OEIS checks (`true`, `true`, `false` at defaults since `(28, 6)` lies outside both).
