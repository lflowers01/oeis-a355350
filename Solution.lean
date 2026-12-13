/-
Copyright 2026 Lucas Daniel Flowers

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import A355350.Defs
import A355350.Existence
import A355350.Columns
import A355350.HigherColumns
import A355350.JacobiCube

/-!
# Solution: Paul D. Hanna's Jacobi-Partition Conjectures and Higher-Column Formulas (OEIS A355350)

This top-level module imports `A355350.Defs` together with the proof modules `A355350.Existence`,
`A355350.Columns`, `A355350.HigherColumns`, and `A355350.JacobiCube` to export complete proofs of
all twelve `comparator.json` target declarations matching `Challenge.lean`.
-/

@[expose] public section

namespace OeisA355350

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

/-- Existence and uniqueness of `A(x, y) ∈ ℤ⟦x, y⟧` solving OEIS A355350. -/
theorem hanna_series_exists_unique :
    ∃! A : MvPowerSeries (Fin 2) ℤ, IsHannaSeries A :=
  hanna_series_exists_unique_proof

/-- Paul D. Hanna's Conjecture (C.1) on OEIS A355350 (Jun 29, 2022): `T(n, 1) = p_3(n - 1)`. -/
theorem hanna_conjecture_C1 (n : ℕ) (hn : 1 ≤ n) :
    T n 1 = (coloredPartitionCount 3 (n - 1) : ℤ) :=
  hanna_conjecture_C1_proof n hn

/-- Paul D. Hanna's Conjecture (C.2) on OEIS A355350 (Jun 29, 2022): `T(n, 2) = p_6(n - 2)`. -/
theorem hanna_conjecture_C2 (n : ℕ) (hn : 2 ≤ n) :
    T n 2 = (coloredPartitionCount 6 (n - 2) : ℤ) :=
  hanna_conjecture_C2_proof n hn

/-- Existence and uniqueness for the `r : ℤ` family `x * y * A^r = ∑_{m ∈ ℤ} (-1)^m x^(m(m+1)/2) A^m`. -/
theorem hanna_param_series_exists_unique (r : ℤ) :
    ∃! A : MvPowerSeries (Fin 2) ℤ, IsHannaParamSeries r A :=
  hanna_param_series_exists_unique_proof r

/-- Universal Column-1 identity across all `r : ℤ`: `T_r(n, 1) = p_3(n - 1)` for `n ≥ 1`. -/
theorem hanna_param_conjecture_C1 (r : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    TParam r n 1 = (coloredPartitionCount 3 (n - 1) : ℤ) :=
  hanna_param_conjecture_C1_proof r n hn

/-- Universal Column-2 identity across all `r : ℤ`: `T_r(n, 2) = (r + 1) * p_6(n - 2)` for `n ≥ 2`. -/
theorem hanna_param_conjecture_C2 (r : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    TParam r n 2 = (r + 1) * (coloredPartitionCount 6 (n - 2) : ℤ) :=
  hanna_param_conjecture_C2_proof r n hn

/-- Exact `σ₁`-convolution formula for Column `3` of OEIS A355350 (`n ≥ 3`). -/
theorem hanna_column_3_sigma1 (n : ℕ) (hn : 3 ≤ n) :
    T n 3 =
      ((coloredPartitionCount 9 (n - 3) +
        ∑ r ∈ Finset.Icc 1 (n - 3),
          ArithmeticFunction.sigma 1 r * coloredPartitionCount 9 (n - 3 - r) : ℕ) : ℤ) :=
  hanna_column_3_sigma1_proof n hn

/-- Exact `σ₁`-convolution formula for Column `4` of OEIS A355350 (`n ≥ 4`). -/
theorem hanna_column_4_sigma1 (n : ℕ) (hn : 4 ≤ n) :
    T n 4 =
      ((coloredPartitionCount 12 (n - 4) +
        3 * ∑ r ∈ Finset.Icc 1 (n - 4),
          ArithmeticFunction.sigma 1 r * coloredPartitionCount 12 (n - 4 - r) : ℕ) : ℤ) :=
  hanna_column_4_sigma1_proof n hn

/-- Cleared-denominator `σ₁`-convolution formula for Column `5` of OEIS A355350 (`n ≥ 5`). -/
theorem hanna_column_5_sigma1 (n : ℕ) (hn : 5 ≤ n) :
    10 * T n 5 =
      ((10 * coloredPartitionCount 15 (n - 5) +
        ∑ r ∈ Finset.Icc 1 (n - 5),
          ((59 + r) * ArithmeticFunction.sigma 1 r +
            27 * ∑ j ∈ Finset.Icc 1 (r - 1),
              ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (r - j)) *
            coloredPartitionCount 15 (n - 5 - r) : ℕ) : ℤ) :=
  hanna_column_5_sigma1_proof n hn

/-- Scaled integer-polynomial differential-operator reduction for binomial order `r ≥ 1` (`r : ℕ`). -/
theorem pairedBinomSeries_exists_operatorPoly (r : ℕ) (hr : 1 ≤ r) :
    ∃ P : Polynomial ℤ,
      P.natDegree ≤ (r - 1) / 2 ∧
        ((2 : ℤ) ^ (r - 1) * (Nat.factorial r : ℤ)) • pairedBinomSeries r =
          (Polynomial.aeval (eulerThetaEnd ℤ) P) (pairedBinomSeries 1) :=
  pairedBinomSeries_exists_operatorPoly_proof r hr

/-- Jacobi's classical cube identity (1829) in `ℤ⟦X⟧`. -/
theorem jacobi_cube_identity :
    HasSum
      (fun m : ℕ =>
        ((-1 : PowerSeries ℤ) ^ m) * ((2 * m + 1 : ℕ) : PowerSeries ℤ) *
          PowerSeries.X ^ (m * (m + 1) / 2))
      ((∏' n : ℕ, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)) ^ 3) :=
  jacobi_cube_identity_proof

/-- Concrete initial-value check (`15` triangular entries `0 ≤ k ≤ n ≤ 4` plus `T(0, 1) = 0`) for OEIS A355350. -/
theorem hanna_initial_values :
    T 0 0 = 1 ∧ T 0 1 = 0 ∧
    T 1 0 = 0 ∧ T 1 1 = 1 ∧
    T 2 0 = 0 ∧ T 2 1 = 3 ∧ T 2 2 = 1 ∧
    T 3 0 = 0 ∧ T 3 1 = 9 ∧ T 3 2 = 6 ∧ T 3 3 = 1 ∧
    T 4 0 = 0 ∧ T 4 1 = 22 ∧ T 4 2 = 27 ∧ T 4 3 = 10 ∧ T 4 4 = 1 :=
  hanna_initial_values_proof

end OeisA355350
