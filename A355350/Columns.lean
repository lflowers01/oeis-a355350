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
public import A355350.ColoredPartitions
public import A355350.Existence
public import A355350.HigherColumns
public import A355350.JacobiCube

/-!
# Closed-Form Column Identities (`k = 1..5`) for OEIS A355350 and the `r ∈ ℤ` Family

Combining the bivariate-to-column equations in `A355350.Existence`, the self-contained Mathlib
`PowerSeries` proof of Jacobi's classical 1829 cube identity and its logarithmic derivative in
`A355350.JacobiCube`, the differential-operator reductions in `A355350.HigherColumns`, and the
`r`-colored partition generating functions in `A355350.ColoredPartitions`, this module proves:

1. `hanna_conjecture_C1_proof` and `hanna_conjecture_C2_proof`: Paul D. Hanna's open conjectures
   `(C.1)` (`T(n, 1) = p_3(n - 1)`) and `(C.2)` (`T(n, 2) = p_6(n - 2)`) on OEIS A355350
   (Jun 29, 2022).
2. `hanna_param_conjecture_C1_proof` and `hanna_param_conjecture_C2_proof`: the universal `r ∈ ℤ`
   identities `T_r(n, 1) = p_3(n - 1)` and `T_r(n, 2) = (r + 1) * p_6(n - 2)` in `ℤ⟦x, y⟧`
   (recovering at `r = 1` the all-row recursive sibling result for OEIS A355360 proved via
   modulo-`y^3` reduction in `Foundation-0/math0/results/oeis-a355360`, Oct 29, 2026).
3. `hanna_column_3_sigma1_proof`, `hanna_column_4_sigma1_proof`, and
   `hanna_column_5_sigma1_proof`: exact `σ₁` divisor-sum convolution formulas for Columns `3`,
   `4`, and `5` of OEIS A355350, plus `pairedBinomSeries_exists_operatorPoly_proof`.
-/

@[expose] public section

namespace OeisA355350

/-! ### 1. Identification of `hannaS1` and `pairedBinomSeries 1..4` with `jacobiCubeSeries ℤ` -/

theorem hannaS1_eq_jacobiCubeSeries : hannaS1 = PowerSeries.jacobiCubeSeries ℤ := by
  ext n
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = n
  · obtain ⟨m, rfl⟩ := hex
    rw [coeff_hannaS1_tri, PowerSeries.coeff_jacobiCubeSeries_tri]
  · rw [coeff_hannaS1_of_forall_ne (by simpa using hex),
      PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ (by simpa [Set.mem_range] using hex)]

private theorem three_mul_eq_zero_powerSeries {f : PowerSeries ℤ}
    (h : (3 : PowerSeries ℤ) * f = 0) : f = 0 := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_ofNat_mul, map_zero] at hn
  rw [map_zero]
  omega

theorem pairedBinomSeries_one_eq : pairedBinomSeries 1 = PowerSeries.jacobiCubeSeries ℤ := by
  ext d
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
  · obtain ⟨m, rfl⟩ := hex
    rw [coeff_pairedBinomSeries_one_tri, PowerSeries.coeff_jacobiCubeSeries_tri]
  · rw [coeff_pairedBinomSeries_of_forall_ne 1 d (by simpa using hex),
      PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ (by simpa [Set.mem_range] using hex)]

theorem pairedBinomSeries_two_eq : pairedBinomSeries 2 = -PowerSeries.jacobiCubeSeries ℤ := by
  ext d
  rw [map_neg]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
  · obtain ⟨m, rfl⟩ := hex
    rw [coeff_pairedBinomSeries_tri, ← zbinom_eq_intChoose, ← zbinom_eq_intChoose,
      zbinom_pair_two, PowerSeries.coeff_jacobiCubeSeries_tri]
    ring
  · rw [coeff_pairedBinomSeries_of_forall_ne 2 d (by simpa using hex),
      PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ (by simpa [Set.mem_range] using hex), neg_zero]

theorem pairedBinomSeries_three_eq :
    pairedBinomSeries 3 =
      (1 - PowerSeries.sigma1Series ℤ) * PowerSeries.jacobiCubeSeries ℤ := by
  have h3_deriv :
      (3 : PowerSeries ℤ) * pairedBinomSeries 3 =
        3 * PowerSeries.jacobiCubeSeries ℤ + eulerTheta (PowerSeries.jacobiCubeSeries ℤ) := by
    ext d
    rw [PowerSeries.coeff_ofNat_mul, map_add, PowerSeries.coeff_ofNat_mul, coeff_eulerTheta]
    by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
    · obtain ⟨m, rfl⟩ := hex
      rw [coeff_pairedBinomSeries_tri, ← zbinom_eq_intChoose, ← zbinom_eq_intChoose,
        PowerSeries.coeff_jacobiCubeSeries_tri]
      have hp3 := three_mul_zbinom_pair_three m
      calc (3 : ℤ) * ((-1 : ℤ) ^ m * (zbinom (m : ℤ) 3 - zbinom (-1 - (m : ℤ)) 3))
          = (-1 : ℤ) ^ m * (3 * (zbinom (m : ℤ) 3 - zbinom (-1 - (m : ℤ)) 3)) := by ring
        _ = (-1 : ℤ) ^ m *
              ((2 * (m : ℤ) + 1) * (((m * (m + 1) / 2 : ℕ) : ℤ) + 3)) := by rw [hp3]
        _ = 3 * ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) +
              ((m * (m + 1) / 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) := by ring
    · rw [coeff_pairedBinomSeries_of_forall_ne 3 d (by simpa using hex),
        PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ (by simpa [Set.mem_range] using hex)]
      ring
  have hlog : eulerTheta (PowerSeries.jacobiCubeSeries ℤ) =
      -3 * PowerSeries.sigma1Series ℤ * PowerSeries.jacobiCubeSeries ℤ :=
    PowerSeries.X_mul_derivative_jacobiCubeSeries ℤ
  have hzero :
      (3 : PowerSeries ℤ) *
        (pairedBinomSeries 3 -
          (1 - PowerSeries.sigma1Series ℤ) * PowerSeries.jacobiCubeSeries ℤ) = 0 := by
    calc (3 : PowerSeries ℤ) *
          (pairedBinomSeries 3 -
            (1 - PowerSeries.sigma1Series ℤ) * PowerSeries.jacobiCubeSeries ℤ)
        = (3 : PowerSeries ℤ) * pairedBinomSeries 3 -
            3 * (1 - PowerSeries.sigma1Series ℤ) * PowerSeries.jacobiCubeSeries ℤ := by ring
      _ = 0 := by rw [h3_deriv, hlog]; ring
  exact sub_eq_zero.mp (three_mul_eq_zero_powerSeries hzero)

theorem pairedBinomSeries_four_eq :
    pairedBinomSeries 4 =
      (-1 + 2 * PowerSeries.sigma1Series ℤ) * PowerSeries.jacobiCubeSeries ℤ := by
  have h4_deriv :
      (3 : PowerSeries ℤ) * pairedBinomSeries 4 =
        -3 * PowerSeries.jacobiCubeSeries ℤ - 2 * eulerTheta (PowerSeries.jacobiCubeSeries ℤ) := by
    ext d
    rw [PowerSeries.coeff_ofNat_mul, map_sub, neg_mul, map_neg, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_ofNat_mul, coeff_eulerTheta]
    by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
    · obtain ⟨m, rfl⟩ := hex
      rw [coeff_pairedBinomSeries_tri, ← zbinom_eq_intChoose, ← zbinom_eq_intChoose,
        PowerSeries.coeff_jacobiCubeSeries_tri]
      have hp4 := three_mul_zbinom_pair_four m
      calc (3 : ℤ) * ((-1 : ℤ) ^ m * (zbinom (m : ℤ) 4 - zbinom (-1 - (m : ℤ)) 4))
          = (-1 : ℤ) ^ m * (3 * (zbinom (m : ℤ) 4 - zbinom (-1 - (m : ℤ)) 4)) := by ring
        _ = (-1 : ℤ) ^ m *
              (-(2 * (m : ℤ) + 1) * (2 * ((m * (m + 1) / 2 : ℕ) : ℤ) + 3)) := by rw [hp4]
        _ = -(3 * ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1))) -
              2 * (((m * (m + 1) / 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1))) := by ring
    · rw [coeff_pairedBinomSeries_of_forall_ne 4 d (by simpa using hex),
        PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ (by simpa [Set.mem_range] using hex)]
      ring
  have hlog : eulerTheta (PowerSeries.jacobiCubeSeries ℤ) =
      -3 * PowerSeries.sigma1Series ℤ * PowerSeries.jacobiCubeSeries ℤ :=
    PowerSeries.X_mul_derivative_jacobiCubeSeries ℤ
  have hzero :
      (3 : PowerSeries ℤ) *
        (pairedBinomSeries 4 -
          (-1 + 2 * PowerSeries.sigma1Series ℤ) * PowerSeries.jacobiCubeSeries ℤ) = 0 := by
    calc (3 : PowerSeries ℤ) *
          (pairedBinomSeries 4 -
            (-1 + 2 * PowerSeries.sigma1Series ℤ) * PowerSeries.jacobiCubeSeries ℤ)
        = (3 : PowerSeries ℤ) * pairedBinomSeries 4 -
            3 * (-1 + 2 * PowerSeries.sigma1Series ℤ) * PowerSeries.jacobiCubeSeries ℤ := by ring
      _ = 0 := by rw [h4_deriv, hlog]; ring
  exact sub_eq_zero.mp (three_mul_eq_zero_powerSeries hzero)

/-! ### 2. Column Generating Functions (`k = 1, 2` for All `r ∈ ℤ`, `k = 3, 4, 5` at `r = 0`) -/

/-- Universal Column-`1` generating function (`r ∈ ℤ`): `colSeries r 1 = X * P(X)^3`. -/
theorem colSeries_one (r : ℤ) :
    colSeries r 1 = PowerSeries.X * (partitionGenFun ℤ) ^ 3 := by
  calc
    colSeries r 1 =
        ((partitionGenFun ℤ) ^ 3 * PowerSeries.jacobiCubeSeries ℤ) * colSeries r 1 := by
      rw [partitionGenFun_pow_three_mul_jacobiCubeSeries ℤ, one_mul]
    _ = (partitionGenFun ℤ) ^ 3 * (hannaS1 * colSeries r 1) := by
      rw [hannaS1_eq_jacobiCubeSeries]
      ring
    _ = PowerSeries.X * (partitionGenFun ℤ) ^ 3 := by
      rw [hannaS1_mul_colSeries_one r]
      ring

/-- Universal Column-`2` generating function (`r ∈ ℤ`): `colSeries r 2 = (r + 1) * X^2 * P(X)^6`. -/
theorem colSeries_two_eq (r : ℤ) :
    colSeries r 2 = (r + 1 : PowerSeries ℤ) * (PowerSeries.X ^ 2 * (partitionGenFun ℤ) ^ 6) := by
  have h6 : ((partitionGenFun ℤ) ^ 3) ^ 2 = (partitionGenFun ℤ) ^ 6 :=
    partitionGenFun_pow_three_mul_pow_eq ℤ 2
  rw [colSeries_two r, colSeries_one r]
  calc
    (r + 1 : PowerSeries ℤ) * (PowerSeries.X * (partitionGenFun ℤ) ^ 3) ^ 2 =
        (r + 1 : PowerSeries ℤ) * (PowerSeries.X ^ 2 * ((partitionGenFun ℤ) ^ 3) ^ 2) := by
      ring
    _ = (r + 1 : PowerSeries ℤ) * (PowerSeries.X ^ 2 * (partitionGenFun ℤ) ^ 6) := by
      rw [h6]

/-- Column-`3` generating function of OEIS A355350 (`r = 0`):
`colSeries 0 3 = X^3 * ((1 + Σ₁(X)) * P(X)^9)`. -/
theorem colSeries_zero_three :
    colSeries 0 3 =
      PowerSeries.X ^ 3 * ((1 + PowerSeries.sigma1Series ℤ) * (partitionGenFun ℤ) ^ 9) := by
  have h3 := three_mul_hannaS1_mul_colSeries_three
  rw [hannaS1_eq_jacobiCubeSeries, PowerSeries.X_mul_derivative_jacobiCubeSeries ℤ] at h3
  have h3_zero :
      (3 : PowerSeries ℤ) *
        (PowerSeries.jacobiCubeSeries ℤ *
          (colSeries 0 3 - (1 + PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 3)) = 0 := by
    calc
      (3 : PowerSeries ℤ) *
            (PowerSeries.jacobiCubeSeries ℤ *
              (colSeries 0 3 - (1 + PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 3)) =
          (3 : PowerSeries ℤ) * PowerSeries.jacobiCubeSeries ℤ *
              (colSeries 0 3 - colSeries 0 1 ^ 3) -
            (-((-3 : PowerSeries ℤ) * PowerSeries.sigma1Series ℤ *
                PowerSeries.jacobiCubeSeries ℤ) *
              colSeries 0 1 ^ 3) := by
        ring
      _ = 0 := sub_eq_zero.mpr h3
  have hprod_zero := three_mul_eq_zero_powerSeries h3_zero
  have hdiff_zero :
      colSeries 0 3 - (1 + PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 3 = 0 := by
    calc
      colSeries 0 3 - (1 + PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 3 =
          ((partitionGenFun ℤ) ^ 3 * PowerSeries.jacobiCubeSeries ℤ) *
            (colSeries 0 3 - (1 + PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 3) := by
        rw [partitionGenFun_pow_three_mul_jacobiCubeSeries ℤ, one_mul]
      _ = (partitionGenFun ℤ) ^ 3 *
            (PowerSeries.jacobiCubeSeries ℤ *
              (colSeries 0 3 - (1 + PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 3)) := by
        ring
      _ = 0 := by rw [hprod_zero, mul_zero]
  have hcol := sub_eq_zero.mp hdiff_zero
  have h9 : ((partitionGenFun ℤ) ^ 3) ^ 3 = (partitionGenFun ℤ) ^ 9 :=
    partitionGenFun_pow_three_mul_pow_eq ℤ 3
  rw [hcol, colSeries_one 0]
  calc
    (1 + PowerSeries.sigma1Series ℤ) * (PowerSeries.X * (partitionGenFun ℤ) ^ 3) ^ 3 =
        PowerSeries.X ^ 3 *
          ((1 + PowerSeries.sigma1Series ℤ) * ((partitionGenFun ℤ) ^ 3) ^ 3) := by
      ring
    _ = PowerSeries.X ^ 3 *
          ((1 + PowerSeries.sigma1Series ℤ) * (partitionGenFun ℤ) ^ 9) := by
      rw [h9]

/-- Column-`4` generating function of OEIS A355350 (`r = 0`):
`colSeries 0 4 = X^4 * ((1 + 3 * Σ₁(X)) * P(X)^12)`. -/
theorem colSeries_zero_four :
    colSeries 0 4 =
      PowerSeries.X ^ 4 *
        ((1 + 3 * PowerSeries.sigma1Series ℤ) * (partitionGenFun ℤ) ^ 12) := by
  have h4 := hannaS1_mul_colSeries_four
  rw [hannaS1_eq_jacobiCubeSeries, PowerSeries.X_mul_derivative_jacobiCubeSeries ℤ] at h4
  have hprod_zero :
      PowerSeries.jacobiCubeSeries ℤ *
        (colSeries 0 4 - (1 + 3 * PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 4) = 0 := by
    calc
      PowerSeries.jacobiCubeSeries ℤ *
            (colSeries 0 4 - (1 + 3 * PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 4) =
          PowerSeries.jacobiCubeSeries ℤ * (colSeries 0 4 - colSeries 0 1 ^ 4) -
            (-((-3 : PowerSeries ℤ) * PowerSeries.sigma1Series ℤ *
                PowerSeries.jacobiCubeSeries ℤ) *
              colSeries 0 1 ^ 4) := by
        ring
      _ = 0 := sub_eq_zero.mpr h4
  have hdiff_zero :
      colSeries 0 4 - (1 + 3 * PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 4 = 0 := by
    calc
      colSeries 0 4 - (1 + 3 * PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 4 =
          ((partitionGenFun ℤ) ^ 3 * PowerSeries.jacobiCubeSeries ℤ) *
            (colSeries 0 4 - (1 + 3 * PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 4) := by
        rw [partitionGenFun_pow_three_mul_jacobiCubeSeries ℤ, one_mul]
      _ = (partitionGenFun ℤ) ^ 3 *
            (PowerSeries.jacobiCubeSeries ℤ *
              (colSeries 0 4 - (1 + 3 * PowerSeries.sigma1Series ℤ) * colSeries 0 1 ^ 4)) := by
        ring
      _ = 0 := by rw [hprod_zero, mul_zero]
  have hcol := sub_eq_zero.mp hdiff_zero
  have h12 : ((partitionGenFun ℤ) ^ 3) ^ 4 = (partitionGenFun ℤ) ^ 12 :=
    partitionGenFun_pow_three_mul_pow_eq ℤ 4
  rw [hcol, colSeries_one 0]
  calc
    (1 + 3 * PowerSeries.sigma1Series ℤ) * (PowerSeries.X * (partitionGenFun ℤ) ^ 3) ^ 4 =
        PowerSeries.X ^ 4 *
          ((1 + 3 * PowerSeries.sigma1Series ℤ) * ((partitionGenFun ℤ) ^ 3) ^ 4) := by
      ring
    _ = PowerSeries.X ^ 4 *
          ((1 + 3 * PowerSeries.sigma1Series ℤ) * (partitionGenFun ℤ) ^ 12) := by
      rw [h12]

/-- Column-`5` generating function of OEIS A355350 (`r = 0`):
`10 * colSeries 0 5 = (10 + 59 Σ₁ + 27 Σ₁^2 + θ Σ₁) * X^5 * P(X)^15`. -/
theorem ten_mul_colSeries_zero_five :
    10 * colSeries 0 5 =
      (10 + 59 * PowerSeries.sigma1Series ℤ + 27 * (PowerSeries.sigma1Series ℤ) ^ 2 +
        eulerTheta (PowerSeries.sigma1Series ℤ)) *
        PowerSeries.X ^ 5 * (partitionGenFun ℤ) ^ 15 := by
  have heq := pairedBinomSeries_sum_colSeries_five
  rw [pairedBinomSeries_one_eq, pairedBinomSeries_two_eq, pairedBinomSeries_three_eq,
    pairedBinomSeries_four_eq] at heq
  have hderiv : eulerTheta (PowerSeries.jacobiCubeSeries ℤ) =
      -3 * PowerSeries.sigma1Series ℤ * PowerSeries.jacobiCubeSeries ℤ :=
    PowerSeries.X_mul_derivative_jacobiCubeSeries ℤ
  have hS5_30 := thirty_mul_pairedBinomSeries_five
  rw [pairedBinomSeries_one_eq] at hS5_30
  have hS5 := ten_mul_S5_of_logDeriv hderiv hS5_30
  have hA1 : colSeries 0 1 = PowerSeries.X * (partitionGenFun ℤ) ^ 3 := colSeries_one 0
  have hA2 : colSeries 0 2 = PowerSeries.X ^ 2 * ((partitionGenFun ℤ) ^ 3) ^ 2 := by
    rw [colSeries_zero_two, colSeries_one 0]
    ring
  have hA3 : colSeries 0 3 =
      (1 + PowerSeries.sigma1Series ℤ) * PowerSeries.X ^ 3 * ((partitionGenFun ℤ) ^ 3) ^ 3 := by
    rw [colSeries_zero_three, ← partitionGenFun_pow_three_mul_pow_eq ℤ 3]
    ring
  have hA4 : colSeries 0 4 =
      (1 + 3 * PowerSeries.sigma1Series ℤ) * PowerSeries.X ^ 4 *
        ((partitionGenFun ℤ) ^ 3) ^ 4 := by
    rw [colSeries_zero_four, ← partitionGenFun_pow_three_mul_pow_eq ℤ 4]
    ring
  have h10 := ten_mul_A5_eq_of_column_eqs heq hA1 hA2 hA3 hA4
    (partitionGenFun_pow_three_mul_jacobiCubeSeries ℤ) hS5
  rwa [partitionGenFun_pow_three_mul_pow_eq ℤ 5] at h10

/-! ### 3. Coefficient Extraction & Challenge-Matching Proofs -/

theorem coeff_sigma1Series_mul_eq_sum_Icc (P : PowerSeries ℤ) (m : ℕ) :
    (PowerSeries.sigma1Series ℤ * P).coeff m =
      ∑ r ∈ Finset.Icc 1 m, (ArithmeticFunction.sigma 1 r : ℤ) * P.coeff (m - r) := by
  rw [PowerSeries.coeff_mul]
  have hsplit :
      ∑ p ∈ Finset.antidiagonal m, (PowerSeries.sigma1Series ℤ).coeff p.1 * P.coeff p.2 =
        ∑ p ∈ (Finset.antidiagonal m).filter (fun p => p.1 ≠ 0),
          (PowerSeries.sigma1Series ℤ).coeff p.1 * P.coeff p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp0 : p.1 = 0
    · simp [hp0]
    · simp [hp0]
  rw [hsplit]
  refine Finset.sum_bij (fun p _ => p.1)
    (fun p hp => ?_)
    (fun p₁ hp₁ p₂ hp₂ h1 => ?_)
    (fun r hr => ?_)
    (fun p hp => ?_)
  · obtain ⟨had, hp0⟩ := Finset.mem_filter.mp hp
    have hsum := Finset.mem_antidiagonal.mp had
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have had1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp₁).1
    have had2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp₂).1
    ext
    · exact h1
    · omega
  · obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
    refine ⟨(r, m - r),
      Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩, rfl⟩
  · have had := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
    have hp2 : p.2 = m - p.1 := by omega
    rw [PowerSeries.coeff_sigma1Series, hp2]

theorem hanna_param_conjecture_C1_proof (r : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    TParam r n 1 = (coloredPartitionCount 3 (n - 1) : ℤ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rw [← coeff_colSeries, colSeries_one r, PowerSeries.coeff_succ_X_mul,
    Nat.succ_sub_one, coeff_partitionGenFun_pow ℤ 3 m]

theorem hanna_param_conjecture_C2_proof (r : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    TParam r n 2 = (r + 1) * (coloredPartitionCount 6 (n - 2) : ℤ) := by
  have hC : (r + 1 : PowerSeries ℤ) = PowerSeries.C (r + 1) := by simp
  rw [← coeff_colSeries, colSeries_two_eq r, hC, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  simp only [hn, ↓reduceIte, coeff_partitionGenFun_pow ℤ 6 (n - 2)]

theorem hanna_conjecture_C1_proof (n : ℕ) (hn : 1 ≤ n) :
    T n 1 = (coloredPartitionCount 3 (n - 1) : ℤ) := by
  rw [T_eq_TParam_zero]
  exact hanna_param_conjecture_C1_proof 0 n hn

theorem hanna_conjecture_C2_proof (n : ℕ) (hn : 2 ≤ n) :
    T n 2 = (coloredPartitionCount 6 (n - 2) : ℤ) := by
  rw [T_eq_TParam_zero, hanna_param_conjecture_C2_proof 0 n hn]
  ring

theorem hanna_column_3_sigma1_proof (n : ℕ) (hn : 3 ≤ n) :
    T n 3 =
      ((coloredPartitionCount 9 (n - 3) +
        ∑ r ∈ Finset.Icc 1 (n - 3),
          ArithmeticFunction.sigma 1 r * coloredPartitionCount 9 (n - 3 - r) : ℕ) : ℤ) := by
  rw [← coeff_colSeries_zero, colSeries_zero_three, PowerSeries.coeff_X_pow_mul']
  simp only [hn, ↓reduceIte]
  rw [add_mul, one_mul, map_add, coeff_partitionGenFun_pow ℤ 9 (n - 3),
    coeff_sigma1Series_mul_eq_sum_Icc]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_partitionGenFun_pow ℤ 9 (n - 3 - r)]

theorem hanna_column_4_sigma1_proof (n : ℕ) (hn : 4 ≤ n) :
    T n 4 =
      ((coloredPartitionCount 12 (n - 4) +
        3 * ∑ r ∈ Finset.Icc 1 (n - 4),
          ArithmeticFunction.sigma 1 r * coloredPartitionCount 12 (n - 4 - r) : ℕ) : ℤ) := by
  rw [← coeff_colSeries_zero, colSeries_zero_four, PowerSeries.coeff_X_pow_mul']
  simp only [hn, ↓reduceIte]
  rw [add_mul, one_mul, mul_assoc (3 : PowerSeries ℤ), map_add, PowerSeries.coeff_ofNat_mul,
    coeff_partitionGenFun_pow ℤ 12 (n - 4), coeff_sigma1Series_mul_eq_sum_Icc]
  push_cast
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_partitionGenFun_pow ℤ 12 (n - 4 - r)]

theorem hanna_column_5_sigma1_proof (n : ℕ) (hn : 5 ≤ n) :
    10 * T n 5 =
      ((10 * coloredPartitionCount 15 (n - 5) +
        ∑ r ∈ Finset.Icc 1 (n - 5),
          ((59 + r) * ArithmeticFunction.sigma 1 r +
            27 * ∑ j ∈ Finset.Icc 1 (r - 1),
              ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (r - j)) *
            coloredPartitionCount 15 (n - 5 - r) : ℕ) : ℤ) := by
  rw [← coeff_colSeries_zero]
  exact ten_mul_coeff_A5_sigma1 ten_mul_colSeries_zero_five
    (coeff_partitionGenFun_pow ℤ 15) (PowerSeries.coeff_sigma1Series ℤ) n hn

theorem pairedBinomSeries_exists_operatorPoly_proof (r : ℕ) (_hr : 1 ≤ r) :
    ∃ P : Polynomial ℤ,
      P.natDegree ≤ (r - 1) / 2 ∧
        ((2 : ℤ) ^ (r - 1) * (Nat.factorial r : ℤ)) • pairedBinomSeries r =
          (Polynomial.aeval (eulerThetaEnd ℤ) P) (pairedBinomSeries 1) :=
  ⟨operatorPoly r, natDegree_operatorPoly_le r, smul_pairedBinomSeries_eq_aeval_operatorPoly r⟩

end OeisA355350
