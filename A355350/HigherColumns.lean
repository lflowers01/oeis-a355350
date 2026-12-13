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
public import A355350.Pairing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Higher-Column Differential Operators & Column `k = 5` Quasimodular Reduction for OEIS A355350

This module develops the univariate Euler differential operator calculus on `R⟦X⟧`, proves for
every binomial-order index `r : ℕ` (`1 ≤ r`, distinct from the integer parameter of
`IsHannaParamSeries`) the scaled integer-polynomial operator reduction
`((2 : ℤ) ^ (r - 1) * (r ! : ℤ)) • pairedBinomSeries r = (aeval (eulerThetaEnd ℤ) P_r) (pairedBinomSeries 1)`
with `P_r ∈ ℤ[X]` of degree `≤ ⌊(r - 1) / 2⌋` (a direct odd-falling-factorial Lean proof of a
sufficient integer scaling for a consequence of the Euler-operator formulas of Andrews and Rose,
*J. Reine Angew. Math.* 2013, `doi:10.1515/crelle.2011.179`, `arXiv:1010.5769`, whose Corollary 2
with MacMahon's change of basis already gives integer coefficients upon multiplying by `r!`), and
derives the low-order quasimodular elimination and `σ₁`-convolution formula for Column `k = 5`.
-/

@[expose] public section

namespace OeisA355350

open scoped PowerSeries.WithPiTopology

/-! ### 0. Internal Univariate Power-Series Coefficient Helpers -/

private theorem coeff_mul_eq_sum_range_succ {R : Type*} [Semiring R]
    (f g : PowerSeries R) (n : ℕ) :
    (f * g).coeff n = ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i) := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [Finset.mem_range]
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_antidiagonal] at hp₁ hp₂
    ext
    · exact heq
    · omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨(i, n - i), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have h2 : p.2 = n - p.1 := by omega
    rw [h2]

private theorem coeff_X_pow_eq {R : Type*} [Semiring R] (k d : ℕ) :
    (PowerSeries.X ^ k : PowerSeries R).coeff d = if d = k then 1 else 0 := by
  have hX : (PowerSeries.X ^ k : PowerSeries R) = PowerSeries.monomial k 1 := by
    rw [PowerSeries.monomial_eq_C_mul_X_pow, map_one, one_mul]
  rw [hX, PowerSeries.coeff_monomial]

private theorem coeff_C_eq {R : Type*} [Semiring R] (c : R) (d : ℕ) :
    (PowerSeries.C c).coeff d = if d = 0 then c else 0 := by
  have hC : PowerSeries.C c = PowerSeries.monomial 0 c := by
    rw [PowerSeries.monomial_eq_C_mul_X_pow, pow_zero, mul_one]
  rw [hC, PowerSeries.coeff_monomial]

private theorem coeff_C_mul_eq {R : Type*} [Semiring R] (c : R) (f : PowerSeries R) (d : ℕ) :
    (PowerSeries.C c * f).coeff d = c * f.coeff d := by
  rw [coeff_mul_eq_sum_range_succ]
  rw [Finset.sum_eq_single 0]
  · simp [coeff_C_eq]
  · intro b _ hb
    simp [coeff_C_eq, hb]
  · simp

private theorem coeff_ofNat_eq {R : Type*} [Semiring R] (k : ℕ) [k.AtLeastTwo] (d : ℕ) :
    (OfNat.ofNat k : PowerSeries R).coeff d = if d = 0 then (OfNat.ofNat k : R) else 0 := by
  rw [← map_ofNat PowerSeries.C k, coeff_C_eq]

private theorem coeff_ofNat_mul {R : Type*} [Semiring R] (k : ℕ) [k.AtLeastTwo]
    (f : PowerSeries R) (d : ℕ) :
    ((OfNat.ofNat k : PowerSeries R) * f).coeff d = (OfNat.ofNat k : R) * f.coeff d := by
  rw [← map_ofNat PowerSeries.C k, coeff_C_mul_eq]

private theorem intCast_eq_C (z : ℤ) : (z : PowerSeries ℤ) = PowerSeries.C z := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp [Int.cast_negSucc]

private theorem coeff_X_mul_zero {R : Type*} [Semiring R] (f : PowerSeries R) :
    (PowerSeries.X * f).coeff 0 = 0 := by
  rw [coeff_mul_eq_sum_range_succ, Finset.sum_range_one]
  have hX0 : (PowerSeries.X : PowerSeries R).coeff 0 = 0 := by
    simp
  rw [hX0, zero_mul]

private theorem coeff_X_mul_succ {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) :
    (PowerSeries.X * f).coeff (n + 1) = f.coeff n := by
  rw [coeff_mul_eq_sum_range_succ]
  rw [Finset.sum_eq_single 1]
  · have hX1 : (PowerSeries.X : PowerSeries R).coeff 1 = 1 := by
      simp
    rw [hX1, one_mul, Nat.add_sub_cancel_right]
  · intro i _ hi
    have hXi : (PowerSeries.X : PowerSeries R).coeff i = 0 := by
      simpa [hi] using coeff_X_pow_eq (R := R) 1 i
    rw [hXi, zero_mul]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (by omega))

private theorem coeff_X_pow_mul_of_le {R : Type*} [Semiring R] (f : PowerSeries R)
    {k n : ℕ} (h : k ≤ n) :
    (PowerSeries.X ^ k * f).coeff n = f.coeff (n - k) := by
  rw [coeff_mul_eq_sum_range_succ]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (by omega))

/-! ### 1. Euler Differential Operator (`eulerTheta` & `eulerThetaEnd`) -/

/-- Leibniz product rule for the Euler operator `eulerTheta`. -/
theorem eulerTheta_mul {R : Type*} [CommSemiring R] (f g : PowerSeries R) :
    eulerTheta (f * g) = eulerTheta f * g + f * eulerTheta g := by
  ext n
  rw [map_add, coeff_eulerTheta, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_eulerTheta, coeff_eulerTheta, ← hp, Nat.cast_add]
  ring

@[simp]
theorem eulerThetaEnd_apply {R : Type*} [CommRing R] (f : PowerSeries R) :
    eulerThetaEnd R f = eulerTheta f :=
  rfl

private theorem coeff_eulerThetaEnd_pow {R : Type*} [CommRing R]
    (k : ℕ) (f : PowerSeries R) (n : ℕ) :
    (((eulerThetaEnd R) ^ k) f).coeff n = (n : R) ^ k * f.coeff n := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, eulerThetaEnd_apply, coeff_eulerTheta, ih, pow_succ',
      mul_assoc]

/-- Evaluating a polynomial `P` at `eulerThetaEnd R` multiplies the `n`-th coefficient by
`P.eval (n : R)`. -/
theorem coeff_aeval_eulerThetaEnd {R : Type*} [CommRing R]
    (P : Polynomial R) (f : PowerSeries R) (n : ℕ) :
    ((Polynomial.aeval (eulerThetaEnd R) P) f).coeff n = P.eval (n : R) * f.coeff n := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
    Finset.sum_mul, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul, smul_eq_mul,
    coeff_eulerThetaEnd_pow, mul_assoc]

private theorem natCast_end_apply {R : Type*} [CommRing R] (k : ℕ) (g : PowerSeries R) :
    ((k : Module.End R (PowerSeries R)) g) = (k : R) • g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, LinearMap.add_apply, ih, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul]
    rfl

private theorem intCast_end_apply (c : ℤ) (g : PowerSeries ℤ) :
    ((c : Module.End ℤ (PowerSeries ℤ)) g) = c • g := by
  cases c with
  | ofNat k =>
    exact natCast_end_apply k g
  | negSucc k =>
    have e1 :
        ((Int.negSucc k : Module.End ℤ (PowerSeries ℤ)) g) =
          ((-((k + 1 : ℕ) : Module.End ℤ (PowerSeries ℤ))) g) :=
      congrArg (fun h : Module.End ℤ (PowerSeries ℤ) => h g) (Int.cast_negSucc k)
    have e2 :
        ((-((k + 1 : ℕ) : Module.End ℤ (PowerSeries ℤ))) g) =
          -(((k + 1 : ℕ) : Module.End ℤ (PowerSeries ℤ)) g) :=
      LinearMap.neg_apply ((k + 1 : ℕ) : Module.End ℤ (PowerSeries ℤ)) g
    have e3 :
        -(((k + 1 : ℕ) : Module.End ℤ (PowerSeries ℤ)) g) =
          -(((k + 1 : ℕ) : ℤ) • g) :=
      congrArg Neg.neg (natCast_end_apply (k + 1) g)
    have e4 : -(((k + 1 : ℕ) : ℤ) • g) = (-((k + 1 : ℕ) : ℤ)) • g :=
      (neg_smul ((k + 1 : ℕ) : ℤ) g).symm
    have hk : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := by omega
    exact (((e1.trans e2).trans e3).trans e4).trans (congrArg (· • g) hk)

private theorem coeff_aeval_eulerThetaEnd_int
    (P : Polynomial ℤ) (f : PowerSeries ℤ) (n : ℕ) :
    ((Polynomial.aeval (eulerThetaEnd ℤ) P) f).coeff n = P.eval (n : ℤ) * f.coeff n := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
    Finset.sum_mul, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp]
  have halg :
      (algebraMap ℤ (Module.End ℤ (PowerSeries ℤ)) (P.coeff i)) (((eulerThetaEnd ℤ) ^ i) f) =
        (P.coeff i) • (((eulerThetaEnd ℤ) ^ i) f) :=
    intCast_end_apply (P.coeff i) (((eulerThetaEnd ℤ) ^ i) f)
  refine (congrArg (PowerSeries.coeff n) halg).trans ?_
  rw [map_smul, smul_eq_mul, coeff_eulerThetaEnd_pow, mul_assoc]

/-! ### 2. Universal All-`r` Differential-Operator Polynomial Theorem -/

private theorem factorial_mul_natChoose_int (n r : ℕ) :
    (Nat.factorial r : ℤ) * (Nat.choose n r : ℤ) =
      ∏ j ∈ Finset.range r, ((n : ℤ) - (j : ℤ)) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
      symm
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ r)) ?_
      simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hchoose : (Nat.choose (n + 1) (r + 1) : ℤ) =
          (Nat.choose n r : ℤ) + (Nat.choose n (r + 1) : ℤ) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      have hfact : (Nat.factorial (r + 1) : ℤ) =
          ((r : ℤ) + 1) * (Nat.factorial r : ℤ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hih1 := ih r
      have hih2 := ih (r + 1)
      rw [Finset.prod_range_succ] at hih2
      rw [Finset.prod_range_succ']
      have hprod_shift :
          ∏ j ∈ Finset.range r, (((n + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) =
            ∏ j ∈ Finset.range r, ((n : ℤ) - (j : ℤ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [hprod_shift]
      calc
        (Nat.factorial (r + 1) : ℤ) * (Nat.choose (n + 1) (r + 1) : ℤ)
          = ((r : ℤ) + 1) * ((Nat.factorial r : ℤ) * (Nat.choose n r : ℤ)) +
              (Nat.factorial (r + 1) : ℤ) * (Nat.choose n (r + 1) : ℤ) := by
          rw [hchoose, mul_add, hfact, mul_assoc]
        _ = ((r : ℤ) + 1) * (∏ j ∈ Finset.range r, ((n : ℤ) - (j : ℤ))) +
              (∏ j ∈ Finset.range r, ((n : ℤ) - (j : ℤ))) * ((n : ℤ) - (r : ℤ)) := by
          rw [hih1, hih2]
        _ = (∏ j ∈ Finset.range r, ((n : ℤ) - (j : ℤ))) *
              (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) := by
          push_cast
          ring

/-- Falling-factorial identity `r! * intChoose m r = ∏_{j = 0}^{r - 1} (m - j)` for all `m : ℤ`. -/
theorem factorial_mul_intChoose (m : ℤ) (r : ℕ) :
    (Nat.factorial r : ℤ) * intChoose m r = ∏ j ∈ Finset.range r, (m - (j : ℤ)) := by
  cases m with
  | ofNat n =>
    exact factorial_mul_natChoose_int n r
  | negSucc n =>
    simp only [intChoose]
    calc
      (Nat.factorial r : ℤ) * ((-1 : ℤ) ^ r * (Nat.choose (n + r) r : ℤ))
        = (-1 : ℤ) ^ r * ((Nat.factorial r : ℤ) * (Nat.choose (n + r) r : ℤ)) := by ring
      _ = (-1 : ℤ) ^ r * ∏ j ∈ Finset.range r, (((n + r : ℕ) : ℤ) - (j : ℤ)) := by
        rw [factorial_mul_natChoose_int]
      _ = (-1 : ℤ) ^ r *
            ∏ j ∈ Finset.range r, (((n + r : ℕ) : ℤ) - ((r - 1 - j : ℕ) : ℤ)) := by
        rw [← Finset.prod_range_reflect (fun j => (((n + r : ℕ) : ℤ) - (j : ℤ))) r]
      _ = (∏ _j ∈ Finset.range r, (-1 : ℤ)) *
            ∏ j ∈ Finset.range r, (((n + r : ℕ) : ℤ) - ((r - 1 - j : ℕ) : ℤ)) := by
        rw [Finset.prod_const, Finset.card_range]
      _ = ∏ j ∈ Finset.range r,
            ((-1 : ℤ) * (((n + r : ℕ) : ℤ) - ((r - 1 - j : ℕ) : ℤ))) := by
        rw [← Finset.prod_mul_distrib]
      _ = ∏ j ∈ Finset.range r, (Int.negSucc n - (j : ℤ)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        omega

/-- Auxiliary falling-odd-integer polynomial `g_r(U) = ∏_{j = 0}^{r - 1} (U - (2j + 1))`. -/
noncomputable def fallingOddPoly (r : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (2 * (j : ℤ) + 1))

/-- Universal differential-operator polynomial `P_r(T)` of degree `≤ (r - 1) / 2` such that
`2^(r - 1) * r! * pairedBinomSeries r = P_r(eulerTheta)(pairedBinomSeries 1)` for `r ≥ 1`. -/
noncomputable def operatorPoly (r : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range ((r + 1) / 2),
    Polynomial.C ((fallingOddPoly r).coeff (2 * i + 1)) *
      (Polynomial.C 8 * Polynomial.X + Polynomial.C 1) ^ i

private theorem natDegree_fallingOddPoly_le (r : ℕ) : (fallingOddPoly r).natDegree ≤ r := by
  unfold fallingOddPoly
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.prod_range_succ]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hlin : (Polynomial.X - Polynomial.C (2 * (r : ℤ) + 1)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_C, Nat.max_zero]
      exact Polynomial.natDegree_X_le
    omega

private theorem natDegree_eight_X_add_one_pow_le (i : ℕ) :
    ((Polynomial.C (8 : ℤ) * Polynomial.X + Polynomial.C 1) ^ i).natDegree ≤ i := by
  have hbase : (Polynomial.C (8 : ℤ) * Polynomial.X + Polynomial.C 1).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [Polynomial.natDegree_C, Nat.max_zero]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_X_le
  calc
    ((Polynomial.C (8 : ℤ) * Polynomial.X + Polynomial.C 1) ^ i).natDegree
      ≤ i * (Polynomial.C (8 : ℤ) * Polynomial.X + Polynomial.C 1).natDegree :=
        Polynomial.natDegree_pow_le
    _ ≤ i * 1 := Nat.mul_le_mul_left i hbase
    _ = i := Nat.mul_one i

private theorem natDegree_sum_range_le {R : Type*} [Semiring R]
    (m : ℕ) (f : ℕ → Polynomial R) (d : ℕ) (h : ∀ i ∈ Finset.range m, (f i).natDegree ≤ d) :
    (∑ i ∈ Finset.range m, f i).natDegree ≤ d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact ih fun i hi =>
        h i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    · exact h m (Finset.mem_range.mpr (Nat.lt_succ_self m))

/-- Degree bound `(operatorPoly r).natDegree ≤ (r - 1) / 2` (in particular for all `1 ≤ r`). -/
theorem natDegree_operatorPoly_le (r : ℕ) : (operatorPoly r).natDegree ≤ (r - 1) / 2 := by
  unfold operatorPoly
  refine natDegree_sum_range_le _ _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  refine Polynomial.natDegree_mul_le.trans ?_
  have hpow := natDegree_eight_X_add_one_pow_le i
  rw [Polynomial.natDegree_C, zero_add]
  omega

private theorem eval_fallingOddPoly (r : ℕ) (x : ℤ) :
    (fallingOddPoly r).eval x = ∏ j ∈ Finset.range r, (x - (2 * (j : ℤ) + 1)) := by
  unfold fallingOddPoly
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.eval_mul, ih,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private theorem eval_fallingOddPoly_two_mul_add_one (r : ℕ) (m : ℤ) :
    (fallingOddPoly r).eval (2 * m + 1) =
      (2 : ℤ) ^ r * ((Nat.factorial r : ℤ) * intChoose m r) := by
  rw [eval_fallingOddPoly, factorial_mul_intChoose]
  have htwo : (2 : ℤ) ^ r = ∏ _j ∈ Finset.range r, (2 : ℤ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [htwo, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

private theorem sum_odd_pow_cancel (f : ℕ → ℤ) (r : ℕ) (u : ℤ) :
    ∑ k ∈ Finset.range (r + 1), f k * (u ^ k - (-u) ^ k) =
      2 * u * ∑ i ∈ Finset.range ((r + 1) / 2), f (2 * i + 1) * (u ^ 2) ^ i := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ (n := r + 1), ih]
    rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩
    · have hdiv1 : (2 * q + 1) / 2 = q := by omega
      have hdiv2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      rw [hdiv1, hdiv2, Finset.sum_range_succ, mul_add]
      congr 1
      have hu1 : u ^ (2 * q + 1) = (u ^ 2) ^ q * u := by ring
      have hu2 : (-u) ^ (2 * q + 1) = -((u ^ 2) ^ q * u) := by
        rw [pow_add, pow_one, pow_mul, neg_sq]
        ring
      rw [hu1, hu2]
      ring
    · have hdiv1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have hdiv2 : (2 * q + 1 + 1 + 1) / 2 = q + 1 := by omega
      rw [hdiv1, hdiv2]
      have heven : u ^ (2 * q + 1 + 1) - (-u) ^ (2 * q + 1 + 1) = 0 := by
        have h2 : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
        rw [h2, pow_mul, pow_mul, neg_sq, sub_self]
      rw [heven, mul_zero, add_zero]

private theorem eval_sum_range {R : Type*} [CommSemiring R]
    (m : ℕ) (f : ℕ → Polynomial R) (x : R) :
    (∑ i ∈ Finset.range m, f i).eval x = ∑ i ∈ Finset.range m, (f i).eval x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Polynomial.eval_add, ih, Finset.sum_range_succ]

private theorem eval_operatorPoly (r : ℕ) (t : ℤ) :
    (operatorPoly r).eval t =
      ∑ i ∈ Finset.range ((r + 1) / 2),
        (fallingOddPoly r).coeff (2 * i + 1) * (8 * t + 1) ^ i := by
  unfold operatorPoly
  rw [eval_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Pointwise falling-binomial pairing reduction through `operatorPoly r` evaluated at
`triExp m = m * (m + 1) / 2`. -/
theorem two_pow_factorial_mul_intChoose_pair (r : ℕ) (m : ℤ) :
    (2 : ℤ) ^ (r - 1) * (Nat.factorial r : ℤ) * (intChoose m r - intChoose (-1 - m) r) =
      (2 * m + 1) * (operatorPoly r).eval (triExp m : ℤ) := by
  cases r with
  | zero =>
    have h0 : ∀ z : ℤ, intChoose z 0 = 1 := by
      intro z
      cases z <;> simp [intChoose]
    simp [operatorPoly, h0]
  | succ r =>
    have heval1 := eval_fallingOddPoly_two_mul_add_one (r + 1) m
    have heval2 := eval_fallingOddPoly_two_mul_add_one (r + 1) (-1 - m)
    have hneg : 2 * (-1 - m) + 1 = -(2 * m + 1) := by ring
    rw [hneg] at heval2
    have hdeg : (fallingOddPoly (r + 1)).natDegree < r + 2 := by
      have hle := natDegree_fallingOddPoly_le (r + 1)
      omega
    have hdiff :
        (fallingOddPoly (r + 1)).eval (2 * m + 1) -
          (fallingOddPoly (r + 1)).eval (-(2 * m + 1)) =
          2 * (2 * m + 1) * (operatorPoly (r + 1)).eval (triExp m : ℤ) := by
      rw [Polynomial.eval_eq_sum_range' hdeg (2 * m + 1),
        Polynomial.eval_eq_sum_range' hdeg (-(2 * m + 1)), ← Finset.sum_sub_distrib]
      have hfactor :
          ∑ i ∈ Finset.range (r + 2),
              ((fallingOddPoly (r + 1)).coeff i * (2 * m + 1) ^ i -
                (fallingOddPoly (r + 1)).coeff i * (-(2 * m + 1)) ^ i) =
            ∑ i ∈ Finset.range (r + 2),
              (fallingOddPoly (r + 1)).coeff i *
                ((2 * m + 1) ^ i - (-(2 * m + 1)) ^ i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hfactor, sum_odd_pow_cancel _ (r + 1) (2 * m + 1), eval_operatorPoly]
      have htri : (2 * m + 1) ^ 2 = 8 * (triExp m : ℤ) + 1 := by
        have h2 := two_mul_natCast_triExp m
        linarith [sq (2 * m + 1), show (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 by ring]
      rw [htri]
    have hcomb :
        2 * ((2 : ℤ) ^ r * (Nat.factorial (r + 1) : ℤ) *
          (intChoose m (r + 1) - intChoose (-1 - m) (r + 1))) =
          2 * ((2 * m + 1) * (operatorPoly (r + 1)).eval (triExp m : ℤ)) := by
      calc
        2 * ((2 : ℤ) ^ r * (Nat.factorial (r + 1) : ℤ) *
            (intChoose m (r + 1) - intChoose (-1 - m) (r + 1)))
          = (2 : ℤ) ^ (r + 1) * ((Nat.factorial (r + 1) : ℤ) * intChoose m (r + 1)) -
              (2 : ℤ) ^ (r + 1) * ((Nat.factorial (r + 1) : ℤ) * intChoose (-1 - m) (r + 1)) := by
          rw [pow_succ']
          ring
        _ = (fallingOddPoly (r + 1)).eval (2 * m + 1) -
              (fallingOddPoly (r + 1)).eval (-(2 * m + 1)) := by
          rw [← heval1, ← heval2]
        _ = 2 * ((2 * m + 1) * (operatorPoly (r + 1)).eval (triExp m : ℤ)) := by
          rw [hdiff, mul_assoc]
    simp only [Nat.add_sub_cancel]
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hcomb

/-- Strict monotonicity of the triangular exponent `m * (m + 1) / 2` on `ℕ`. -/
theorem tri_nat_strictMono : StrictMono (fun m : ℕ => m * (m + 1) / 2) := by
  intro a b hab
  dsimp only
  have h1 : a + 1 ≤ b := hab
  have h2 : (a + 1) * (a + 1 + 1) ≤ b * (b + 1) := Nat.mul_le_mul h1 (by omega)
  have h3 : (a + 1) * (a + 1 + 1) = a * (a + 1) + 2 * a + 2 := by ring
  omega

theorem coeff_pairedBinomTerm (r m d : ℕ) :
    (pairedBinomTerm r m).coeff d =
      if d = m * (m + 1) / 2 then
        (-1 : ℤ) ^ m * (intChoose (m : ℤ) r - intChoose (-1 - (m : ℤ)) r)
      else 0 := by
  unfold pairedBinomTerm
  have hC :
      ((-1 : PowerSeries ℤ) ^ m) *
        ((intChoose (m : ℤ) r - intChoose (-1 - (m : ℤ)) r : ℤ) : PowerSeries ℤ) =
        PowerSeries.C ((-1 : ℤ) ^ m * (intChoose (m : ℤ) r - intChoose (-1 - (m : ℤ)) r)) := by
    rw [intCast_eq_C, map_mul, map_pow, map_neg, map_one]
  rw [hC, ← PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.coeff_monomial]

/-- At `r = 1`, `pairedBinomTerm 1 m` coincides with the `m`-th Jacobi cube summand. -/
theorem pairedBinomTerm_one (m : ℕ) :
    pairedBinomTerm 1 m =
      ((-1 : PowerSeries ℤ) ^ m) * ((2 * m + 1 : ℕ) : PowerSeries ℤ) *
        PowerSeries.X ^ (m * (m + 1) / 2) := by
  unfold pairedBinomTerm
  have h1 : intChoose (m : ℤ) 1 - intChoose (-1 - (m : ℤ)) 1 = ((2 * m + 1 : ℕ) : ℤ) := by
    have hm : (-1 - (m : ℤ)) = Int.negSucc m := by omega
    rw [hm]
    simp only [intChoose, Nat.choose_one_right, pow_one]
    push_cast
    ring
  rw [h1, Int.cast_natCast]

/-- Exact coefficient of `pairedBinomSeries r` at a triangular index `m * (m + 1) / 2`. -/
theorem coeff_pairedBinomSeries_tri (r m : ℕ) :
    (pairedBinomSeries r).coeff (m * (m + 1) / 2) =
      (-1 : ℤ) ^ m * (intChoose (m : ℤ) r - intChoose (-1 - (m : ℤ)) r) := by
  unfold pairedBinomSeries
  rw [PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single m]
  · simp [coeff_pairedBinomTerm]
  · intro b _ hbm
    rw [coeff_pairedBinomTerm, ite_eq_right_iff]
    intro htri
    exact False.elim (hbm (tri_nat_strictMono.injective htri.symm))
  · intro hmem
    exfalso
    have hle : m ≤ m * (m + 1) / 2 := by
      have h := le_triExp_natCast m
      rwa [triExp_natCast] at h
    exact hmem (Finset.mem_range.mpr (by omega))

/-- Every non-triangular coefficient of `pairedBinomSeries r` vanishes. -/
theorem coeff_pairedBinomSeries_of_forall_ne (r d : ℕ) (hd : ∀ m : ℕ, m * (m + 1) / 2 ≠ d) :
    (pairedBinomSeries r).coeff d = 0 := by
  unfold pairedBinomSeries
  rw [PowerSeries.coeff_mk]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_pairedBinomTerm, ite_eq_right_iff]
  intro h
  exact False.elim (hd m h.symm)

/-- At `r = 1`, `[X^(m*(m+1)/2)] (pairedBinomSeries 1) = (-1)^m * (2m + 1)`. -/
theorem coeff_pairedBinomSeries_one_tri (m : ℕ) :
    (pairedBinomSeries 1).coeff (m * (m + 1) / 2) = (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) := by
  rw [coeff_pairedBinomSeries_tri]
  congr 1
  have hm : (-1 - (m : ℤ)) = Int.negSucc m := by omega
  rw [hm]
  simp only [intChoose, Nat.choose_one_right, pow_one]
  push_cast
  ring

/-- Unconditional convergence `HasSum (pairedBinomTerm r) (pairedBinomSeries r)` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_pairedBinomSeries (r : ℕ) :
    HasSum (pairedBinomTerm r) (pairedBinomSeries r) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  unfold pairedBinomSeries
  rw [PowerSeries.coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  rw [Finset.mem_range, not_lt] at hm
  have hle : m ≤ m * (m + 1) / 2 := by
    have h := le_triExp_natCast m
    rwa [triExp_natCast] at h
  rw [coeff_pairedBinomTerm, ite_eq_right_iff]
  omega

/-- `pairedBinomSeries 1` has the exact `HasSum` of Jacobi's cube series. -/
theorem hasSum_jacobi_pairedBinomSeries_one :
    HasSum
      (fun m : ℕ =>
        ((-1 : PowerSeries ℤ) ^ m) * ((2 * m + 1 : ℕ) : PowerSeries ℤ) *
          PowerSeries.X ^ (m * (m + 1) / 2))
      (pairedBinomSeries 1) :=
  (hasSum_pairedBinomSeries 1).congr_fun fun m => (pairedBinomTerm_one m).symm

/-- Universal all-`r` differential-operator identity:
`(2^(r - 1) * r!) • pairedBinomSeries r = P_r(eulerTheta)(pairedBinomSeries 1)`. -/
theorem smul_pairedBinomSeries_eq_aeval_operatorPoly (r : ℕ) :
    ((2 : ℤ) ^ (r - 1) * (Nat.factorial r : ℤ)) • pairedBinomSeries r =
      (Polynomial.aeval (eulerThetaEnd ℤ) (operatorPoly r)) (pairedBinomSeries 1) := by
  ext d
  rw [map_smul, smul_eq_mul, coeff_aeval_eulerThetaEnd_int]
  by_cases h : ∃ m : ℕ, m * (m + 1) / 2 = d
  · rcases h with ⟨m, rfl⟩
    rw [coeff_pairedBinomSeries_tri, coeff_pairedBinomSeries_one_tri]
    have htri : ((m * (m + 1) / 2 : ℕ) : ℤ) = (triExp (m : ℤ) : ℤ) := by
      rw [triExp_natCast]
    rw [htri]
    have hpair := two_pow_factorial_mul_intChoose_pair r (m : ℤ)
    calc
      (2 : ℤ) ^ (r - 1) * (Nat.factorial r : ℤ) *
          ((-1 : ℤ) ^ m * (intChoose (m : ℤ) r - intChoose (-1 - (m : ℤ)) r))
        = (-1 : ℤ) ^ m *
            ((2 : ℤ) ^ (r - 1) * (Nat.factorial r : ℤ) *
              (intChoose (m : ℤ) r - intChoose (-1 - (m : ℤ)) r)) := by ring
      _ = (-1 : ℤ) ^ m * ((2 * (m : ℤ) + 1) * (operatorPoly r).eval (triExp (m : ℤ) : ℤ)) := by
        rw [hpair]
      _ = (operatorPoly r).eval (triExp (m : ℤ) : ℤ) * ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) := by
        ring
  · simp only [not_exists] at h
    rw [coeff_pairedBinomSeries_of_forall_ne r d h,
      coeff_pairedBinomSeries_of_forall_ne 1 d h, mul_zero, mul_zero]

/-! ### 3. Column `k = 5` Quasimodular Reduction & Exact `σ₁`-Convolution Formula -/

/-- Pairing `m` with `-1 - m` in the degree-`5` falling factorial `120 * C(m, 5)`. -/
theorem binom5_pair_diff (m : ℤ) :
    m * (m - 1) * (m - 2) * (m - 3) * (m - 4) -
      (-1 - m) * (-1 - m - 1) * (-1 - m - 2) * (-1 - m - 3) * (-1 - m - 4) =
      (2 * m + 1) * ((m * (m + 1)) ^ 2 + 58 * (m * (m + 1)) + 120) := by
  ring

/-- Exact integer identity `30 * (C(m, 5) - C(-1 - m, 5)) = (2m + 1) * (30 + 29 t_m + t_m^2)`
where `t_m = m * (m + 1) / 2`. -/
theorem thirty_mul_intChoose_pair_five (m : ℕ) :
    30 * (intChoose (m : ℤ) 5 - intChoose (-1 - (m : ℤ)) 5) =
      (2 * (m : ℤ) + 1) *
        (30 + 29 * ((m * (m + 1) / 2 : ℕ) : ℤ) + ((m * (m + 1) / 2 : ℕ) : ℤ) ^ 2) := by
  have h1 := factorial_mul_intChoose (m : ℤ) 5
  have h2 := factorial_mul_intChoose (-1 - (m : ℤ)) 5
  have hprod : ∀ z : ℤ,
      ∏ j ∈ Finset.range 5, (z - (j : ℤ)) =
        z * (z - 1) * (z - 2) * (z - 3) * (z - 4) := by
    intro z
    simp [Finset.prod_range_succ]
  rw [hprod] at h1 h2
  have hfact : (Nat.factorial 5 : ℤ) = 120 := by decide
  rw [hfact] at h1 h2
  have hpair := binom5_pair_diff (m : ℤ)
  have htri : 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    rw [← triExp_natCast, two_mul_natCast_triExp]
  have h4 :
      4 * (30 * (intChoose (m : ℤ) 5 - intChoose (-1 - (m : ℤ)) 5)) =
        4 * ((2 * (m : ℤ) + 1) *
          (30 + 29 * ((m * (m + 1) / 2 : ℕ) : ℤ) + ((m * (m + 1) / 2 : ℕ) : ℤ) ^ 2)) := by
    calc
      4 * (30 * (intChoose (m : ℤ) 5 - intChoose (-1 - (m : ℤ)) 5))
        = 120 * intChoose (m : ℤ) 5 - 120 * intChoose (-1 - (m : ℤ)) 5 := by ring
      _ = (2 * (m : ℤ) + 1) *
            (((m : ℤ) * ((m : ℤ) + 1)) ^ 2 + 58 * ((m : ℤ) * ((m : ℤ) + 1)) + 120) := by
        rw [h1, h2, hpair]
      _ = (2 * (m : ℤ) + 1) *
            ((2 * ((m * (m + 1) / 2 : ℕ) : ℤ)) ^ 2 +
              58 * (2 * ((m * (m + 1) / 2 : ℕ) : ℤ)) + 120) := by
        rw [← htri]
      _ = 4 * ((2 * (m : ℤ) + 1) *
            (30 + 29 * ((m * (m + 1) / 2 : ℕ) : ℤ) + ((m * (m + 1) / 2 : ℕ) : ℤ) ^ 2)) := by
        ring
  linarith

/-- Explicit differential-operator identity
`30 * pairedBinomSeries 5 = (30 + 29 θ + θ^2)(pairedBinomSeries 1)` in `ℤ⟦X⟧`. -/
theorem thirty_mul_pairedBinomSeries_five :
    (30 : PowerSeries ℤ) * pairedBinomSeries 5 =
      30 * pairedBinomSeries 1 + 29 * eulerTheta (pairedBinomSeries 1) +
        eulerTheta (eulerTheta (pairedBinomSeries 1)) := by
  ext d
  rw [map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
    coeff_eulerTheta, coeff_eulerTheta, coeff_eulerTheta]
  by_cases h : ∃ m : ℕ, m * (m + 1) / 2 = d
  · rcases h with ⟨m, rfl⟩
    rw [coeff_pairedBinomSeries_tri, coeff_pairedBinomSeries_one_tri]
    have h30 := thirty_mul_intChoose_pair_five m
    calc
      (30 : ℤ) * ((-1 : ℤ) ^ m * (intChoose (m : ℤ) 5 - intChoose (-1 - (m : ℤ)) 5))
        = (-1 : ℤ) ^ m * (30 * (intChoose (m : ℤ) 5 - intChoose (-1 - (m : ℤ)) 5)) := by ring
      _ = (-1 : ℤ) ^ m *
            ((2 * (m : ℤ) + 1) *
              (30 + 29 * ((m * (m + 1) / 2 : ℕ) : ℤ) + ((m * (m + 1) / 2 : ℕ) : ℤ) ^ 2)) := by
        rw [h30]
      _ = 30 * ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) +
            29 * (((m * (m + 1) / 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1))) +
            ((m * (m + 1) / 2 : ℕ) : ℤ) *
              (((m * (m + 1) / 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1))) := by
        ring
  · simp only [not_exists] at h
    rw [coeff_pairedBinomSeries_of_forall_ne 5 d h,
      coeff_pairedBinomSeries_of_forall_ne 1 d h]
    ring

/-- Second Euler derivative of `J` from its logarithmic derivative `eulerTheta J = -3 * Sgm1 * J`. -/
theorem eulerTheta_eulerTheta_of_logDeriv {J Sgm1 : PowerSeries ℤ}
    (hderiv : eulerTheta J = -3 * Sgm1 * J) :
    eulerTheta (eulerTheta J) = (9 * Sgm1 ^ 2 - 3 * eulerTheta Sgm1) * J := by
  have hsmul : eulerTheta (-3 * Sgm1) = -3 * eulerTheta Sgm1 := by
    ext n
    have hc : ∀ g : PowerSeries ℤ, (-3 * g).coeff n = -3 * g.coeff n := by
      intro g
      rw [neg_mul, map_neg, coeff_ofNat_mul, ← neg_mul]
    rw [coeff_eulerTheta, hc Sgm1, hc (eulerTheta Sgm1), coeff_eulerTheta]
    ring
  rw [hderiv, eulerTheta_mul, hsmul, hderiv]
  ring

/-- Quasimodular reduction of `10 * S5` in `ℤ⟦X⟧` from `30 * S5 = (30 + 29 θ + θ^2) J` and
`θ J = -3 * Sgm1 * J`. -/
theorem ten_mul_S5_of_logDeriv {J Sgm1 S5 : PowerSeries ℤ}
    (hderiv : eulerTheta J = -3 * Sgm1 * J)
    (hS5 : 30 * S5 = 30 * J + 29 * eulerTheta J + eulerTheta (eulerTheta J)) :
    10 * S5 = (10 - 29 * Sgm1 + 3 * Sgm1 ^ 2 - eulerTheta Sgm1) * J := by
  have h3 :
      (3 : PowerSeries ℤ) * (10 * S5) =
        (3 : PowerSeries ℤ) * ((10 - 29 * Sgm1 + 3 * Sgm1 ^ 2 - eulerTheta Sgm1) * J) := by
    calc
      (3 : PowerSeries ℤ) * (10 * S5) = 30 * S5 := by ring
      _ = 30 * J + 29 * eulerTheta J + eulerTheta (eulerTheta J) := hS5
      _ = 30 * J + 29 * (-3 * Sgm1 * J) + (9 * Sgm1 ^ 2 - 3 * eulerTheta Sgm1) * J := by
        rw [eulerTheta_eulerTheta_of_logDeriv hderiv, hderiv]
      _ = (3 : PowerSeries ℤ) * ((10 - 29 * Sgm1 + 3 * Sgm1 ^ 2 - eulerTheta Sgm1) * J) := by
        ring
  ext n
  have hn : ((3 : PowerSeries ℤ) * (10 * S5)).coeff n =
      ((3 : PowerSeries ℤ) *
        ((10 - 29 * Sgm1 + 3 * Sgm1 ^ 2 - eulerTheta Sgm1) * J)).coeff n :=
    congrArg (fun f => f.coeff n) h3
  rw [coeff_ofNat_mul 3 (10 * S5) n,
    coeff_ofNat_mul 3 ((10 - 29 * Sgm1 + 3 * Sgm1 ^ 2 - eulerTheta Sgm1) * J) n] at hn
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) hn

/-- Algebraic elimination of Column `k = 5`: expresses `10 * A5` as a weight-`≤ 4` quasimodular
polynomial in `(Σ₁, θ Σ₁)` times `X^5 * P3^5`. -/
theorem ten_mul_A5_eq_of_column_eqs
    {J P3 Sgm1 A1 A2 A3 A4 A5 S5 : PowerSeries ℤ}
    (heq :
      J * A5 + (-J) * (2 * A1 * A4 + 2 * A2 * A3) +
        ((1 - Sgm1) * J) * (3 * A1 ^ 2 * A3 + 3 * A1 * A2 ^ 2) +
        ((-1 + 2 * Sgm1) * J) * (4 * A1 ^ 3 * A2) + S5 * A1 ^ 5 = 0)
    (hA1 : A1 = PowerSeries.X * P3)
    (hA2 : A2 = PowerSeries.X ^ 2 * P3 ^ 2)
    (hA3 : A3 = (1 + Sgm1) * PowerSeries.X ^ 3 * P3 ^ 3)
    (hA4 : A4 = (1 + 3 * Sgm1) * PowerSeries.X ^ 4 * P3 ^ 4)
    (hinv : P3 * J = 1)
    (hS5 : 10 * S5 = (10 - 29 * Sgm1 + 3 * Sgm1 ^ 2 - eulerTheta Sgm1) * J) :
    10 * A5 =
      (10 + 59 * Sgm1 + 27 * Sgm1 ^ 2 + eulerTheta Sgm1) * PowerSeries.X ^ 5 * P3 ^ 5 := by
  suffices hsub :
      10 * A5 -
        (10 + 59 * Sgm1 + 27 * Sgm1 ^ 2 + eulerTheta Sgm1) * PowerSeries.X ^ 5 * P3 ^ 5 = 0 from
    sub_eq_zero.mp hsub
  calc
    10 * A5 -
        (10 + 59 * Sgm1 + 27 * Sgm1 ^ 2 + eulerTheta Sgm1) * PowerSeries.X ^ 5 * P3 ^ 5
      = 1 * (10 * A5) +
          1 * ((-20 - 30 * Sgm1 - 30 * Sgm1 ^ 2) * PowerSeries.X ^ 5 * P3 ^ 5) +
          1 * ((10 - 29 * Sgm1 + 3 * Sgm1 ^ 2 - eulerTheta Sgm1) *
            PowerSeries.X ^ 5 * P3 ^ 5) -
          10 * P3 * 0 := by ring
    _ = (P3 * J) * (10 * A5) +
          (P3 * J) * ((-20 - 30 * Sgm1 - 30 * Sgm1 ^ 2) * PowerSeries.X ^ 5 * P3 ^ 5) +
          (P3 * J) * ((10 - 29 * Sgm1 + 3 * Sgm1 ^ 2 - eulerTheta Sgm1) *
            PowerSeries.X ^ 5 * P3 ^ 5) -
          10 * P3 * (J * A5 + (-J) * (2 * A1 * A4 + 2 * A2 * A3) +
            ((1 - Sgm1) * J) * (3 * A1 ^ 2 * A3 + 3 * A1 * A2 ^ 2) +
            ((-1 + 2 * Sgm1) * J) * (4 * A1 ^ 3 * A2) + S5 * A1 ^ 5) := by
      rw [hinv, heq]
    _ = (P3 * ((10 - 29 * Sgm1 + 3 * Sgm1 ^ 2 - eulerTheta Sgm1) * J - 10 * S5)) *
          (PowerSeries.X ^ 5 * P3 ^ 5) := by
      rw [hA1, hA2, hA3, hA4]
      ring
    _ = 0 := by
      rw [← hS5, sub_self, mul_zero, zero_mul]

private theorem sum_range_succ_mul_eq_Icc_of_zero {g : ℕ → ℤ} (hg0 : g 0 = 0)
    {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range (r + 1), g j * g (r - j) =
      ∑ j ∈ Finset.Icc 1 (r - 1), g j * g (r - j) := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · have hr2 : Finset.range 2 = {0, 1} := by decide
    have hIcc : Finset.Icc 1 0 = ∅ := by decide
    rw [hr2, hIcc, Finset.sum_pair (by decide), Finset.sum_empty]
    simp [hg0]
  · have hset : Finset.range (r + 1) = insert 0 (insert r (Finset.Icc 1 (r - 1))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : 0 ∉ insert r (Finset.Icc 1 (r - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hr_not : r ∉ Finset.Icc 1 (r - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert h0, Finset.sum_insert hr_not, Nat.sub_self, hg0, zero_mul,
      mul_zero, zero_add, zero_add]

/-- Exact `σ₁`-convolution and `p_15` coefficient formula for `10 * [X^n] A5` (`n ≥ 5`). -/
theorem ten_mul_coeff_A5_sigma1
    {A5 Sgm1 P15 : PowerSeries ℤ}
    (hA5 :
      10 * A5 = (10 + 59 * Sgm1 + 27 * Sgm1 ^ 2 + eulerTheta Sgm1) * PowerSeries.X ^ 5 * P15)
    (hP15 : ∀ m, P15.coeff m = (coloredPartitionCount 15 m : ℤ))
    (hSgm1 : ∀ r, Sgm1.coeff r = (ArithmeticFunction.sigma 1 r : ℤ))
    (n : ℕ) (hn : 5 ≤ n) :
    10 * A5.coeff n =
      ((10 * coloredPartitionCount 15 (n - 5) +
        ∑ r ∈ Finset.Icc 1 (n - 5),
          ((59 + r) * ArithmeticFunction.sigma 1 r +
            27 * ∑ j ∈ Finset.Icc 1 (r - 1),
              ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (r - j)) *
            coloredPartitionCount 15 (n - 5 - r) : ℕ) : ℤ) := by
  set Q : PowerSeries ℤ := 10 + 59 * Sgm1 + 27 * Sgm1 ^ 2 + eulerTheta Sgm1
  have hS0 : Sgm1.coeff 0 = 0 := by
    rw [hSgm1 0, ArithmeticFunction.map_zero, Nat.cast_zero]
  have hQ0 : Q.coeff 0 = 10 := by
    have hsq0 : (Sgm1 ^ 2).coeff 0 = 0 := by
      rw [sq, coeff_mul_eq_sum_range_succ, Finset.sum_range_one, Nat.sub_zero, hS0, zero_mul]
    change (10 + 59 * Sgm1 + 27 * Sgm1 ^ 2 + eulerTheta Sgm1).coeff 0 = 10
    rw [map_add, map_add, map_add, coeff_ofNat_eq, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_eulerTheta, hS0, hsq0]
    norm_num
  have hQr : ∀ r : ℕ, 1 ≤ r →
      Q.coeff r =
        (59 + (r : ℤ)) * (ArithmeticFunction.sigma 1 r : ℤ) +
          27 * ∑ j ∈ Finset.Icc 1 (r - 1),
            (ArithmeticFunction.sigma 1 j : ℤ) * (ArithmeticFunction.sigma 1 (r - j) : ℤ) := by
    intro r hr
    have hr0 : r ≠ 0 := by omega
    have hsq : (Sgm1 ^ 2).coeff r =
        ∑ j ∈ Finset.Icc 1 (r - 1),
          (ArithmeticFunction.sigma 1 j : ℤ) * (ArithmeticFunction.sigma 1 (r - j) : ℤ) := by
      rw [sq, coeff_mul_eq_sum_range_succ,
        sum_range_succ_mul_eq_Icc_of_zero (g := fun j => Sgm1.coeff j) hS0 hr]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hSgm1 j, hSgm1 (r - j)]
    have h10r : (10 : PowerSeries ℤ).coeff r = 0 := by
      rw [coeff_ofNat_eq, ite_eq_right_iff]
      intro h
      exact False.elim (hr0 h)
    change (10 + 59 * Sgm1 + 27 * Sgm1 ^ 2 + eulerTheta Sgm1).coeff r = _
    rw [map_add, map_add, map_add, h10r, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_eulerTheta, hSgm1 r, hsq]
    ring
  have hlhs : 10 * A5.coeff n = (Q * P15).coeff (n - 5) := by
    have h1 : 10 * A5.coeff n = (10 * A5).coeff n := (coeff_ofNat_mul 10 A5 n).symm
    have hcomm : Q * PowerSeries.X ^ 5 * P15 = PowerSeries.X ^ 5 * (Q * P15) := by ring
    rw [h1, hA5, hcomm, coeff_X_pow_mul_of_le (Q * P15) hn]
  rw [hlhs, coeff_mul_eq_sum_range_succ]
  set m : ℕ := n - 5
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : 0 ∉ Finset.Icc 1 m := by
    simp
  rw [hrange, Finset.sum_insert h0_not, Nat.sub_zero, hQ0, hP15 m]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  rw [hQr r hr.1, hP15 (m - r)]

end OeisA355350
