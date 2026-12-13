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

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Int

/-!
# Challenge: Paul D. Hanna's Jacobi-Partition Conjectures and Higher-Column Formulas (OEIS A355350)

*Primary source of conjecture statements:* Paul D. Hanna, [OEIS A355350](https://oeis.org/A355350)
(authored Jun 29, 2022; approved `revision = 7`, `time = 2022-06-30T10:39:21-04:00`, retrieved
`2026-12-13` via `https://oeis.org/search?q=id:A355350&fmt=json`, and archived in `oeis/oeisdata`
commit `a127d46de33c653c365bc87c6eea87620fd4dba7` at `seq/A355/A355350.seq`).

In OEIS A355350 (`r = 0`), Hanna defines the bivariate generating function
`A(x, y) = ∑_{n ≥ 0} x^n ∑_{k = 0}^n T(n, k) y^k` over `ℤ` by the bi-infinite functional equation
`x * y = ∑_{m = -∞}^{+∞} (-1)^m * x^(m * (m + 1) / 2) * A(x, y)^m`, records the Jacobi triple product
specialization (Formula `(2)`) and a row-by-row PARI recursion, and poses two open conjectures:

* **Conjecture (C.1) (`hanna_conjecture_C1`):** `T(n, 1) = p_3(n - 1)` (`OEIS A000716`, `n ≥ 1`).
* **Conjecture (C.2) (`hanna_conjecture_C2`):** `T(n, 2) = p_6(n - 2)` (`OEIS A023005`, `n ≥ 2`).

This module also states global existence and uniqueness in `ℤ⟦x, y⟧ = MvPowerSeries (Fin 2) ℤ` and
Columns `1` and `2` across the `r : ℤ` family `x * y * A_r^r = ∑_{m ∈ ℤ} (-1)^m x^(m(m+1)/2) A_r^m`
(at `r = 1`, recovering in `ℤ⟦x, y⟧` the all-row recursive Column-`1` and Column-`2` identities
for OEIS A355360 proved via modulo-`y^3` reduction in `Foundation-0/math0`,
`lean/Math0/Frontier/OEIS/A355360.lean`, commit `9d3d4159419c3ceda50506518ee58d71f225465b`,
Oct 29, 2026), exact quasimodular `σ₁`-convolution formulas for Columns `3`, `4`, and `5`, the
scaled integer-polynomial differential-operator reduction `2^(r-1) * r! * S_r(X) = P(X d/dX) S_1(X)`
for binomial order `r ≥ 1` (`r : ℕ`, clearing denominators in the Euler-operator hierarchy of
Andrews and Rose, `doi:10.1515/crelle.2011.179`, `arXiv:1010.5769`), a Mathlib `PowerSeries`
statement of Jacobi's classical 1829 cube identity (with prior cube, triple-product, or
3-dissection formalizations in `AxiomMath/RogersRamanujan` commit
`dd2ad2fe532b84a189812a30e3d3aec15a87eb60` / `arXiv:2607.01544v3`,
`google-deepmind/formal-papers`, `Foundation-0/math0`, `primaryhosting/brockian-mathematics` over
`ZMod 7`, `facebookresearch/atlas-lean`, `yuma-mizuno/KR-mod9-lean`,
`raghavs1729/Research-Math` commit `2fbe0ded702af68698f28916cbdf5a5f3521caef`, Isabelle AFP
`Theta_Functions` release `2026-10-26`, and `tomdif/RamanujanLean` commit
`f80eda88cfdc573ab50c1ccb0c67d41796da489c`; no priority is claimed for it), and
the initial-value check across rows `0 ≤ n ≤ 4` (`15` triangular entries plus `T(0, 1) = 0`).
-/

@[expose] public section

namespace OeisA355350

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

/-- An `r`-colored partition of `n` (a partition of `n` into parts of `r` kinds): an `r`-tuple of
ordinary integer partitions whose weights sum to `n`. -/
abbrev ColoredPartition (r n : ℕ) : Type :=
  {p : Fin r → Σ m : ℕ, Nat.Partition m // ∑ i : Fin r, (p i).1 = n}

/-- Equivalence bounding each color's weight by `n`, witnessing finiteness of
`ColoredPartition r n` without noncomputable choice. -/
def coloredPartitionEquivBounded (r n : ℕ) :
    ColoredPartition r n ≃
      Σ w : {w : Fin r → Fin (n + 1) // ∑ i : Fin r, (w i).1 = n},
        ∀ i : Fin r, Nat.Partition (w.1 i).1 where
  toFun p :=
    ⟨⟨fun i => ⟨(p.1 i).1, Nat.lt_succ_of_le <|
        (Finset.single_le_sum (f := fun j : Fin r => (p.1 j).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq p.2⟩, p.2⟩,
      fun i => (p.1 i).2⟩
  invFun q := ⟨fun i => ⟨(q.1.1 i).1, q.2 i⟩, q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeColoredPartition (r n : ℕ) : Fintype (ColoredPartition r n) :=
  Fintype.ofEquiv _ (coloredPartitionEquivBounded r n).symm

/-- Number of `r`-colored partitions of `n` (`p_3` = OEIS `A000716`, `p_6` = OEIS `A023005`). -/
def coloredPartitionCount (r n : ℕ) : ℕ :=
  Fintype.card (ColoredPartition r n)

theorem coloredPartitionCount_eq_natCard (r n : ℕ) :
    coloredPartitionCount r n = Nat.card (ColoredPartition r n) :=
  Nat.card_eq_fintype_card.symm

/-- Indeterminates `x = X_0` and `y = X_1` in `ℤ⟦x, y⟧ = MvPowerSeries (Fin 2) ℤ`. -/
noncomputable abbrev mvX : MvPowerSeries (Fin 2) ℤ := MvPowerSeries.X 0
noncomputable abbrev mvY : MvPowerSeries (Fin 2) ℤ := MvPowerSeries.X 1

/-- Triangular exponent `m * (m + 1) / 2` as a natural number for any integer `m : ℤ`. -/
def triExp (m : ℤ) : ℕ := (m * (m + 1) / 2).toNat

/-- For every `m : ℤ`, `m * (m + 1) / 2 ≥ 0`, so `triExp m` casts to `m * (m + 1) / 2` in `ℤ`. -/
theorem natCast_triExp (m : ℤ) : (triExp m : ℤ) = m * (m + 1) / 2 := by
  rcases le_or_gt 0 m with hm | hm
  · exact Int.toNat_of_nonneg (Int.ediv_nonneg (mul_nonneg hm (by omega)) (by omega))
  · have hm' : m + 1 ≤ 0 := by omega
    exact Int.toNat_of_nonneg
      (Int.ediv_nonneg (mul_nonneg_of_nonpos_of_nonpos (by omega) hm') (by omega))

/-- The `m`-th summand `(-1)^m * x^(m * (m + 1) / 2) * A(x, y)^m` (`m ∈ ℤ`) in `ℤ⟦x, y⟧`. -/
noncomputable def hannaTerm (u : (MvPowerSeries (Fin 2) ℤ)ˣ) (m : ℤ) :
    MvPowerSeries (Fin 2) ℤ :=
  (Int.negOnePow m : MvPowerSeries (Fin 2) ℤ) *
    mvX ^ triExp m * ((u ^ m : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ)

/-- Literal bi-infinite functional equation of OEIS A355350:
`A ∈ ℤ⟦x, y⟧` is a unit satisfying `∑_{m ∈ ℤ} (-1)^m * x^(m*(m+1)/2) * A^m = x * y`. -/
def IsHannaSeries (A : MvPowerSeries (Fin 2) ℤ) : Prop :=
  ∃ u : (MvPowerSeries (Fin 2) ℤ)ˣ,
    (u : MvPowerSeries (Fin 2) ℤ) = A ∧ HasSum (hannaTerm u) (mvX * mvY)

/-- Canonical formal power series `A(x, y) ∈ ℤ⟦x, y⟧` satisfying `IsHannaSeries`. -/
noncomputable def hannaSeries : MvPowerSeries (Fin 2) ℤ :=
  Classical.epsilon IsHannaSeries

/-- Coefficient `T(n, k) = [x^n y^k] A(x, y)` of OEIS A355350. -/
noncomputable def T (n k : ℕ) : ℤ :=
  MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) hannaSeries

/-- Parameterized bi-infinite functional equation (`r = 0` is OEIS A355350; `r = 1` is sibling
OEIS A355360, whose recursive all-row `k = 1, 2` identities were proved via modulo-`y^3` reduction
in `Foundation-0/math0` on `2026-10-29`):
`A ∈ ℤ⟦x, y⟧` is a unit satisfying `∑_{m ∈ ℤ} (-1)^m * x^(m*(m+1)/2) * A^m = x * y * A^r`. -/
def IsHannaParamSeries (r : ℤ) (A : MvPowerSeries (Fin 2) ℤ) : Prop :=
  ∃ u : (MvPowerSeries (Fin 2) ℤ)ˣ,
    (u : MvPowerSeries (Fin 2) ℤ) = A ∧
      HasSum (hannaTerm u)
        (mvX * mvY * ((u ^ r : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ))

/-- Canonical formal power series `A_r(x, y) ∈ ℤ⟦x, y⟧` satisfying `IsHannaParamSeries r`. -/
noncomputable def hannaParamSeries (r : ℤ) : MvPowerSeries (Fin 2) ℤ :=
  Classical.epsilon (IsHannaParamSeries r)

/-- Coefficient `T_r(n, k) = [x^n y^k] A_r(x, y)` (`r = 0` is OEIS A355350). -/
noncomputable def TParam (r : ℤ) (n k : ℕ) : ℤ :=
  MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) (hannaParamSeries r)

/-- Monomial index sanity check: `Finsupp.single 0 n + Finsupp.single 1 k` extracts `[x^n y^k]`. -/
theorem coeff_bideg_mvX_pow_mul_mvY_pow (n k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) (mvX ^ n * mvY ^ k) = 1 := by
  rw [mvX, mvY, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial, mul_one, MvPowerSeries.coeff_monomial_same]

/-- The Euler differential operator `θ = X d/dX` on univariate formal power series `R⟦X⟧`. -/
noncomputable def eulerTheta {R : Type*} [CommSemiring R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.derivative f

/-- Applying `eulerTheta` multiplies the `n`-th coefficient by `n`. -/
@[simp]
theorem coeff_eulerTheta {R : Type*} [CommSemiring R] (f : PowerSeries R) (n : ℕ) :
    (eulerTheta f).coeff n = (n : R) * f.coeff n := by
  unfold eulerTheta
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]
    push_cast
    rfl

/-- `R`-linear endomorphism wrapper for `eulerTheta` on `PowerSeries R`. -/
noncomputable def eulerThetaEnd (R : Type*) [CommRing R] : Module.End R (PowerSeries R) where
  toFun := eulerTheta
  map_add' f g := by
    ext n
    simp [coeff_eulerTheta, mul_add]
  map_smul' c f := by
    ext n
    simp [coeff_eulerTheta, mul_left_comm]

/-- Generalized integer binomial coefficient `C(m, k)` for `m : ℤ` and `k : ℕ`. -/
def intChoose : ℤ → ℕ → ℤ
  | Int.ofNat n, k => (Nat.choose n k : ℤ)
  | Int.negSucc n, k => (-1 : ℤ) ^ k * (Nat.choose (n + k) k : ℤ)

/-- The `m`-th summand `(-1)^m * (C(m, r) - C(-1 - m, r)) * X^(m * (m + 1) / 2)` of
`pairedBinomSeries r`. -/
noncomputable def pairedBinomTerm (r m : ℕ) : PowerSeries ℤ :=
  ((-1 : PowerSeries ℤ) ^ m) *
    ((intChoose (m : ℤ) r - intChoose (-1 - (m : ℤ)) r : ℤ) : PowerSeries ℤ) *
    PowerSeries.X ^ (m * (m + 1) / 2)

/-- Univariate paired binomial power series
`∑_{m ≥ 0} (-1)^m * (C(m, r) - C(-1 - m, r)) * X^(m * (m + 1) / 2)` in `ℤ⟦X⟧`. -/
noncomputable def pairedBinomSeries (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => ∑ m ∈ Finset.range (d + 1), (pairedBinomTerm r m).coeff d

/-- Existence and uniqueness of `A(x, y) ∈ ℤ⟦x, y⟧` solving OEIS A355350. -/
theorem hanna_series_exists_unique :
    ∃! A : MvPowerSeries (Fin 2) ℤ, IsHannaSeries A := sorry

/-- Paul D. Hanna's Conjecture (C.1) on OEIS A355350 (Jun 29, 2022): `T(n, 1) = p_3(n - 1)`. -/
theorem hanna_conjecture_C1 (n : ℕ) (hn : 1 ≤ n) :
    T n 1 = (coloredPartitionCount 3 (n - 1) : ℤ) := sorry

/-- Paul D. Hanna's Conjecture (C.2) on OEIS A355350 (Jun 29, 2022): `T(n, 2) = p_6(n - 2)`. -/
theorem hanna_conjecture_C2 (n : ℕ) (hn : 2 ≤ n) :
    T n 2 = (coloredPartitionCount 6 (n - 2) : ℤ) := sorry

/-- Existence and uniqueness for the `r : ℤ` family `x * y * A^r = ∑_{m ∈ ℤ} (-1)^m x^(m(m+1)/2) A^m`. -/
theorem hanna_param_series_exists_unique (r : ℤ) :
    ∃! A : MvPowerSeries (Fin 2) ℤ, IsHannaParamSeries r A := sorry

/-- Universal Column-1 identity across all `r : ℤ`: `T_r(n, 1) = p_3(n - 1)` for `n ≥ 1`
(at `r = 1`, recovering in `ℤ⟦x, y⟧` the all-row recursive Column-1 identity for OEIS A355360
proved via modulo-`y^3` reduction in `Foundation-0/math0`). -/
theorem hanna_param_conjecture_C1 (r : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    TParam r n 1 = (coloredPartitionCount 3 (n - 1) : ℤ) := sorry

/-- Universal Column-2 identity across all `r : ℤ`: `T_r(n, 2) = (r + 1) * p_6(n - 2)` for `n ≥ 2`
(at `r = 1`, recovering in `ℤ⟦x, y⟧` the all-row recursive Column-2 identity for OEIS A355360
proved via modulo-`y^3` reduction in `Foundation-0/math0`). -/
theorem hanna_param_conjecture_C2 (r : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    TParam r n 2 = (r + 1) * (coloredPartitionCount 6 (n - 2) : ℤ) := sorry

/-- Exact `σ₁`-convolution formula for Column `3` of OEIS A355350 (`n ≥ 3`). -/
theorem hanna_column_3_sigma1 (n : ℕ) (hn : 3 ≤ n) :
    T n 3 =
      ((coloredPartitionCount 9 (n - 3) +
        ∑ r ∈ Finset.Icc 1 (n - 3),
          ArithmeticFunction.sigma 1 r * coloredPartitionCount 9 (n - 3 - r) : ℕ) : ℤ) := sorry

/-- Exact `σ₁`-convolution formula for Column `4` of OEIS A355350 (`n ≥ 4`). -/
theorem hanna_column_4_sigma1 (n : ℕ) (hn : 4 ≤ n) :
    T n 4 =
      ((coloredPartitionCount 12 (n - 4) +
        3 * ∑ r ∈ Finset.Icc 1 (n - 4),
          ArithmeticFunction.sigma 1 r * coloredPartitionCount 12 (n - 4 - r) : ℕ) : ℤ) := sorry

/-- Cleared-denominator `σ₁`-convolution formula for Column `5` of OEIS A355350 (`n ≥ 5`). -/
theorem hanna_column_5_sigma1 (n : ℕ) (hn : 5 ≤ n) :
    10 * T n 5 =
      ((10 * coloredPartitionCount 15 (n - 5) +
        ∑ r ∈ Finset.Icc 1 (n - 5),
          ((59 + r) * ArithmeticFunction.sigma 1 r +
            27 * ∑ j ∈ Finset.Icc 1 (r - 1),
              ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (r - j)) *
            coloredPartitionCount 15 (n - 5 - r) : ℕ) : ℤ) := sorry

/-- Scaled integer-polynomial differential-operator reduction for binomial order `r ≥ 1`
(`r : ℕ`, distinct from the integer parameter of `IsHannaParamSeries`):
`2^(r - 1) * r! * S_r(X) = P(X d/dX) S_1(X)` with `deg P ≤ (r - 1) / 2`. -/
theorem pairedBinomSeries_exists_operatorPoly (r : ℕ) (hr : 1 ≤ r) :
    ∃ P : Polynomial ℤ,
      P.natDegree ≤ (r - 1) / 2 ∧
        ((2 : ℤ) ^ (r - 1) * (Nat.factorial r : ℤ)) • pairedBinomSeries r =
          (Polynomial.aeval (eulerThetaEnd ℤ) P) (pairedBinomSeries 1) := sorry

/-- Jacobi's classical cube identity (1829) in `ℤ⟦X⟧`:
`∏_{n ≥ 1} (1 - X^n)^3 = ∑_{m ≥ 0} (-1)^m (2m + 1) X^(m * (m + 1) / 2)`.
Included as a Mathlib `PowerSeries` pillar (prior cube, triple-product, or 3-dissection
formalizations exist in `AxiomMath/RogersRamanujan` commit
`dd2ad2fe532b84a189812a30e3d3aec15a87eb60` / `arXiv:2607.01544v3`,
`google-deepmind/formal-papers`, `Foundation-0/math0`, `primaryhosting/brockian-mathematics` over
`ZMod 7`, `facebookresearch/atlas-lean`, `yuma-mizuno/KR-mod9-lean`,
`raghavs1729/Research-Math` commit `2fbe0ded702af68698f28916cbdf5a5f3521caef`, Isabelle AFP
`Theta_Functions` release `2026-10-26`, and `tomdif/RamanujanLean` commit
`f80eda88cfdc573ab50c1ccb0c67d41796da489c`; no mathematical or formalization priority is
claimed). -/
theorem jacobi_cube_identity :
    HasSum
      (fun m : ℕ =>
        ((-1 : PowerSeries ℤ) ^ m) * ((2 * m + 1 : ℕ) : PowerSeries ℤ) *
          PowerSeries.X ^ (m * (m + 1) / 2))
      ((∏' n : ℕ, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)) ^ 3) := sorry

/-- Concrete initial-value and non-vacuity check matching OEIS A355350 across rows `0 ≤ n ≤ 4`
(`15` triangular entries `0 ≤ k ≤ n ≤ 4` plus `T(0, 1) = 0`, including `T(4, 3) = 10`). -/
theorem hanna_initial_values :
    T 0 0 = 1 ∧ T 0 1 = 0 ∧
    T 1 0 = 0 ∧ T 1 1 = 1 ∧
    T 2 0 = 0 ∧ T 2 1 = 3 ∧ T 2 2 = 1 ∧
    T 3 0 = 0 ∧ T 3 1 = 9 ∧ T 3 2 = 6 ∧ T 3 3 = 1 ∧
    T 4 0 = 0 ∧ T 4 1 = 22 ∧ T 4 2 = 27 ∧ T 4 3 = 10 ∧ T 4 4 = 1 := sorry

end OeisA355350
