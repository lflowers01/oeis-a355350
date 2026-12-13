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
# Core Definitions for OEIS A355350 (`A355350.Defs`)

`sorry`-free problem definitions shared across `A355350/*` and `Solution.lean`, matching the
definition block of `Challenge.lean` token for token so `Solution` never transitively imports
`Challenge`'s `sorry` declarations.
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
OEIS A355360, settled modulo `y^3` in `Foundation-0/math0` on `2026-10-29`):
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

end OeisA355350
