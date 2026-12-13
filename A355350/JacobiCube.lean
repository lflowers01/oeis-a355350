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
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Jacobi's Cube Identity & Divisor-Sum Logarithmic Derivative in Formal Power Series

This module proves Jacobi's 1829 cube identity (Sec. 66, Eqs. 5 and 7, pp. 185-186) in `R⟦X⟧` for
any commutative ring `R` via a Laurent-free univariate polynomial specialization of Rothe's 1811
finite `q`-binomial identity (Vorrede, p. xxix), using
Mathlib's `Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries`
(`PowerSeries.WithPiTopology.hasProd_one_sub_X_pow`) to identify the infinite Euler product with
`PowerSeries.pentagonalSeries R`:

1. `(PowerSeries.pentagonalSeries R) ^ 3 = PowerSeries.jacobiCubeSeries R`
   (`PowerSeries.pentagonalSeries_pow_three`),
2. `PowerSeries.WithPiTopology.hasProd_one_sub_X_pow_three` and
   `PowerSeries.WithPiTopology.tprod_one_sub_X_pow_three_eq_tsum`,
3. `OeisA355350.jacobi_cube_identity_proof`, matching `OeisA355350.jacobi_cube_identity` in
   `Challenge.lean` token for token, and
4. Formal logarithmic-derivative identities `PowerSeries.X_mul_derivative_pentagonalSeries` and
   `PowerSeries.X_mul_derivative_jacobiCubeSeries` connecting `d⁄dX (jacobiCubeSeries R)` to the
   divisor-sum generating function `PowerSeries.sigma1Series R`.

*Prior-art note:* Euler's 1748 divisor-sum logarithmic derivative is classical, and Jacobi's 1829
cube and triple-product identities have prior external formalizations in Lean 4 and Isabelle/HOL:
cube identities in `AxiomMath/RogersRamanujan` (`dd2ad2fe532b84a189812a30e3d3aec15a87eb60`,
`hasSum_qPochhammerInf_self_pow_three_powerSeries` and `jacobi_triple_product`),
`google-deepmind/formal-papers` (`6fbdced1be1cb1154052f19f5ca64052e32dc819`,
`pentagonalSeries_cube_eq_jacobiCubeSeries`), `Foundation-0/math0`
(`9d3d4159419c3ceda50506518ee58d71f225465b`, modulo-`X^(n+1)` `jacobi_cg`),
`primaryhosting/brockian-mathematics` (`29426ff65b6f1fd68d594e529632eb79b5be3089`,
`Brockian.Ramanujan7.jacobi_cube` over `ZMod 7`), `facebookresearch/atlas-lean`
(`24c77411d37f17e76626a2f859fddc562bb36fcd`, analytic `jacobi_cube_euler_product_hasSum`),
Isabelle AFP `Theta_Functions` (release `2026-10-26`), and `tomdif/RamanujanLean`
(`f80eda88cfdc573ab50c1ccb0c67d41796da489c`, `sorry`-free conditional reduction
`jacobi_cube_identity_of_coeff` and `< 48` certificate `jacobi_cube_rung2`), plus cubic
3-dissection `jacobi_cube_a2` in `yuma-mizuno/KR-mod9-lean`
(`f8612fcd96454690967ad04daf4fd9a1c2acbe77`) and triple-product specializations `jtp_theta` /
`jtp_gen` in `raghavs1729/Research-Math` (`2fbe0ded702af68698f28916cbdf5a5f3521caef`). This
module keeps the repository's Lean build within Mathlib `v4.36.0` without external package
dependencies, and no mathematical or formalization priority is claimed.
-/

@[expose] public section

/-! ### 1. Generalized Triangular Numbers -/

/-- Generalized triangular numbers `m * (m + 1) / 2` as `ℕ` for `m : ℤ`. -/
def triangularZ (m : ℤ) : ℕ := (m * (m + 1) / 2).toNat

@[simp]
theorem triangularZ_eq_triExp (m : ℤ) : triangularZ m = OeisA355350.triExp m := rfl

theorem natCast_triangularZ (m : ℤ) : (triangularZ m : ℤ) = m * (m + 1) / 2 :=
  OeisA355350.natCast_triExp m

theorem two_mul_natCast_triangularZ (m : ℤ) : 2 * (triangularZ m : ℤ) = m * (m + 1) := by
  rw [natCast_triangularZ]
  exact Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self m)

@[simp]
theorem triangularZ_natCast (m : ℕ) : triangularZ (m : ℤ) = m * (m + 1) / 2 := by
  apply Nat.cast_injective (R := ℤ)
  have h1 := two_mul_natCast_triangularZ (m : ℤ)
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
  have hdiv : m * (m + 1) / 2 = k := by omega
  rw [hdiv]
  have h2 : (m : ℤ) * ((m : ℤ) + 1) = 2 * (k : ℤ) := by
    exact_mod_cast hk.trans (two_mul k).symm
  omega

@[simp]
theorem triangularZ_neg_one_sub (m : ℤ) : triangularZ (-1 - m) = triangularZ m := by
  unfold triangularZ
  rw [show (-1 - m) * (-1 - m + 1) = m * (m + 1) by ring]

theorem triangularNat_strictMono : StrictMono (fun m : ℕ => m * (m + 1) / 2) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have h : (m + 1) * (m + 1 + 1) = m * (m + 1) + (m + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by positivity)]
  omega

theorem triangularNat_injective : Function.Injective (fun m : ℕ => m * (m + 1) / 2) :=
  triangularNat_strictMono.injective

/-! ### 2. `PowerSeries.jacobiCubeSeries` and Infinite-Sum API -/

namespace PowerSeries

open Classical in
/-- Formal power series `∑_{m = 0}^∞ (-1)^m (2m + 1) X^(m(m+1)/2)`. -/
noncomputable def jacobiCubeSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n =>
    if h : ∃ m : ℕ, m * (m + 1) / 2 = n then
      (-1 : R) ^ h.choose * (2 * (h.choose : R) + 1)
    else 0

@[simp]
theorem coeff_jacobiCubeSeries_tri (R : Type*) [CommRing R] (m : ℕ) :
    (jacobiCubeSeries R).coeff (m * (m + 1) / 2) = (-1 : R) ^ m * (2 * (m : R) + 1) := by
  classical
  rw [jacobiCubeSeries, coeff_mk]
  split_ifs with hex
  · rw [triangularNat_injective hex.choose_spec]
  · exact absurd ⟨m, rfl⟩ hex

theorem coeff_jacobiCubeSeries_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    (hn : n ∉ Set.range (fun m : ℕ => m * (m + 1) / 2)) :
    (jacobiCubeSeries R).coeff n = 0 := by
  classical
  rw [jacobiCubeSeries, coeff_mk]
  split_ifs with hex
  · obtain ⟨m, hm⟩ := hex
    exact absurd ⟨m, hm⟩ hn
  · rfl

@[simp]
theorem constantCoeff_jacobiCubeSeries (R : Type*) [CommRing R] :
    (jacobiCubeSeries R).constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simpa using coeff_jacobiCubeSeries_tri R 0

theorem map_jacobiCubeSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (jacobiCubeSeries R).map φ = jacobiCubeSeries S := by
  classical
  ext n
  simp only [coeff_map, jacobiCubeSeries, coeff_mk]
  split_ifs <;> simp [map_ofNat]

theorem map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (pentagonalSeries R).map φ = pentagonalSeries S := by
  ext n
  rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [coeff_pentagonalSeries_pentagonal]
  · simp [coeff_pentagonalSeries_eq_zero _ hn]

namespace WithPiTopology

theorem hasSum_jacobiCubeSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum
      (fun m : ℕ => (-1 : R⟦X⟧) ^ m * (2 * (m : R⟦X⟧) + 1) * X ^ (m * (m + 1) / 2))
      (jacobiCubeSeries R) := by
  suffices HasSum
      ((fun n => C ((jacobiCubeSeries R).coeff n) * X ^ n) ∘ fun m : ℕ => m * (m + 1) / 2)
      (jacobiCubeSeries R) by
    refine this.congr_fun fun m => ?_
    simp [Function.comp_apply, coeff_jacobiCubeSeries_tri, map_mul, map_add, map_pow, map_neg,
      map_one, map_ofNat, map_natCast]
  rw [triangularNat_injective.hasSum_iff fun n hn => by
    simp [coeff_jacobiCubeSeries_eq_zero R hn]]
  simpa [monomial_eq_C_mul_X_pow] using hasSum_of_monomials_self (jacobiCubeSeries R)

theorem jacobiCubeSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    jacobiCubeSeries R =
      ∑' m : ℕ, (-1 : R⟦X⟧) ^ m * (2 * (m : R⟦X⟧) + 1) * X ^ (m * (m + 1) / 2) :=
  (hasSum_jacobiCubeSeries R).tsum_eq.symm

end WithPiTopology

/-! ### 3. Gaussian `q`-Binomials, `qFact`, and Scaled Rothe Theorem -/

namespace JacobiCubeAux

def qBinom {A : Type*} [CommRing A] (q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, j + 1 => qBinom q m j + q ^ (j + 1) * qBinom q m (j + 1)

def qFact {A : Type*} [CommRing A] (q : A) (n : ℕ) : A :=
  ∏ k ∈ Finset.range n, (1 - q ^ (k + 1))

@[simp]
theorem qFact_zero {A : Type*} [CommRing A] (q : A) : qFact q 0 = 1 := rfl

theorem qFact_succ {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    qFact q (n + 1) = qFact q n * (1 - q ^ (n + 1)) :=
  Finset.prod_range_succ _ n

@[simp]
theorem qBinom_zero_right {A : Type*} [CommRing A] (q : A) (m : ℕ) : qBinom q m 0 = 1 := by
  cases m <;> rfl

theorem qBinom_eq_zero_of_lt {A : Type*} [CommRing A] (q : A) {m j : ℕ} (h : m < j) :
    qBinom q m j = 0 := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [qBinom, ih (by omega : m < j), ih (by omega : m < j + 1), mul_zero, add_zero]

@[simp]
theorem qBinom_self {A : Type*} [CommRing A] (q : A) (m : ℕ) : qBinom q m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [qBinom, ih, qBinom_eq_zero_of_lt q (Nat.lt_succ_self m)]

theorem qFact_mul_qBinom {A : Type*} [CommRing A] (q : A) {m j : ℕ} (hj : j ≤ m) :
    qFact q j * qFact q (m - j) * qBinom q m j = qFact q m := by
  induction m generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j =>
      rcases eq_or_lt_of_le hj with hjeq | hjlt
      · obtain rfl : j = m := by omega
        simp
      · have hjle : j ≤ m := by omega
        have hj1le : j + 1 ≤ m := by omega
        have hsub1 : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
        have hsub2 : m - j = m - (j + 1) + 1 := by omega
        rw [hsub1, qBinom, mul_add]
        have ht1 : qFact q (j + 1) * qFact q (m - j) * qBinom q m j =
            (1 - q ^ (j + 1)) * qFact q m := by
          rw [qFact_succ q j]
          calc
            (qFact q j * (1 - q ^ (j + 1))) * qFact q (m - j) * qBinom q m j
                = (1 - q ^ (j + 1)) * (qFact q j * qFact q (m - j) * qBinom q m j) := by ring
            _ = (1 - q ^ (j + 1)) * qFact q m := by rw [ih hjle]
        have ht2 : qFact q (j + 1) * qFact q (m - j) * (q ^ (j + 1) * qBinom q m (j + 1)) =
            q ^ (j + 1) * (1 - q ^ (m - j)) * qFact q m := by
          rw [hsub2, qFact_succ q (m - (j + 1)), ← hsub2]
          calc
            qFact q (j + 1) * (qFact q (m - (j + 1)) * (1 - q ^ (m - j))) *
                  (q ^ (j + 1) * qBinom q m (j + 1))
                = q ^ (j + 1) * (1 - q ^ (m - j)) *
                    (qFact q (j + 1) * qFact q (m - (j + 1)) * qBinom q m (j + 1)) := by ring
            _ = q ^ (j + 1) * (1 - q ^ (m - j)) * qFact q m := by rw [ih hj1le]
        rw [ht1, ht2, qFact_succ q m]
        have hpow : q ^ (j + 1) * q ^ (m - j) = q ^ (m + 1) := by
          rw [← pow_add, show j + 1 + (m - j) = m + 1 by omega]
        calc
          (1 - q ^ (j + 1)) * qFact q m + q ^ (j + 1) * (1 - q ^ (m - j)) * qFact q m
              = (1 - q ^ (j + 1) * q ^ (m - j)) * qFact q m := by ring
          _ = qFact q m * (1 - q ^ (m + 1)) := by rw [hpow, mul_comm]

theorem tri_pred_add (r : ℕ) : r * (r - 1) / 2 + r = (r + 1) * r / 2 := by
  cases r with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h : (m + 1 + 1) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
    rw [h, Nat.add_mul_div_right _ _ (by positivity)]

def rotheCoeff {A : Type*} [CommRing A] (q a : A) (M k : ℕ) : A :=
  (-1) ^ (M - k) * q ^ ((M - k) * (M - k - 1) / 2) * qBinom q M k * a ^ k

theorem rotheCoeff_eq_zero_of_lt {A : Type*} [CommRing A] (q a : A) {M k : ℕ} (h : M < k) :
    rotheCoeff q a M k = 0 := by
  simp [rotheCoeff, qBinom_eq_zero_of_lt q h]

theorem coeff_prod_C_mul_X_sub_C_pow {A : Type*} [CommRing A] (q a : A) (M k : ℕ) :
    (∏ i ∈ Finset.range M, (Polynomial.C a * Polynomial.X - Polynomial.C (q ^ i))).coeff k =
      rotheCoeff q a M k := by
  induction M generalizing k with
  | zero =>
    cases k with
    | zero => simp [rotheCoeff]
    | succ j => simp [rotheCoeff, qBinom, _root_.Polynomial.coeff_one]
  | succ M ih =>
    rw [Finset.prod_range_succ]
    set P : Polynomial A :=
      ∏ i ∈ Finset.range M, (Polynomial.C a * Polynomial.X - Polynomial.C (q ^ i))
    have hsplit : P * (Polynomial.C a * Polynomial.X - Polynomial.C (q ^ M)) =
        (P * Polynomial.X) * Polynomial.C a - P * Polynomial.C (q ^ M) := by ring
    rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
    cases k with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero, zero_mul, zero_sub, ih 0]
      simp only [rotheCoeff, Nat.sub_zero, Nat.add_sub_cancel, qBinom_zero_right, pow_zero, mul_one]
      rw [← tri_pred_add M, pow_add, pow_succ]
      ring
    | succ j =>
      rw [Polynomial.coeff_mul_X, ih j, ih (j + 1)]
      rcases lt_or_ge j M with hj | hj
      · set r := M - (j + 1)
        have hM1 : M + 1 - (j + 1) = r + 1 := by omega
        have hMj : M - j = r + 1 := by omega
        have hMr : M = r + (j + 1) := by omega
        have hexp : r * (r - 1) / 2 + M = (r + 1) * r / 2 + (j + 1) := by
          rw [hMr, ← add_assoc, tri_pred_add]
        simp only [rotheCoeff, hM1, hMj, show M - (j + 1) = r from rfl, qBinom]
        have hq : q ^ (r * (r - 1) / 2) * q ^ M = q ^ ((r + 1) * r / 2) * q ^ (j + 1) := by
          rw [← pow_add, hexp, pow_add]
        calc
          (-1) ^ (r + 1) * q ^ ((r + 1) * r / 2) * qBinom q M j * a ^ j * a -
                (-1) ^ r * q ^ (r * (r - 1) / 2) * qBinom q M (j + 1) * a ^ (j + 1) * q ^ M
              = (-1) ^ (r + 1) * q ^ ((r + 1) * r / 2) * qBinom q M j * a ^ (j + 1) -
                  (-1) ^ r * (q ^ (r * (r - 1) / 2) * q ^ M) *
                    qBinom q M (j + 1) * a ^ (j + 1) := by
                  rw [pow_succ a j]; ring
          _ = (-1) ^ (r + 1) * q ^ ((r + 1) * r / 2) *
                (qBinom q M j + q ^ (j + 1) * qBinom q M (j + 1)) * a ^ (j + 1) := by
                rw [hq, pow_succ (-1 : A) r]; ring
      · rcases eq_or_lt_of_le hj with rfl | hjlt
        · simp [rotheCoeff, qBinom_eq_zero_of_lt q (Nat.lt_succ_self M), pow_succ]
        · simp [rotheCoeff, qBinom_eq_zero_of_lt q hjlt,
            qBinom_eq_zero_of_lt q (by omega : M < j + 1),
            qBinom_eq_zero_of_lt q (by omega : M + 1 < j + 1)]

theorem prod_C_mul_X_sub_C_pow {A : Type*} [CommRing A] (q a : A) (M : ℕ) :
    ∏ i ∈ Finset.range M, (Polynomial.C a * Polynomial.X - Polynomial.C (q ^ i)) =
      ∑ k ∈ Finset.range (M + 1), Polynomial.C (rotheCoeff q a M k) * Polynomial.X ^ k := by
  ext k
  rw [coeff_prod_C_mul_X_sub_C_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < M + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact ite_eq_right (Ne.symm hbk)
    · intro hk'
      exact absurd (Finset.mem_range.mpr hk) hk'
  · rw [Finset.sum_eq_zero]
    · exact rotheCoeff_eq_zero_of_lt q a (by omega)
    · intro b hb
      have hbk : k ≠ b := by
        have := Finset.mem_range.mp hb
        omega
      exact ite_eq_right hbk

/-! ### 4. Finite Jacobi Polynomial `F_N(Z)` and `Z = 1` Derivative Extraction -/

noncomputable def jacobiPoly (N : ℕ) : Polynomial ℤ⟦X⟧ :=
  (∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)) *
    (∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)))

theorem two_mul_nat_pred_div_two (r : ℕ) :
    2 * ((r * (r - 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
  cases r with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hmul : (m + 1) * m = m * (m + 1) := Nat.mul_comm _ _
    rw [hmul, ← triangularZ_natCast m, two_mul_natCast_triangularZ]
    push_cast
    ring

theorem rothe_exponent_identity {N k : ℕ} (hk : k ≤ 2 * N) :
    (2 * N - k) * (2 * N - k - 1) / 2 + N * k =
      (N * (N - 1) / 2 + N * N) + triangularZ ((k : ℤ) - N) := by
  apply Nat.cast_injective (R := ℤ)
  have h1 := two_mul_nat_pred_div_two (2 * N - k)
  have h2 := two_mul_nat_pred_div_two N
  have h3 := two_mul_natCast_triangularZ ((k : ℤ) - N)
  have hsub : ((2 * N - k : ℕ) : ℤ) = 2 * (N : ℤ) - (k : ℤ) := by omega
  rw [hsub] at h1
  simp only [Nat.cast_add, Nat.cast_mul]
  linarith [show (2 * (N : ℤ) - (k : ℤ)) * (2 * (N : ℤ) - (k : ℤ) - 1) + 2 * ((N : ℤ) * (k : ℤ)) =
    (N : ℤ) * ((N : ℤ) - 1) + 2 * ((N : ℤ) * (N : ℤ)) +
      ((k : ℤ) - (N : ℤ)) * ((k : ℤ) - (N : ℤ) + 1) by ring]

theorem rothe_sign_identity {N k : ℕ} (hk : k ≤ 2 * N) :
    (-1 : ℤ⟦X⟧) ^ (2 * N - k) = (-1 : ℤ⟦X⟧) ^ N * (Int.negOnePow ((k : ℤ) - N) : ℤ⟦X⟧) := by
  rw [← Int.cast_negOnePow_natCast ℤ⟦X⟧ (2 * N - k), ← Int.cast_negOnePow_natCast ℤ⟦X⟧ N]
  have hsub : ((2 * N - k : ℕ) : ℤ) = (N : ℤ) - ((k : ℤ) - N) := by omega
  rw [hsub, Int.negOnePow_sub, Units.val_mul, Int.cast_mul]

theorem jacobiPoly_eq_sum (N : ℕ) :
    jacobiPoly N =
      ∑ k ∈ Finset.range (2 * N + 1),
        Polynomial.C
          ((Int.negOnePow ((k : ℤ) - N) : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ triangularZ ((k : ℤ) - N) *
            qBinom (X : ℤ⟦X⟧) (2 * N) k) * Polynomial.X ^ k := by
  set E : ℕ := N * (N - 1) / 2 + N * N
  have hfirst :
      ∏ i ∈ Finset.range N,
          (Polynomial.C ((X : ℤ⟦X⟧) ^ N) * Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ i)) =
        Polynomial.C ((-1 : ℤ⟦X⟧) ^ N * (X : ℤ⟦X⟧) ^ (N * (N - 1) / 2)) *
          ∏ k ∈ Finset.range N,
            (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X) := by
    rw [← Finset.prod_range_reflect
      (fun i => Polynomial.C ((X : ℤ⟦X⟧) ^ N) * Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ i)) N]
    have hcongr :
        ∏ k ∈ Finset.range N,
            (Polynomial.C ((X : ℤ⟦X⟧) ^ N) * Polynomial.X -
              Polynomial.C ((X : ℤ⟦X⟧) ^ (N - 1 - k))) =
          ∏ k ∈ Finset.range N,
            (Polynomial.C (-(X : ℤ⟦X⟧) ^ (N - 1 - k)) *
              (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hklt : k < N := Finset.mem_range.mp hk
      have hexp : (N - 1 - k) + (k + 1) = N := by omega
      have hpow : (X : ℤ⟦X⟧) ^ (N - 1 - k) * (X : ℤ⟦X⟧) ^ (k + 1) = (X : ℤ⟦X⟧) ^ N := by
        rw [← pow_add, hexp]
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, hpow]
      simp only [map_neg]
      ring
    rw [hcongr, Finset.prod_mul_distrib, ← map_prod]
    congr 2
    rw [Finset.prod_range_reflect (fun i => -((X : ℤ⟦X⟧) ^ i)) N]
    have hneg : ∏ i ∈ Finset.range N, -((X : ℤ⟦X⟧) ^ i) =
        ∏ i ∈ Finset.range N, ((-1 : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ i) := by
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
      Finset.sum_range_id]
  have hsecond :
      ∏ k ∈ Finset.range N,
          (Polynomial.C ((X : ℤ⟦X⟧) ^ N) * Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ (N + k))) =
        Polynomial.C ((X : ℤ⟦X⟧) ^ (N * N)) *
          ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)) := by
    have hcongr :
        ∏ k ∈ Finset.range N,
            (Polynomial.C ((X : ℤ⟦X⟧) ^ N) * Polynomial.X -
              Polynomial.C ((X : ℤ⟦X⟧) ^ (N + k))) =
          ∏ k ∈ Finset.range N,
            (Polynomial.C ((X : ℤ⟦X⟧) ^ N) * (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_sub, ← map_mul, ← pow_add]
    rw [hcongr, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Finset.card_range,
      ← pow_mul]
  have hprod :
      Polynomial.C ((-1 : ℤ⟦X⟧) ^ N * (X : ℤ⟦X⟧) ^ E) * jacobiPoly N =
        ∑ k ∈ Finset.range (2 * N + 1),
          Polynomial.C (rotheCoeff (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ N) (2 * N) k) * Polynomial.X ^ k := by
    rw [← prod_C_mul_X_sub_C_pow, show 2 * N = N + N by omega, Finset.prod_range_add, hfirst,
      hsecond, jacobiPoly]
    have hE : (X : ℤ⟦X⟧) ^ (N * (N - 1) / 2) * (X : ℤ⟦X⟧) ^ (N * N) = (X : ℤ⟦X⟧) ^ E :=
      (pow_add _ _ _).symm
    calc
      Polynomial.C ((-1 : ℤ⟦X⟧) ^ N * (X : ℤ⟦X⟧) ^ E) *
            ((∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)) *
              ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)))
          = Polynomial.C ((-1 : ℤ⟦X⟧) ^ N * (X : ℤ⟦X⟧) ^ (N * (N - 1) / 2) *
                (X : ℤ⟦X⟧) ^ (N * N)) *
              ((∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)) *
                ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k))) := by
            rw [mul_assoc, hE]
      _ = (Polynomial.C ((-1 : ℤ⟦X⟧) ^ N * (X : ℤ⟦X⟧) ^ (N * (N - 1) / 2)) *
              ∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)) *
            (Polynomial.C ((X : ℤ⟦X⟧) ^ (N * N)) *
              ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k))) := by
            rw [map_mul]; ring
  have hrhs :
      ∑ k ∈ Finset.range (2 * N + 1),
          Polynomial.C (rotheCoeff (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ N) (2 * N) k) * Polynomial.X ^ k =
        Polynomial.C ((-1 : ℤ⟦X⟧) ^ N * (X : ℤ⟦X⟧) ^ E) *
          ∑ k ∈ Finset.range (2 * N + 1),
            Polynomial.C
              ((Int.negOnePow ((k : ℤ) - N) : ℤ⟦X⟧) *
                (X : ℤ⟦X⟧) ^ triangularZ ((k : ℤ) - N) * qBinom (X : ℤ⟦X⟧) (2 * N) k) *
              Polynomial.X ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_assoc, ← map_mul]
    congr 2
    calc
      rotheCoeff (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ N) (2 * N) k
          = (-1 : ℤ⟦X⟧) ^ N * (Int.negOnePow ((k : ℤ) - N) : ℤ⟦X⟧) *
              ((X : ℤ⟦X⟧) ^ ((2 * N - k) * (2 * N - k - 1) / 2) * (X : ℤ⟦X⟧) ^ (N * k)) *
              qBinom (X : ℤ⟦X⟧) (2 * N) k := by
            unfold rotheCoeff
            rw [rothe_sign_identity hkle, ← pow_mul]
            ring
      _ = ((-1 : ℤ⟦X⟧) ^ N * (X : ℤ⟦X⟧) ^ E) *
            ((Int.negOnePow ((k : ℤ) - N) : ℤ⟦X⟧) *
              (X : ℤ⟦X⟧) ^ triangularZ ((k : ℤ) - N) * qBinom (X : ℤ⟦X⟧) (2 * N) k) := by
            rw [← pow_add, rothe_exponent_identity hkle, pow_add]
            ring
  rw [hrhs] at hprod
  have hcoeff : ∀ j : ℕ,
      (jacobiPoly N).coeff j =
        (∑ k ∈ Finset.range (2 * N + 1),
          Polynomial.C
            ((Int.negOnePow ((k : ℤ) - N) : ℤ⟦X⟧) *
              (X : ℤ⟦X⟧) ^ triangularZ ((k : ℤ) - N) * qBinom (X : ℤ⟦X⟧) (2 * N) k) *
            Polynomial.X ^ k).coeff j := by
    intro j
    have hcj := congrArg (fun p : _root_.Polynomial ℤ⟦X⟧ => p.coeff j) hprod
    simp only [_root_.Polynomial.coeff_C_mul] at hcj
    apply X_pow_mul_cancel (k := E)
    have hcancel : (-1 : ℤ⟦X⟧) ^ N * ((-1 : ℤ⟦X⟧) ^ N * (X : ℤ⟦X⟧) ^ E) = (X : ℤ⟦X⟧) ^ E := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hmul := congrArg (fun u => (-1 : ℤ⟦X⟧) ^ N * u) hcj
    simpa only [← mul_assoc, hcancel] using hmul
  ext j _
  rw [hcoeff j]

theorem eval_one_of_X_sub_one_mul {A : Type*} [CommRing A] {H : Polynomial A} {N : ℕ} {c : ℕ → A}
    (h : (Polynomial.X - 1) * H =
      ∑ j ∈ Finset.range (2 * N + 1), Polynomial.C (c j) * Polynomial.X ^ j) :
    H.eval 1 = ∑ j ∈ Finset.range (2 * N + 1), (((j : ℤ) - (N : ℤ) : ℤ) : A) * c j := by
  have heval_sum : ∀ f : ℕ → _root_.Polynomial A,
      (∑ j ∈ Finset.range (2 * N + 1), f j).eval 1 =
        ∑ j ∈ Finset.range (2 * N + 1), (f j).eval 1 :=
    fun f => map_sum (_root_.Polynomial.eval₂RingHom (RingHom.id A) 1) f _
  have heval0 : (0 : A) = ∑ j ∈ Finset.range (2 * N + 1), c j := by
    have h0 := congrArg (_root_.Polynomial.eval 1) h
    rw [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_X,
      _root_.Polynomial.eval_one, sub_self, zero_mul, heval_sum] at h0
    simpa using h0
  have hderiv : H.eval 1 = ∑ j ∈ Finset.range (2 * N + 1), (j : A) * c j := by
    have hd := congrArg (fun p => (Polynomial.derivative p).eval 1) h
    have hlhs : (Polynomial.derivative ((Polynomial.X - 1) * H)).eval 1 = H.eval 1 := by
      rw [Polynomial.derivative_mul, map_sub, Polynomial.derivative_X, Polynomial.derivative_one]
      simp
    rw [hlhs, map_sum, heval_sum] at hd
    refine hd.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_monomial,
      Polynomial.eval_monomial, one_pow, mul_one, mul_comm]
  calc
    H.eval 1 = H.eval 1 - (N : A) * 0 := by simp
    _ = (∑ j ∈ Finset.range (2 * N + 1), (j : A) * c j) -
          (N : A) * (∑ j ∈ Finset.range (2 * N + 1), c j) := by rw [hderiv, ← heval0]
    _ = ∑ j ∈ Finset.range (2 * N + 1), (((j : ℤ) - (N : ℤ) : ℤ) : A) * c j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          ring

theorem prod_two_eq_sum_qBinom (n : ℕ) :
    qFact (X : ℤ⟦X⟧) (n + 1) * qFact (X : ℤ⟦X⟧) n =
      ∑ j ∈ Finset.range (2 * (n + 1) + 1),
        (Int.negOnePow ((j : ℤ) - (n + 1 : ℕ)) : ℤ⟦X⟧) *
          (((j : ℤ) - (n + 1 : ℕ) : ℤ) : ℤ⟦X⟧) *
          (X : ℤ⟦X⟧) ^ triangularZ ((j : ℤ) - (n + 1 : ℕ)) *
          qBinom (X : ℤ⟦X⟧) (2 * (n + 1)) j := by
  set N := n + 1
  set H : Polynomial ℤ⟦X⟧ :=
    (∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)) *
      (∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1))))
  have hfact : (Polynomial.X - 1) * H = jacobiPoly N := by
    unfold jacobiPoly
    rw [Finset.prod_range_succ' (fun k => Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)) n]
    simp only [pow_zero, map_one]
    ring
  have hevalH : H.eval 1 = qFact (X : ℤ⟦X⟧) N * qFact (X : ℤ⟦X⟧) n := by
    simp [H, qFact, Polynomial.eval_mul, Polynomial.eval_prod]
  rw [← hevalH, eval_one_of_X_sub_one_mul (hfact.trans (jacobiPoly_eq_sum N))]
  refine Finset.sum_congr rfl fun j _ => by ring

/-! ### 5. Coefficient Stabilization at Degree `d` -/

theorem qFact_X_ne_zero (m : ℕ) : qFact (X : ℤ⟦X⟧) m ≠ 0 := by
  intro h0
  have hc : (qFact (X : ℤ⟦X⟧) m).constantCoeff = 1 := by
    simp [qFact, map_prod]
  rw [h0, map_zero] at hc
  exact zero_ne_one hc

theorem qFact_N_mul_qBinom_two_mul {N j : ℕ} (hj : j ≤ 2 * N) :
    qFact (X : ℤ⟦X⟧) N * qBinom (X : ℤ⟦X⟧) (2 * N) j =
      (∏ k ∈ Finset.Ico (min j (2 * N - j)) N, (1 - (X : ℤ⟦X⟧) ^ (k + 1))) *
        (∏ k ∈ Finset.Ico (max j (2 * N - j)) (2 * N), (1 - (X : ℤ⟦X⟧) ^ (k + 1))) := by
  set a := min j (2 * N - j)
  set b := max j (2 * N - j)
  have haN : a ≤ N := by omega
  have hb2N : b ≤ 2 * N := by omega
  have hab_prod : qFact (X : ℤ⟦X⟧) a * qFact (X : ℤ⟦X⟧) b =
      qFact (X : ℤ⟦X⟧) j * qFact (X : ℤ⟦X⟧) (2 * N - j) := by
    rcases le_total j (2 * N - j) with hle | hle
    · simp [a, b, min_eq_left hle, max_eq_right hle]
    · simp [a, b, min_eq_right hle, max_eq_left hle, mul_comm]
  have hsplitN : qFact (X : ℤ⟦X⟧) N =
      qFact (X : ℤ⟦X⟧) a *
        ∏ k ∈ Finset.Ico a N, (1 - (X : ℤ⟦X⟧) ^ (k + 1)) :=
    (Finset.prod_range_mul_prod_Ico _ haN).symm
  have hsplit2N : qFact (X : ℤ⟦X⟧) (2 * N) =
      qFact (X : ℤ⟦X⟧) b *
        ∏ k ∈ Finset.Ico b (2 * N), (1 - (X : ℤ⟦X⟧) ^ (k + 1)) :=
    (Finset.prod_range_mul_prod_Ico _ hb2N).symm
  apply mul_left_cancel₀ (mul_ne_zero (qFact_X_ne_zero a) (qFact_X_ne_zero b))
  calc
    qFact (X : ℤ⟦X⟧) a * qFact (X : ℤ⟦X⟧) b *
          (qFact (X : ℤ⟦X⟧) N * qBinom (X : ℤ⟦X⟧) (2 * N) j)
        = qFact (X : ℤ⟦X⟧) N *
            (qFact (X : ℤ⟦X⟧) j * qFact (X : ℤ⟦X⟧) (2 * N - j) *
              qBinom (X : ℤ⟦X⟧) (2 * N) j) := by
          rw [hab_prod]; ring
    _ = qFact (X : ℤ⟦X⟧) N * qFact (X : ℤ⟦X⟧) (2 * N) := by
          rw [qFact_mul_qBinom (X : ℤ⟦X⟧) hj]
    _ = qFact (X : ℤ⟦X⟧) a * qFact (X : ℤ⟦X⟧) b *
          ((∏ k ∈ Finset.Ico a N, (1 - (X : ℤ⟦X⟧) ^ (k + 1))) *
            ∏ k ∈ Finset.Ico b (2 * N), (1 - (X : ℤ⟦X⟧) ^ (k + 1))) := by
          rw [hsplitN, hsplit2N]; ring

theorem coeff_X_pow_mul_prod_one_sub_eq {d tri : ℕ} {s : Finset ℕ}
    (hs : ∀ k ∈ s, d < tri + (k + 1)) :
    ((X : ℤ⟦X⟧) ^ tri * ∏ k ∈ s, (1 - (X : ℤ⟦X⟧) ^ (k + 1))).coeff d =
      ((X : ℤ⟦X⟧) ^ tri).coeff d := by
  rw [coeff_X_pow_mul']
  by_cases hle : tri ≤ d
  · rw [ite_eq_left hle]
    have hord : ∀ k ∈ s, ((d - tri : ℕ) : ENat) < ((X : ℤ⟦X⟧) ^ (k + 1)).order := by
      intro k hk
      rw [order_X_pow]
      exact_mod_cast (by have := hs k hk; omega : d - tri < k + 1)
    have h1 := coeff_mul_prod_one_sub_of_lt_order (d - tri) s (1 : ℤ⟦X⟧)
      (fun k => (X : ℤ⟦X⟧) ^ (k + 1)) hord
    rw [one_mul] at h1
    rw [h1, coeff_one, coeff_X_pow]
    split_ifs <;> omega
  · rw [ite_eq_right hle, coeff_X_pow, ite_eq_right (by omega)]

theorem tri_plus_min_gt_deg {d j : ℕ} (hj : j ≤ 2 * (d + 2)) {k : ℕ}
    (hk : min j (2 * (d + 2) - j) ≤ k) :
    d < triangularZ ((j : ℤ) - (d + 2 : ℕ)) + (k + 1) := by
  set N := d + 2
  have htri := two_mul_natCast_triangularZ ((j : ℤ) - (N : ℤ))
  rcases le_total j N with hjN | hjN
  · have hmin : min j (2 * N - j) = j := min_eq_left (by omega)
    rw [hmin] at hk
    set r : ℕ := N - j
    have hr : (j : ℤ) - (N : ℤ) = -(r : ℤ) := by omega
    rw [hr] at htri
    have hr2 : 2 * (triangularZ (-(r : ℤ)) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
      linarith [show -(r : ℤ) * (-(r : ℤ) + 1) = (r : ℤ) * ((r : ℤ) - 1) by ring]
    have hge : 2 * (r : ℤ) - 2 ≤ (r : ℤ) * ((r : ℤ) - 1) := by
      nlinarith [ sq_nonneg ((r : ℤ) - 2) ]
    have htri_ge : (r : ℤ) - 1 ≤ (triangularZ (-(r : ℤ)) : ℤ) := by linarith
    rw [hr]
    zify at hk ⊢
    have hN : (N : ℤ) = (d : ℤ) + 2 := by omega
    have hrj : (r : ℤ) = (N : ℤ) - (j : ℤ) := by omega
    linarith
  · have hmin : min j (2 * N - j) = 2 * N - j := min_eq_right (by omega)
    rw [hmin] at hk
    set r : ℕ := j - N
    have hr : (j : ℤ) - (N : ℤ) = (r : ℤ) := by omega
    rw [hr] at htri ⊢
    have hge : 2 * (r : ℤ) ≤ (r : ℤ) * ((r : ℤ) + 1) := by
      nlinarith [ sq_nonneg (r : ℤ) ]
    have htri_ge : (r : ℤ) ≤ (triangularZ (r : ℤ) : ℤ) := by linarith
    have h2N : (2 * N - j : ℕ) = N - r := by omega
    rw [h2N] at hk
    have hrle : r ≤ N := by omega
    zify [hrle] at hk ⊢
    have hN : (N : ℤ) = (d : ℤ) + 2 := by omega
    linarith

theorem coeff_qFact_eq_pentagonalSeries {R : Type*} [CommRing R] {M i : ℕ} (hi : i < M) :
    (qFact (X : R⟦X⟧) M).coeff i = (pentagonalSeries R).coeff i := by
  nontriviality R
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq R i)
  set K := max M (s.sup id + 1)
  have hsK : s ⊆ Finset.range K := by
    intro x hx
    rw [Finset.mem_range]
    have hxsup : x ≤ s.sup id := Finset.le_sup (f := id) hx
    omega
  have hMK : M ≤ K := le_max_left _ _
  have hK : (qFact (X : R⟦X⟧) K).coeff i = (pentagonalSeries R).coeff i := hs (Finset.range K) hsK
  have hsplitK : qFact (X : R⟦X⟧) K =
      qFact (X : R⟦X⟧) M * ∏ k ∈ Finset.Ico M K, (1 - (X : R⟦X⟧) ^ (k + 1)) :=
    (Finset.prod_range_mul_prod_Ico _ hMK).symm
  rw [← hK, hsplitK]
  symm
  refine coeff_mul_prod_one_sub_of_lt_order i (Finset.Ico M K) (qFact (X : R⟦X⟧) M)
    (fun k => (X : R⟦X⟧) ^ (k + 1)) fun k hk => ?_
  rw [order_X_pow]
  have hMk : M ≤ k := (Finset.mem_Ico.mp hk).1
  exact_mod_cast (by omega : i < k + 1)

theorem coeff_mul_eq_of_coeff_le_eq {R : Type*} [Semiring R] {f₁ f₂ g₁ g₂ : R⟦X⟧} {d : ℕ}
    (h₁ : ∀ i ≤ d, f₁.coeff i = g₁.coeff i) (h₂ : ∀ i ≤ d, f₂.coeff i = g₂.coeff i) :
    (f₁ * f₂).coeff d = (g₁ * g₂).coeff d := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [h₁ p.1 (by omega), h₂ p.2 (by omega)]

theorem pentagonalSeries_pow_three_int :
    (pentagonalSeries ℤ) ^ 3 = jacobiCubeSeries ℤ := by
  ext d
  set N := d + 2
  have hbase := congrArg (fun u => (qFact (X : ℤ⟦X⟧) N * u).coeff d)
    (prod_two_eq_sum_qBinom (d + 1))
  have hlhs :
      (qFact (X : ℤ⟦X⟧) N * (qFact (X : ℤ⟦X⟧) N * qFact (X : ℤ⟦X⟧) (d + 1))).coeff d =
        ((pentagonalSeries ℤ) ^ 3).coeff d := by
    have hN : ∀ i ≤ d, (qFact (X : ℤ⟦X⟧) N).coeff i = (pentagonalSeries ℤ).coeff i :=
      fun i hi => coeff_qFact_eq_pentagonalSeries (by omega)
    have hd1 : ∀ i ≤ d, (qFact (X : ℤ⟦X⟧) (d + 1)).coeff i = (pentagonalSeries ℤ).coeff i :=
      fun i hi => coeff_qFact_eq_pentagonalSeries (by omega)
    have h2 : ∀ i ≤ d,
        (qFact (X : ℤ⟦X⟧) N * qFact (X : ℤ⟦X⟧) (d + 1)).coeff i =
          (pentagonalSeries ℤ * pentagonalSeries ℤ).coeff i :=
      fun i hi => coeff_mul_eq_of_coeff_le_eq
        (fun j hj => hN j (by omega)) (fun j hj => hd1 j (by omega))
    rw [coeff_mul_eq_of_coeff_le_eq hN h2]
    rw [show (pentagonalSeries ℤ) ^ 3 =
      pentagonalSeries ℤ * (pentagonalSeries ℤ * pentagonalSeries ℤ) by ring]
  rw [show d + 1 + 1 = N from rfl] at hbase
  rw [hlhs, Finset.mul_sum, map_sum] at hbase
  have hterm :
      ∀ j ∈ Finset.range (2 * N + 1),
        (qFact (X : ℤ⟦X⟧) N *
          ((Int.negOnePow ((j : ℤ) - (N : ℕ)) : ℤ⟦X⟧) *
            (((j : ℤ) - (N : ℕ) : ℤ) : ℤ⟦X⟧) *
            (X : ℤ⟦X⟧) ^ triangularZ ((j : ℤ) - (N : ℕ)) *
            qBinom (X : ℤ⟦X⟧) (2 * N) j)).coeff d =
          (Int.negOnePow ((j : ℤ) - (N : ℕ)) : ℤ) * ((j : ℤ) - (N : ℕ)) *
            ((X : ℤ⟦X⟧) ^ triangularZ ((j : ℤ) - (N : ℕ))).coeff d := by
    intro j hj
    have hjle : j ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set s : ℤ := (Int.negOnePow ((j : ℤ) - (N : ℕ)) : ℤ) * ((j : ℤ) - (N : ℕ))
    have hcast : (C s : ℤ⟦X⟧) =
        (Int.negOnePow ((j : ℤ) - (N : ℕ)) : ℤ⟦X⟧) * (((j : ℤ) - (N : ℕ) : ℤ) : ℤ⟦X⟧) := by
      simp [s]
    have hrew :
        qFact (X : ℤ⟦X⟧) N *
            ((Int.negOnePow ((j : ℤ) - (N : ℕ)) : ℤ⟦X⟧) *
              (((j : ℤ) - (N : ℕ) : ℤ) : ℤ⟦X⟧) *
              (X : ℤ⟦X⟧) ^ triangularZ ((j : ℤ) - (N : ℕ)) *
              qBinom (X : ℤ⟦X⟧) (2 * N) j) =
          C s * (((X : ℤ⟦X⟧) ^ triangularZ ((j : ℤ) - (N : ℕ)) *
              ∏ k ∈ Finset.Ico (min j (2 * N - j)) N, (1 - (X : ℤ⟦X⟧) ^ (k + 1))) *
            ∏ k ∈ Finset.Ico (max j (2 * N - j)) (2 * N), (1 - (X : ℤ⟦X⟧) ^ (k + 1))) := by
      rw [hcast]
      calc
        qFact (X : ℤ⟦X⟧) N *
              ((Int.negOnePow ((j : ℤ) - (N : ℕ)) : ℤ⟦X⟧) *
                (((j : ℤ) - (N : ℕ) : ℤ) : ℤ⟦X⟧) *
                (X : ℤ⟦X⟧) ^ triangularZ ((j : ℤ) - (N : ℕ)) *
                qBinom (X : ℤ⟦X⟧) (2 * N) j)
            = ((Int.negOnePow ((j : ℤ) - (N : ℕ)) : ℤ⟦X⟧) *
                  (((j : ℤ) - (N : ℕ) : ℤ) : ℤ⟦X⟧)) *
                ((X : ℤ⟦X⟧) ^ triangularZ ((j : ℤ) - (N : ℕ)) *
                  (qFact (X : ℤ⟦X⟧) N * qBinom (X : ℤ⟦X⟧) (2 * N) j)) := by ring
        _ = ((Int.negOnePow ((j : ℤ) - (N : ℕ)) : ℤ⟦X⟧) *
                  (((j : ℤ) - (N : ℕ) : ℤ) : ℤ⟦X⟧)) *
                (((X : ℤ⟦X⟧) ^ triangularZ ((j : ℤ) - (N : ℕ)) *
                    ∏ k ∈ Finset.Ico (min j (2 * N - j)) N, (1 - (X : ℤ⟦X⟧) ^ (k + 1))) *
                  ∏ k ∈ Finset.Ico (max j (2 * N - j)) (2 * N), (1 - (X : ℤ⟦X⟧) ^ (k + 1))) := by
              rw [qFact_N_mul_qBinom_two_mul hjle]; ring
    rw [hrew, coeff_C_mul]
    congr 1
    have hord2 :
        ∀ k ∈ Finset.Ico (max j (2 * N - j)) (2 * N),
          (d : ENat) < ((X : ℤ⟦X⟧) ^ (k + 1)).order := by
      intro k hk
      rw [order_X_pow]
      have hmax : N ≤ max j (2 * N - j) := by omega
      have hk' : max j (2 * N - j) ≤ k := (Finset.mem_Ico.mp hk).1
      exact_mod_cast (by omega : d < k + 1)
    rw [coeff_mul_prod_one_sub_of_lt_order d _ _ _ hord2]
    exact coeff_X_pow_mul_prod_one_sub_eq fun k hk =>
      tri_plus_min_gt_deg hjle (Finset.mem_Ico.mp hk).1
  rw [Finset.sum_congr rfl hterm] at hbase
  set g : ℤ → ℤ := fun z =>
    (Int.negOnePow z : ℤ) * z * ((X : ℤ⟦X⟧) ^ triangularZ z).coeff d
  change ((pentagonalSeries ℤ) ^ 3).coeff d =
    ∑ j ∈ Finset.range (2 * N + 1), g ((j : ℤ) - (N : ℕ)) at hbase
  rw [Finset.sum_range_succ] at hbase
  have hg2N : g (((2 * N : ℕ) : ℤ) - (N : ℕ)) = 0 := by
    have hsub : ((2 * N : ℕ) : ℤ) - (N : ℕ) = (N : ℤ) := by omega
    simp only [g, hsub, triangularZ_natCast, coeff_X_pow]
    have hgt : N ≤ N * (N + 1) / 2 := by
      have h2 : N * 2 ≤ N * (N + 1) := Nat.mul_le_mul_left N (by omega)
      omega
    rw [ite_eq_right (by omega), mul_zero]
  rw [hg2N, add_zero, show 2 * N = N + N by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun j => g ((j : ℤ) - (N : ℕ))) N,
    ← Finset.sum_add_distrib] at hbase
  have hpair :
      ∀ m ∈ Finset.range N,
        g (((N - 1 - m : ℕ) : ℤ) - (N : ℕ)) + g (((N + m : ℕ) : ℤ) - (N : ℕ)) =
          (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) * ((X : ℤ⟦X⟧) ^ (m * (m + 1) / 2)).coeff d := by
    intro m hm
    have hmlt : m < N := Finset.mem_range.mp hm
    have hi1 : ((N - 1 - m : ℕ) : ℤ) - (N : ℕ) = -1 - (m : ℤ) := by omega
    have hi2 : ((N + m : ℕ) : ℤ) - (N : ℕ) = (m : ℤ) := by omega
    simp only [g, hi1, hi2, triangularZ_neg_one_sub, triangularZ_natCast]
    have hsgn1 : (Int.negOnePow (-1 - (m : ℤ)) : ℤ) = -((-1 : ℤ) ^ m) := by
      rw [show -1 - (m : ℤ) = -((m : ℤ) + 1) by ring, Int.negOnePow_neg, Int.negOnePow_succ,
        Units.val_neg, Int.coe_negOnePow_natCast]
    rw [hsgn1, Int.coe_negOnePow_natCast]
    ring
  rw [Finset.sum_congr rfl hpair] at hbase
  rw [hbase]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
  · obtain ⟨m₀, hm₀⟩ := hex
    have hm₀N : m₀ < N := by
      rcases m₀ with _ | m₀'
      · omega
      · have h2 : (m₀' + 1) * 2 ≤ (m₀' + 1) * (m₀' + 1 + 1) :=
          Nat.mul_le_mul_left (m₀' + 1) (by omega)
        omega
    rw [Finset.sum_eq_single m₀]
    · rw [← hm₀, coeff_jacobiCubeSeries_tri, coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro m _ hmm₀
      have hne : d ≠ m * (m + 1) / 2 := fun heq =>
        hmm₀ (triangularNat_injective (heq.symm.trans hm₀.symm))
      rw [coeff_X_pow, ite_eq_right hne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hm₀N) hnot
  · rw [coeff_jacobiCubeSeries_eq_zero ℤ (by simpa [Set.mem_range] using hex)]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : d ≠ m * (m + 1) / 2 := fun heq => hex ⟨m, heq.symm⟩
    rw [coeff_X_pow, ite_eq_right hne, mul_zero]

end JacobiCubeAux

/-! ### 6. Exported Jacobi Cube Theorems over Arbitrary Commutative Rings -/

/-- **Jacobi's Cube Identity** (coefficientwise / power-series form over any commutative ring `R`):
`(pentagonalSeries R) ^ 3 = jacobiCubeSeries R`. -/
theorem pentagonalSeries_pow_three (R : Type*) [CommRing R] :
    (pentagonalSeries R) ^ 3 = jacobiCubeSeries R := by
  simpa [map_pow, map_pentagonalSeries, map_jacobiCubeSeries] using
    congrArg (PowerSeries.map (Int.castRingHom R)) JacobiCubeAux.pentagonalSeries_pow_three_int

/-- Topology-free stabilization of `∏ k ∈ s, (1 - X ^ (k + 1)) ^ 3` to `jacobiCubeSeries R`. -/
theorem coeff_prod_one_sub_X_pow_three_eventually_eq (R : Type*) [CommRing R] (n : ℕ) :
    ∀ᶠ s in Filter.atTop,
      (∏ k ∈ s, (1 - (X : R⟦X⟧) ^ (k + 1)) ^ 3).coeff n = (jacobiCubeSeries R).coeff n := by
  open scoped PowerSeries.WithPiTopology in
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h := (WithPiTopology.hasProd_one_sub_X_pow R).pow 3
  rw [pentagonalSeries_pow_three R, HasProd, WithPiTopology.tendsto_iff_coeff_tendsto] at h
  simpa using h n

namespace WithPiTopology

/-- **Jacobi's Cube Identity** as a `HasProd` in the coefficientwise topology on `R⟦X⟧`. -/
theorem hasProd_one_sub_X_pow_three (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ => (1 - (X : R⟦X⟧) ^ (n + 1)) ^ 3) (jacobiCubeSeries R) := by
  rw [HasProd, tendsto_iff_coeff_tendsto]
  intro n
  apply tendsto_nhds_of_eventually_eq
  simpa using coeff_prod_one_sub_X_pow_three_eventually_eq R n

/-- **Jacobi's Cube Identity** equating `∏' n, (1 - X ^ (n + 1)) ^ 3` to the triangular `tsum`. -/
theorem tprod_one_sub_X_pow_three_eq_tsum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1)) ^ 3 =
      ∑' m : ℕ, (-1 : R⟦X⟧) ^ m * (2 * (m : R⟦X⟧) + 1) * X ^ (m * (m + 1) / 2) :=
  (hasProd_one_sub_X_pow_three R).tprod_eq.trans (jacobiCubeSeries_eq_tsum R)

end WithPiTopology

/-! ### 7. Divisor-Sum Generating Function `Σ₁` and Logarithmic Derivatives -/

/-- Divisor-sum formal power series `∑_{r ≥ 1} σ₁(r) X^r` (`σ₁(0) = 0`). -/
noncomputable def sigma1Series (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma 1 n : R)

@[simp]
theorem coeff_sigma1Series (R : Type*) [Semiring R] (n : ℕ) :
    (sigma1Series R).coeff n = (ArithmeticFunction.sigma 1 n : R) :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_sigma1Series (R : Type*) [Semiring R] :
    (sigma1Series R).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sigma1Series]
  simp

theorem coeff_X_mul_derivative {R : Type*} [CommSemiring R] (f : R⟦X⟧) (n : ℕ) :
    ((X : R⟦X⟧) * derivative f).coeff n = (n : R) * f.coeff n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

namespace LogDerivAux

noncomputable def geomDivSeries (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => if m ∣ n then 1 else 0

theorem dvd_iff_dvd_sub_self {m n : ℕ} (hle : m ≤ n) : m ∣ n ↔ m ∣ n - m := by
  constructor
  · rintro ⟨c, hc⟩
    cases c with
    | zero =>
      rw [Nat.mul_zero] at hc
      have hm0 : m = 0 := by omega
      simp [hm0, hc]
    | succ c =>
      refine ⟨c, ?_⟩
      rw [hc, Nat.mul_succ]
      omega
  · rintro ⟨c, hc⟩
    refine ⟨c + 1, ?_⟩
    rw [Nat.mul_succ]
    omega

theorem one_sub_X_pow_mul_geomDivSeries (R : Type*) [CommRing R] {m : ℕ} (hm : 0 < m) :
    (1 - (X : R⟦X⟧) ^ m) * geomDivSeries R m = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  cases n with
  | zero =>
    have hnotle : ¬m ≤ 0 := by omega
    simp [geomDivSeries, hnotle]
  | succ k =>
    rw [coeff_one, ite_eq_right (Nat.succ_ne_zero k)]
    rcases le_or_gt m (k + 1) with hle | hgt
    · rw [ite_eq_left hle, geomDivSeries, coeff_mk, coeff_mk]
      by_cases hdvd : m ∣ k + 1
      · have hdvd' : m ∣ k + 1 - m := (dvd_iff_dvd_sub_self hle).mp hdvd
        simp [hdvd, hdvd']
      · have hdvd' : ¬m ∣ k + 1 - m := fun h => hdvd ((dvd_iff_dvd_sub_self hle).mpr h)
        simp [hdvd, hdvd']
    · have hnotle : ¬m ≤ k + 1 := by omega
      have hnotdvd : ¬m ∣ k + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hgt
      simp [geomDivSeries, hnotle, hnotdvd]

noncomputable def sigmaTruncSeries (R : Type*) [CommRing R] (N : ℕ) : R⟦X⟧ :=
  ∑ k ∈ Finset.range N,
    C ((k + 1 : ℕ) : R) * (X : R⟦X⟧) ^ (k + 1) * geomDivSeries R (k + 1)

theorem X_mul_derivative_qFact (R : Type*) [CommRing R] (N : ℕ) :
    (X : R⟦X⟧) * derivative (JacobiCubeAux.qFact (X : R⟦X⟧) N) =
      -sigmaTruncSeries R N * JacobiCubeAux.qFact (X : R⟦X⟧) N := by
  induction N with
  | zero => simp [JacobiCubeAux.qFact, sigmaTruncSeries]
  | succ N ih =>
    set P := JacobiCubeAux.qFact (X : R⟦X⟧) N
    rw [JacobiCubeAux.qFact_succ]
    have hleib :
        derivative (P * (1 - (X : R⟦X⟧) ^ (N + 1))) =
          P * (-C ((N + 1 : ℕ) : R) * (X : R⟦X⟧) ^ N) +
            (1 - (X : R⟦X⟧) ^ (N + 1)) * derivative P := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, derivative_one, zero_sub,
        derivative_X_pow_succ]
      push_cast
      ring
    rw [hleib, mul_add]
    have ht1 :
        (X : R⟦X⟧) * (P * (-C ((N + 1 : ℕ) : R) * (X : R⟦X⟧) ^ N)) =
          -(C ((N + 1 : ℕ) : R) * (X : R⟦X⟧) ^ (N + 1) * geomDivSeries R (N + 1)) *
            (P * (1 - (X : R⟦X⟧) ^ (N + 1))) := by
      have hP : P = P * ((1 - (X : R⟦X⟧) ^ (N + 1)) * geomDivSeries R (N + 1)) := by
        rw [one_sub_X_pow_mul_geomDivSeries R (Nat.succ_pos N), mul_one]
      calc
        (X : R⟦X⟧) * (P * (-C ((N + 1 : ℕ) : R) * (X : R⟦X⟧) ^ N))
            = -C ((N + 1 : ℕ) : R) * ((X : R⟦X⟧) ^ N * (X : R⟦X⟧)) * P := by ring
        _ = -C ((N + 1 : ℕ) : R) * (X : R⟦X⟧) ^ (N + 1) *
              (P * ((1 - (X : R⟦X⟧) ^ (N + 1)) * geomDivSeries R (N + 1))) := by
              rw [← pow_succ, ← hP]
        _ = -(C ((N + 1 : ℕ) : R) * (X : R⟦X⟧) ^ (N + 1) * geomDivSeries R (N + 1)) *
              (P * (1 - (X : R⟦X⟧) ^ (N + 1))) := by ring
    have ht2 :
        (X : R⟦X⟧) * ((1 - (X : R⟦X⟧) ^ (N + 1)) * derivative P) =
          -sigmaTruncSeries R N * (P * (1 - (X : R⟦X⟧) ^ (N + 1))) := by
      calc
        (X : R⟦X⟧) * ((1 - (X : R⟦X⟧) ^ (N + 1)) * derivative P)
            = (1 - (X : R⟦X⟧) ^ (N + 1)) * ((X : R⟦X⟧) * derivative P) := by ring
        _ = (1 - (X : R⟦X⟧) ^ (N + 1)) * (-sigmaTruncSeries R N * P) := by rw [ih]
        _ = -sigmaTruncSeries R N * (P * (1 - (X : R⟦X⟧) ^ (N + 1))) := by ring
    have htrunc : sigmaTruncSeries R (N + 1) =
        sigmaTruncSeries R N +
          C ((N + 1 : ℕ) : R) * (X : R⟦X⟧) ^ (N + 1) * geomDivSeries R (N + 1) :=
      Finset.sum_range_succ _ N
    rw [ht1, ht2, htrunc]
    ring

theorem coeff_sigmaTruncSeries_eq (R : Type*) [CommRing R] {N r : ℕ} (hr : r ≤ N) :
    (sigmaTruncSeries R N).coeff r = (sigma1Series R).coeff r := by
  rw [sigmaTruncSeries, map_sum, coeff_sigma1Series]
  cases r with
  | zero =>
    simp only [ArithmeticFunction.map_zero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
  | succ r' =>
    set r := r' + 1
    have hrpos : 0 < r := Nat.succ_pos r'
    have hterm :
        ∀ k ∈ Finset.range N,
          (C ((k + 1 : ℕ) : R) * (X : R⟦X⟧) ^ (k + 1) * geomDivSeries R (k + 1)).coeff r =
            if k + 1 ∣ r then ((k + 1 : ℕ) : R) else 0 := by
      intro k _
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      rcases le_or_gt (k + 1) r with hle | hgt
      · rw [ite_eq_left hle, geomDivSeries, coeff_mk]
        by_cases hdvd : k + 1 ∣ r
        · have hdvd' : k + 1 ∣ r - (k + 1) := (dvd_iff_dvd_sub_self hle).mp hdvd
          simp [hdvd, hdvd']
        · have hdvd' : ¬(k + 1) ∣ r - (k + 1) :=
            fun h => hdvd ((dvd_iff_dvd_sub_self hle).mpr h)
          simp [hdvd, hdvd']
      · have hnotdvd : ¬(k + 1) ∣ r := Nat.not_dvd_of_pos_of_lt hrpos hgt
        rw [ite_eq_right (by omega), ite_eq_right hnotdvd, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ArithmeticFunction.sigma_apply,
      Nat.cast_sum]
    refine Finset.sum_bij (fun k _ => k + 1)
      (fun k hk => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hk).2, hrpos.ne'⟩)
      (fun k₁ _ k₂ _ h => by omega)
      (fun d hd => ?_)
      (fun k _ => by simp)
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hddvd : d ∣ r := (Nat.mem_divisors.mp hd).1
    have hdle : d ≤ r := Nat.le_of_dvd hrpos hddvd
    refine ⟨d - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [Nat.sub_add_cancel hdpos]

end LogDerivAux

/-- Logarithmic derivative of Euler's pentagonal series over any commutative ring:
`X * d⁄dX (pentagonalSeries R) = -sigma1Series R * pentagonalSeries R`. -/
theorem X_mul_derivative_pentagonalSeries (R : Type*) [CommRing R] :
    (X : R⟦X⟧) * derivative (pentagonalSeries R) = -sigma1Series R * pentagonalSeries R := by
  ext d
  set N := d + 2
  have hq := congrArg (PowerSeries.coeff d) (LogDerivAux.X_mul_derivative_qFact R N)
  have hlhs :
      ((X : R⟦X⟧) * derivative (JacobiCubeAux.qFact (X : R⟦X⟧) N)).coeff d =
        ((X : R⟦X⟧) * derivative (pentagonalSeries R)).coeff d := by
    rw [coeff_X_mul_derivative, coeff_X_mul_derivative,
      JacobiCubeAux.coeff_qFact_eq_pentagonalSeries (by omega : d < N)]
  have hrhs :
      (-LogDerivAux.sigmaTruncSeries R N * JacobiCubeAux.qFact (X : R⟦X⟧) N).coeff d =
        (-sigma1Series R * pentagonalSeries R).coeff d := by
    rw [neg_mul, neg_mul, map_neg, map_neg]
    congr 1
    exact JacobiCubeAux.coeff_mul_eq_of_coeff_le_eq
      (fun i hi => LogDerivAux.coeff_sigmaTruncSeries_eq R (by omega : i ≤ N))
      (fun i hi => JacobiCubeAux.coeff_qFact_eq_pentagonalSeries (by omega : i < N))
  exact hlhs.symm.trans (hq.trans hrhs)

/-- Logarithmic derivative of Jacobi's cube series over any commutative ring:
`X * d⁄dX (jacobiCubeSeries R) = -3 * sigma1Series R * jacobiCubeSeries R`. -/
theorem X_mul_derivative_jacobiCubeSeries (R : Type*) [CommRing R] :
    (X : R⟦X⟧) * derivative (jacobiCubeSeries R) = -3 * sigma1Series R * jacobiCubeSeries R := by
  rw [← pentagonalSeries_pow_three R, derivative_pow (pentagonalSeries R) 3]
  calc
    (X : R⟦X⟧) * ((3 : ℕ) * pentagonalSeries R ^ (3 - 1) * derivative (pentagonalSeries R))
        = 3 * pentagonalSeries R ^ 2 * ((X : R⟦X⟧) * derivative (pentagonalSeries R)) := by
          push_cast; ring
    _ = 3 * pentagonalSeries R ^ 2 * (-sigma1Series R * pentagonalSeries R) := by
          rw [X_mul_derivative_pentagonalSeries R]
    _ = -3 * sigma1Series R * pentagonalSeries R ^ 3 := by ring

end PowerSeries

/-! ### 8. Challenge-Matching Jacobi Cube Identity in `OeisA355350` -/

namespace OeisA355350

open scoped MvPowerSeries.WithPiTopology

/-- Kernel-checked proof matching `OeisA355350.jacobi_cube_identity` in `Challenge.lean`
token for token. -/
theorem jacobi_cube_identity_proof :
    HasSum
      (fun m : ℕ =>
        ((-1 : PowerSeries ℤ) ^ m) * ((2 * m + 1 : ℕ) : PowerSeries ℤ) *
          PowerSeries.X ^ (m * (m + 1) / 2))
      ((∏' n : ℕ, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)) ^ 3) := by
  have htprod : (∏' n : ℕ, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)) =
      PowerSeries.pentagonalSeries ℤ :=
    PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ
  rw [htprod, PowerSeries.pentagonalSeries_pow_three ℤ]
  refine (PowerSeries.WithPiTopology.hasSum_jacobiCubeSeries ℤ).congr_fun fun m => ?_
  push_cast
  rfl

end OeisA355350
