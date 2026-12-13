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
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Involution `m ↔ -1 - m` Pairing & Bi-Infinite Series Reduction for OEIS A355350

This module connects the literal `m : ℤ` bi-infinite functional equations `IsHannaSeries` and
`IsHannaParamSeries r` in `A355350.Defs` / `Challenge.lean` (at `r = 1`, corresponding to sibling
OEIS A355360 studied modulo `y^3` in `Foundation-0/math0`, Oct 29, 2026) to the `ℕ`-indexed paired
formulation

`x * y * A(x, y)^r = ∑_{m = 0}^∞ (-1)^m * x^(m * (m + 1) / 2) * (A(x, y)^m - A(x, y)^(-1 - m))`

and to finite coefficientwise sums at every bidegree `d : Fin 2 →₀ ℕ`, with complete proofs:

1. **Exponent-preserving involution (`m ↦ -1 - m`):** `triExp (-1 - m) = triExp m`,
   `Int.negOnePow (-1 - m) = -Int.negOnePow m`, and exact falling-factorial differences for
   `r = 1, 2, 3, 4` (`binom1_pair_diff`..`binom4_pair_diff`).
2. **Finite `x`-support at every bidegree:** `coeff_hannaTerm_eq_zero_of_lt` shows
   `[x^(d 0) y^(d 1)] (hannaTerm u m) = 0` whenever `d 0 < triExp m`, confining support to
   `m ∈ [-(d 0) - 1, d 0]`.
3. **Unconditional summability & paired reduction:** `isHannaParamSeries_iff_paired_hasSum`,
   `isHannaParamSeries_iff_forall_coeff`, `isHannaSeries_iff_paired_hasSum`, and
   `isHannaSeries_iff_forall_coeff` reduce the bi-infinite equations to finite sums over
   `Finset.range (d 0 + 1)`, with `isHannaParamSeries_zero_iff` linking `r = 0` to `IsHannaSeries`.
4. **Automatic constant-term normalization:** `constantCoeff_eq_one_of_isHannaParamSeries` and
   `constantCoeff_eq_one_of_isHannaSeries` prove `A(0, 0) = 1` automatically.
-/

@[expose] public section

namespace OeisA355350

open scoped MvPowerSeries.WithPiTopology

/-! ### 1. Involution `m ↦ -1 - m` and Falling-Factorial Pairing Identities -/

/-- The involution `m ↦ -1 - m` preserves `m * (m + 1)`. -/
theorem tri_pair_symm (m : ℤ) :
    (-1 - m) * (-1 - m + 1) = m * (m + 1) := by
  ring

/-- Pairing `m` with `-1 - m` in `C(m, 1)` yields `2m + 1`. -/
theorem binom1_pair_diff (m : ℤ) :
    m - (-1 - m) = 2 * m + 1 := by
  ring

/-- Pairing `m` with `-1 - m` in `2 * C(m, 2)` yields `-2 * (2m + 1)` (`S_2 = -S_1`). -/
theorem binom2_pair_diff (m : ℤ) :
    m * (m - 1) - (-1 - m) * (-1 - m - 1) = -2 * (2 * m + 1) := by
  ring

/-- Pairing `m` with `-1 - m` in `6 * C(m, 3)` yields `(2m + 1) * (m * (m + 1) + 6)`
(`S_3 = S_1 + (1/3) X S_1'`). -/
theorem binom3_pair_diff (m : ℤ) :
    m * (m - 1) * (m - 2) - (-1 - m) * (-1 - m - 1) * (-1 - m - 2) =
      (2 * m + 1) * (m * (m + 1) + 6) := by
  ring

/-- Pairing `m` with `-1 - m` in `24 * C(m, 4)` yields `-8 * (2m + 1) * (m * (m + 1) + 3)`
(`S_4 = -S_1 - (2/3) X S_1'`). -/
theorem binom4_pair_diff (m : ℤ) :
    m * (m - 1) * (m - 2) * (m - 3) -
      (-1 - m) * (-1 - m - 1) * (-1 - m - 2) * (-1 - m - 3) =
      -8 * (2 * m + 1) * (m * (m + 1) + 3) := by
  ring

@[simp]
theorem triExp_pair_symm (m : ℤ) : triExp (-1 - m) = triExp m := by
  unfold triExp
  rw [tri_pair_symm]

@[simp]
theorem triExp_zero : triExp 0 = 0 := rfl

@[simp]
theorem triExp_neg_one : triExp (-1) = 0 := rfl

theorem two_mul_natCast_triExp (m : ℤ) : 2 * (triExp m : ℤ) = m * (m + 1) := by
  rw [natCast_triExp]
  exact Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self m)

@[simp]
theorem triExp_natCast (m : ℕ) : triExp (m : ℤ) = m * (m + 1) / 2 := by
  apply Nat.cast_injective (R := ℤ)
  have h1 := two_mul_natCast_triExp (m : ℤ)
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
  have hdiv : m * (m + 1) / 2 = k := by omega
  rw [hdiv]
  have h2 : (m : ℤ) * ((m : ℤ) + 1) = 2 * (k : ℤ) := by
    exact_mod_cast hk.trans (two_mul k).symm
  omega

theorem le_triExp_natCast (m : ℕ) : m ≤ triExp (m : ℤ) := by
  rw [triExp_natCast]
  rcases m with _ | m
  · simp
  · have h : (m + 1) * 2 ≤ (m + 1) * (m + 1 + 1) := Nat.mul_le_mul_left (m + 1) (by omega)
    omega

theorem lt_triExp_of_not_mem_Icc {m : ℤ} {n : ℕ}
    (hm : m ∉ Finset.Icc (-(n : ℤ) - 1) (n : ℤ)) : n < triExp m := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  rcases hm with hlow | hhigh
  · set k : ℕ := (-1 - m).toNat
    have hk_eq : (k : ℤ) = -1 - m := Int.toNat_of_nonneg (by omega)
    have hm_eq : m = -1 - (k : ℤ) := by omega
    have hnk : n < k := by omega
    rw [hm_eq, triExp_pair_symm]
    exact lt_of_lt_of_le hnk (le_triExp_natCast k)
  · set k : ℕ := m.toNat
    have hm_eq : m = (k : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hnk : n < k := by omega
    rw [hm_eq]
    exact lt_of_lt_of_le hnk (le_triExp_natCast k)

theorem negOnePow_pair (m : ℤ) : Int.negOnePow (-1 - m) = -Int.negOnePow m := by
  rw [show -1 - m = -(m + 1) by ring, Int.negOnePow_neg, Int.negOnePow_succ]

/-! ### 2. Paired Summand & Partial-Sum Identity on `[-M - 1, M]` -/

/-- The paired `ℕ`-indexed summand `(-1)^m * x^(m * (m + 1) / 2) * (u^m - u^(-1 - m))`. -/
noncomputable def hannaPairedTerm (u : (MvPowerSeries (Fin 2) ℤ)ˣ) (m : ℕ) :
    MvPowerSeries (Fin 2) ℤ :=
  ((-1 : MvPowerSeries (Fin 2) ℤ) ^ m) * mvX ^ (m * (m + 1) / 2) *
    (((u ^ (m : ℤ) : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ) -
      ((u ^ (-1 - (m : ℤ)) : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ))

@[simp]
theorem hannaPairedTerm_zero (u : (MvPowerSeries (Fin 2) ℤ)ˣ) :
    hannaPairedTerm u 0 = 1 - ((u⁻¹ : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ) := by
  unfold hannaPairedTerm
  have hneg : (-1 - ((0 : ℕ) : ℤ)) = -1 := by norm_num
  rw [hneg, Nat.cast_zero, zpow_zero, zpow_neg_one]
  simp

theorem hannaTerm_add_pair (u : (MvPowerSeries (Fin 2) ℤ)ˣ) (m : ℕ) :
    hannaTerm u (m : ℤ) + hannaTerm u (-(m + 1 : ℤ)) = hannaPairedTerm u m := by
  have hneg : -(m + 1 : ℤ) = -1 - (m : ℤ) := by ring
  rw [hneg]
  unfold hannaTerm hannaPairedTerm
  have hsgn1 : ((Int.negOnePow (m : ℤ) : ℤ) : MvPowerSeries (Fin 2) ℤ) =
      (-1 : MvPowerSeries (Fin 2) ℤ) ^ m :=
    Int.cast_negOnePow_natCast _ m
  have hsgn2 : ((Int.negOnePow (-1 - (m : ℤ)) : ℤ) : MvPowerSeries (Fin 2) ℤ) =
      -((-1 : MvPowerSeries (Fin 2) ℤ) ^ m) := by
    rw [negOnePow_pair, Units.val_neg, Int.cast_neg, hsgn1]
  rw [triExp_pair_symm, triExp_natCast, hsgn1, hsgn2]
  ring

theorem sum_Icc_symm_pair {α : Type*} [AddCommMonoid α] (f : ℤ → α) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ), f m =
      ∑ m ∈ Finset.range (M + 1), (f (m : ℤ) + f (-(m + 1 : ℤ))) := by
  induction M with
  | zero =>
    have hIcc : Finset.Icc (-((0 : ℕ) : ℤ) - 1) ((0 : ℕ) : ℤ) = {(-1 : ℤ), (0 : ℤ)} := by
      ext x
      simp only [Nat.cast_zero, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hIcc, Finset.sum_pair (by decide), Finset.sum_range_one]
    simp [add_comm]
  | succ M ih =>
    have hIcc : Finset.Icc (-((M + 1 : ℕ) : ℤ) - 1) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ) - 1)
          (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ) - 1) (M : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hmem1 : (-((M + 1 : ℕ) : ℤ) - 1) ∉
        insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ) - 1) (M : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    have hmem2 : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    rw [hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih,
      Finset.sum_range_succ (n := M + 1)]
    have hidx : -((M + 1 : ℕ) : ℤ) - 1 = -(((M + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
    rw [hidx]
    ac_rfl

/-- Exact partial-sum identity pairing `[-M - 1, M]` in `hannaTerm u` into `range (M + 1)` of
`hannaPairedTerm u`. -/
theorem sum_Icc_hannaTerm_eq_sum_range_paired (u : (MvPowerSeries (Fin 2) ℤ)ˣ) (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ), hannaTerm u m =
      ∑ m ∈ Finset.range (M + 1), hannaPairedTerm u m := by
  rw [sum_Icc_symm_pair]
  exact Finset.sum_congr rfl fun m _ => hannaTerm_add_pair u m

/-! ### 3. Finite `x`-Support & Unconditional Coefficientwise Reduction -/

theorem coeff_mvX_pow_mul_eq_zero {d : Fin 2 →₀ ℕ} {t : ℕ}
    (ht : d 0 < t) (φ : MvPowerSeries (Fin 2) ℤ) :
    MvPowerSeries.coeff d (mvX ^ t * φ) = 0 := by
  rw [mvX, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, ite_eq_right_iff]
  intro hle
  have h0 : (Finsupp.single (0 : Fin 2) t) 0 ≤ d 0 := hle 0
  simp only [Finsupp.single_eq_same] at h0
  omega

theorem coeff_hannaTerm_eq_zero_of_lt (u : (MvPowerSeries (Fin 2) ℤ)ˣ)
    {d : Fin 2 →₀ ℕ} {m : ℤ} (ht : d 0 < triExp m) :
    MvPowerSeries.coeff d (hannaTerm u m) = 0 := by
  have hcomm : hannaTerm u m =
      mvX ^ triExp m * ((Int.negOnePow m : MvPowerSeries (Fin 2) ℤ) *
        ((u ^ m : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ)) := by
    unfold hannaTerm
    ring
  rw [hcomm]
  exact coeff_mvX_pow_mul_eq_zero ht _

theorem coeff_hannaPairedTerm_eq_zero_of_lt (u : (MvPowerSeries (Fin 2) ℤ)ˣ)
    {d : Fin 2 →₀ ℕ} {m : ℕ} (ht : d 0 < m * (m + 1) / 2) :
    MvPowerSeries.coeff d (hannaPairedTerm u m) = 0 := by
  have hcomm : hannaPairedTerm u m =
      mvX ^ (m * (m + 1) / 2) * (((-1 : MvPowerSeries (Fin 2) ℤ) ^ m) *
        (((u ^ (m : ℤ) : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ) -
          ((u ^ (-1 - (m : ℤ)) : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ))) := by
    unfold hannaPairedTerm
    ring
  rw [hcomm]
  exact coeff_mvX_pow_mul_eq_zero ht _

theorem hasSum_coeff_hannaTerm (u : (MvPowerSeries (Fin 2) ℤ)ˣ) (d : Fin 2 →₀ ℕ) :
    HasSum (fun m : ℤ => MvPowerSeries.coeff d (hannaTerm u m))
      (∑ m ∈ Finset.Icc (-(d 0 : ℤ) - 1) (d 0 : ℤ), MvPowerSeries.coeff d (hannaTerm u m)) :=
  hasSum_sum_of_ne_finset_zero fun _ hm =>
    coeff_hannaTerm_eq_zero_of_lt u (lt_triExp_of_not_mem_Icc hm)

theorem hasSum_coeff_hannaPairedTerm (u : (MvPowerSeries (Fin 2) ℤ)ˣ) (d : Fin 2 →₀ ℕ) :
    HasSum (fun m : ℕ => MvPowerSeries.coeff d (hannaPairedTerm u m))
      (∑ m ∈ Finset.range (d 0 + 1), MvPowerSeries.coeff d (hannaPairedTerm u m)) := by
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  rw [Finset.mem_range, not_lt] at hm
  have hlt : d 0 < m * (m + 1) / 2 := by
    have hle := le_triExp_natCast m
    rw [triExp_natCast] at hle
    omega
  exact coeff_hannaPairedTerm_eq_zero_of_lt u hlt

theorem summable_hannaTerm (u : (MvPowerSeries (Fin 2) ℤ)ˣ) :
    Summable (hannaTerm u) :=
  MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun d =>
    (hasSum_coeff_hannaTerm u d).summable

theorem summable_hannaPairedTerm (u : (MvPowerSeries (Fin 2) ℤ)ˣ) :
    Summable (hannaPairedTerm u) :=
  MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun d =>
    (hasSum_coeff_hannaPairedTerm u d).summable

/-- Equivalence between the literal `m : ℤ` bi-infinite sum `HasSum (hannaTerm u) S` and the
`ℕ`-indexed paired sum `HasSum (hannaPairedTerm u) S` for any `S ∈ ℤ⟦x, y⟧`. -/
theorem hasSum_hannaTerm_iff_paired (u : (MvPowerSeries (Fin 2) ℤ)ˣ)
    (S : MvPowerSeries (Fin 2) ℤ) :
    HasSum (hannaTerm u) S ↔ HasSum (hannaPairedTerm u) S := by
  have hZ : HasSum (hannaTerm u) (∑' m : ℤ, hannaTerm u m) := (summable_hannaTerm u).hasSum
  have hN : HasSum (hannaPairedTerm u) (∑' m : ℤ, hannaTerm u m) :=
    hZ.nat_add_neg_add_one.congr_fun fun m => (hannaTerm_add_pair u m).symm
  exact ⟨fun h => (h.unique hZ) ▸ hN, fun h => (h.unique hN) ▸ hZ⟩

/-- At `r = 0`, `IsHannaParamSeries 0 A` is equivalent to `IsHannaSeries A`. -/
theorem isHannaParamSeries_zero_iff (A : MvPowerSeries (Fin 2) ℤ) :
    IsHannaParamSeries 0 A ↔ IsHannaSeries A := by
  unfold IsHannaParamSeries IsHannaSeries
  simp

/-- Reduction of `IsHannaParamSeries r A` to the `ℕ`-indexed paired `HasSum`. -/
theorem isHannaParamSeries_iff_paired_hasSum (r : ℤ) (A : MvPowerSeries (Fin 2) ℤ) :
    IsHannaParamSeries r A ↔
      ∃ u : (MvPowerSeries (Fin 2) ℤ)ˣ,
        (u : MvPowerSeries (Fin 2) ℤ) = A ∧
          HasSum (hannaPairedTerm u)
            (mvX * mvY * ((u ^ r : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ)) :=
  exists_congr fun u => and_congr_right fun _ => hasSum_hannaTerm_iff_paired u _

/-- Purely algebraic finite-sum characterization of `IsHannaParamSeries r A`: at every bidegree
`d`, only `0 ≤ m ≤ d 0` can contribute to the paired sum. -/
theorem isHannaParamSeries_iff_forall_coeff (r : ℤ) (A : MvPowerSeries (Fin 2) ℤ) :
    IsHannaParamSeries r A ↔
      ∃ u : (MvPowerSeries (Fin 2) ℤ)ˣ,
        (u : MvPowerSeries (Fin 2) ℤ) = A ∧
          ∀ d : Fin 2 →₀ ℕ,
            ∑ m ∈ Finset.range (d 0 + 1), MvPowerSeries.coeff d (hannaPairedTerm u m) =
              MvPowerSeries.coeff d
                (mvX * mvY * ((u ^ r : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ)) := by
  rw [isHannaParamSeries_iff_paired_hasSum]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  refine forall_congr' fun d => ?_
  have hd := hasSum_coeff_hannaPairedTerm u d
  exact ⟨fun h => hd.unique h, fun heq => heq ▸ hd⟩

/-- Reduction of `IsHannaSeries A` from Hanna's literal `m : ℤ` bi-infinite equation to the
`ℕ`-indexed paired `HasSum`. -/
theorem isHannaSeries_iff_paired_hasSum (A : MvPowerSeries (Fin 2) ℤ) :
    IsHannaSeries A ↔
      ∃ u : (MvPowerSeries (Fin 2) ℤ)ˣ,
        (u : MvPowerSeries (Fin 2) ℤ) = A ∧ HasSum (hannaPairedTerm u) (mvX * mvY) :=
  exists_congr fun u => and_congr_right fun _ => hasSum_hannaTerm_iff_paired u (mvX * mvY)

/-- Purely algebraic finite-sum characterization of `IsHannaSeries A`. -/
theorem isHannaSeries_iff_forall_coeff (A : MvPowerSeries (Fin 2) ℤ) :
    IsHannaSeries A ↔
      ∃ u : (MvPowerSeries (Fin 2) ℤ)ˣ,
        (u : MvPowerSeries (Fin 2) ℤ) = A ∧
          ∀ d : Fin 2 →₀ ℕ,
            ∑ m ∈ Finset.range (d 0 + 1), MvPowerSeries.coeff d (hannaPairedTerm u m) =
              MvPowerSeries.coeff d (mvX * mvY) := by
  rw [← isHannaParamSeries_zero_iff, isHannaParamSeries_iff_forall_coeff]
  simp

/-- Faithfulness sanity theorem: for every `r : ℤ`, `IsHannaParamSeries r A` automatically forces
`A(0, 0) = 1` (`constantCoeff A = 1`), ruling out the `-1` unit branch at `(0, 0)`. -/
theorem constantCoeff_eq_one_of_isHannaParamSeries {r : ℤ} {A : MvPowerSeries (Fin 2) ℤ}
    (hA : IsHannaParamSeries r A) : MvPowerSeries.constantCoeff A = 1 := by
  rw [isHannaParamSeries_iff_forall_coeff] at hA
  rcases hA with ⟨u, rfl, hcoeff⟩
  have h0 := hcoeff 0
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Finset.sum_range_one,
    hannaPairedTerm_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_one,
    map_mul, MvPowerSeries.constantCoeff_X, zero_mul] at h0
  have hinv_one : MvPowerSeries.constantCoeff ((u⁻¹ : (MvPowerSeries (Fin 2) ℤ)ˣ) :
      MvPowerSeries (Fin 2) ℤ) = 1 := by omega
  have hmul : MvPowerSeries.constantCoeff
      (((u * u⁻¹ : (MvPowerSeries (Fin 2) ℤ)ˣ) : MvPowerSeries (Fin 2) ℤ)) = 1 := by
    simp
  rw [Units.val_mul, map_mul, hinv_one, mul_one] at hmul
  exact hmul

/-- Faithfulness sanity theorem for OEIS A355350 (`r = 0`): `IsHannaSeries A` forces
`constantCoeff A = 1`. -/
theorem constantCoeff_eq_one_of_isHannaSeries {A : MvPowerSeries (Fin 2) ℤ}
    (hA : IsHannaSeries A) : MvPowerSeries.constantCoeff A = 1 :=
  constantCoeff_eq_one_of_isHannaParamSeries ((isHannaParamSeries_zero_iff A).mpr hA)

end OeisA355350
