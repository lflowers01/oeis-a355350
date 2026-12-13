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

public import A355350.JacobiCube
public import A355350.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# `r`-Colored Partitions and Reciprocal Generating Functions

This module connects the canonical combinatorial `r`-colored partition type
`OeisA355350.ColoredPartition` (`coloredPartitionEquivBounded` and `coloredPartitionCount` in
`Challenge.lean`) to powers of the uncolored partition generating function `partitionGenFun R`,
and proves the reciprocal power-series identities against `PowerSeries.pentagonalSeries R` and
`PowerSeries.jacobiCubeSeries R` over any commutative ring `R`.
-/

@[expose] public section

/-! ### 1. Uncolored Partition Generating Function and `r`-th Power Coefficients -/

/-- Uncolored partition generating function `∑_{n ≥ 0} p(n) X^n` over `R`. -/
noncomputable abbrev partitionGenFun (R : Type*) [CommSemiring R] : PowerSeries R :=
  Nat.Partition.genFun (fun _ _ => (1 : R))

@[simp]
theorem coeff_partitionGenFun (R : Type*) [CommSemiring R] (n : ℕ) :
    (partitionGenFun R).coeff n = (Fintype.card n.Partition : R) := by
  simp [partitionGenFun, Nat.Partition.coeff_genFun, Finsupp.prod]

@[simp]
theorem constantCoeff_partitionGenFun (R : Type*) [CommSemiring R] :
    (partitionGenFun R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_partitionGenFun]
  simp

/-- The `n`-th coefficient of `(partitionGenFun R) ^ r` equals the number of `r`-colored partitions
of `n` (`OeisA355350.coloredPartitionCount r n`). -/
theorem coeff_partitionGenFun_pow (R : Type*) [CommSemiring R] (r n : ℕ) :
    ((partitionGenFun R) ^ r).coeff n = (OeisA355350.coloredPartitionCount r n : R) := by
  rw [PowerSeries.coeff_pow, OeisA355350.coloredPartitionCount,
    Fintype.card_congr (OeisA355350.coloredPartitionEquivBounded r n),
    Fintype.card_sigma, Nat.cast_sum]
  simp_rw [coeff_partitionGenFun, Fintype.card_pi, Nat.cast_prod]
  refine Finset.sum_bij
    (fun (l : ℕ →₀ ℕ) hl =>
      ⟨fun c : Fin r =>
        ⟨l c.1, Nat.lt_succ_of_le <|
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr c.2)).trans_eq (Finset.mem_finsuppAntidiag.mp hl).1⟩,
       by
         rw [Fin.sum_univ_eq_sum_range (fun k => l k) r]
         exact (Finset.mem_finsuppAntidiag.mp hl).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun l₁ hl₁ l₂ hl₂ h => ?_)
    (fun w _ => ?_)
    (fun l _ => (Fin.prod_univ_eq_prod_range (fun k => (Fintype.card (l k).Partition : R)) r).symm)
  · ext k
    by_cases hk : k < r
    · have hc := congrFun (congrArg Subtype.val h) ⟨k, hk⟩
      exact congrArg Fin.val hc
    · have hk' : k ∉ Finset.range r := by simpa [Finset.mem_range] using hk
      have h₁ : l₁ k = 0 := Finsupp.notMem_support_iff.mp fun hm =>
        hk' ((Finset.mem_finsuppAntidiag.mp hl₁).2 hm)
      have h₂ : l₂ k = 0 := Finsupp.notMem_support_iff.mp fun hm =>
        hk' ((Finset.mem_finsuppAntidiag.mp hl₂).2 hm)
      rw [h₁, h₂]
  · set f : ℕ → ℕ := fun k => if hk : k < r then (w.1 ⟨k, hk⟩).1 else 0
    have hf : ∀ k, f k ≠ 0 → k ∈ Finset.range r := by
      intro k hk0
      by_cases hkr : k < r
      · exact Finset.mem_range.mpr hkr
      · simp [f, hkr] at hk0
    set l : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range r) f hf
    have hl : l ∈ (Finset.range r).finsuppAntidiag n := by
      refine Finset.mem_finsuppAntidiag.mpr ⟨?_, Finsupp.support_onFinset_subset⟩
      rw [← Fin.sum_univ_eq_sum_range (fun k => l k) r]
      refine (Finset.sum_congr rfl fun c _ => ?_).trans w.2
      simp [l, f, c.2]
    refine ⟨l, hl, ?_⟩
    ext c
    simp [l, f, c.2]

/-! ### 2. Reciprocal Power-Series Identities over Any Commutative Ring -/

theorem map_partitionGenFun {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) :
    (partitionGenFun R).map φ = partitionGenFun S := by
  ext n
  simp

private theorem partitionGenFun_mul_pentagonalSeries_of_top (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] :
    partitionGenFun R * PowerSeries.pentagonalSeries R = 1 := by
  open PowerSeries in
  open scoped PowerSeries.WithPiTopology in
  have hpart := Nat.Partition.hasProd_powerSeriesMk_card_restricted R (fun _ => True)
  simp only [ite_true] at hpart
  have hmk : (PowerSeries.mk fun n => ((Nat.Partition.restricted n (fun _ => True)).card : R)) =
      partitionGenFun R := by
    ext n
    simp [Nat.Partition.restricted]
  rw [hmk] at hpart
  have hmul := hpart.mul (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have h1 : (fun i : ℕ => (∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j)) * (1 - X ^ (i + 1))) =
      fun _ => (1 : R⟦X⟧) := by
    ext1 i
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [h1] at hmul
  exact hmul.unique hasProd_one

/-- Over any commutative ring `R`, `partitionGenFun R` and `PowerSeries.pentagonalSeries R` are
formal multiplicative inverses. -/
theorem partitionGenFun_mul_pentagonalSeries (R : Type*) [CommRing R] :
    partitionGenFun R * PowerSeries.pentagonalSeries R = 1 := by
  simpa [map_mul, map_partitionGenFun, PowerSeries.map_pentagonalSeries] using
    congrArg (PowerSeries.map (Int.castRingHom R))
      (partitionGenFun_mul_pentagonalSeries_of_top ℤ)

theorem pentagonalSeries_mul_partitionGenFun (R : Type*) [CommRing R] :
    PowerSeries.pentagonalSeries R * partitionGenFun R = 1 := by
  rw [mul_comm, partitionGenFun_mul_pentagonalSeries]

theorem partitionGenFun_pow_mul_pentagonalSeries_pow (R : Type*) [CommRing R] (r : ℕ) :
    (partitionGenFun R) ^ r * (PowerSeries.pentagonalSeries R) ^ r = 1 := by
  rw [← mul_pow, partitionGenFun_mul_pentagonalSeries, one_pow]

/-- Over any commutative ring `R`, `(partitionGenFun R) ^ 3` is the multiplicative inverse of
`PowerSeries.jacobiCubeSeries R`. -/
theorem partitionGenFun_pow_three_mul_jacobiCubeSeries (R : Type*) [CommRing R] :
    (partitionGenFun R) ^ 3 * PowerSeries.jacobiCubeSeries R = 1 := by
  rw [← PowerSeries.pentagonalSeries_pow_three R]
  exact partitionGenFun_pow_mul_pentagonalSeries_pow R 3

theorem jacobiCubeSeries_mul_partitionGenFun_pow_three (R : Type*) [CommRing R] :
    PowerSeries.jacobiCubeSeries R * (partitionGenFun R) ^ 3 = 1 := by
  rw [mul_comm, partitionGenFun_pow_three_mul_jacobiCubeSeries]

theorem partitionGenFun_pow_three_mul_pow_eq (R : Type*) [CommSemiring R] (k : ℕ) :
    ((partitionGenFun R) ^ 3) ^ k = (partitionGenFun R) ^ (3 * k) :=
  (pow_mul (partitionGenFun R) 3 k).symm
