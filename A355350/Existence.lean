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
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Existence, Uniqueness, Column Extraction & Initial Values for OEIS A355350

This module establishes (with zero dependency on `JacobiCube`):

1. **Existence & Uniqueness (`hanna_param_series_exists_unique_proof`,
   `hanna_series_exists_unique_proof`):** Using `isHannaParamSeries_iff_forall_coeff` and the
   `x`-degree filtration `EqBelowX`, every `r : ℤ` admits a unique formal power series
   `A_r ∈ ℤ⟦x, y⟧` solving Hanna's bi-infinite equation.
2. **Triangularity (`TParam_eq_zero_of_lt`, `T_eq_zero_of_lt`):** `T_r(n, k) = 0` whenever `n < k`.
3. **Bivariate-to-Column Bridge (`colSeries`):** Defines `colSeries r k := ∑_{n ≥ 0} T_r(n, k) X^n`
   and `hannaS1 := ∑_{m ≥ 0} (-1)^m (2m + 1) X^(m(m+1)/2)`, proving `colSeries r 0 = 1` and exact
   univariate identities in `PowerSeries ℤ` for `colSeries r 1`, `colSeries r 2`, and
   `colSeries 0 k` (`k = 3, 4, 5`).
4. **Initial-Value Lock (`hanna_initial_values_proof`):** Verifies all 15 triangular entries
   (`0 ≤ k ≤ n ≤ 4`) together with `T(0, 1) = 0` (`16` values total, including `T(4, 3) = 10`).
-/

@[expose] public section

namespace OeisA355350

open scoped MvPowerSeries.WithPiTopology

/-! ### 1. Bidegree Indexing & `x`-Degree Congruence `EqBelowX` -/

/-- Monomial bidegree `(n, k)` in `Fin 2 →₀ ℕ` corresponding to `x^n y^k`. -/
noncomputable abbrev bideg (n k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 k

@[simp]
theorem bideg_zero_apply (n k : ℕ) : bideg n k 0 = n := by
  simp [bideg]

@[simp]
theorem bideg_one_apply (n k : ℕ) : bideg n k 1 = k := by
  simp [bideg]

@[simp]
theorem bideg_eta (d : Fin 2 →₀ ℕ) : bideg (d 0) (d 1) = d := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | i
  · change bideg (d 0) (d 1) 0 = d 0
    simp
  · change bideg (d 0) (d 1) 1 = d 1
    simp
  · omega

@[simp]
theorem bideg_zero_zero : bideg 0 0 = 0 := by
  simp [bideg]

theorem bideg_add (n₁ k₁ n₂ k₂ : ℕ) :
    bideg n₁ k₁ + bideg n₂ k₂ = bideg (n₁ + n₂) (k₁ + k₂) := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | i
  · change (bideg n₁ k₁ + bideg n₂ k₂) 0 = bideg (n₁ + n₂) (k₁ + k₂) 0
    simp
  · change (bideg n₁ k₁ + bideg n₂ k₂) 1 = bideg (n₁ + n₂) (k₁ + k₂) 1
    simp
  · omega

/-- Agreement of bivariate power series at all bidegrees with `x`-exponent `< N`. -/
def EqBelowX (N : ℕ) (f g : MvPowerSeries (Fin 2) ℤ) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, d 0 < N → MvPowerSeries.coeff d f = MvPowerSeries.coeff d g

namespace EqBelowX

theorem refl (N : ℕ) (f : MvPowerSeries (Fin 2) ℤ) : EqBelowX N f f :=
  fun _ _ => rfl

theorem symm {N : ℕ} {f g : MvPowerSeries (Fin 2) ℤ} (h : EqBelowX N f g) : EqBelowX N g f :=
  fun d hd => (h d hd).symm

theorem trans {N : ℕ} {f g k : MvPowerSeries (Fin 2) ℤ}
    (h₁ : EqBelowX N f g) (h₂ : EqBelowX N g k) : EqBelowX N f k :=
  fun d hd => (h₁ d hd).trans (h₂ d hd)

theorem mono {M N : ℕ} (hMN : M ≤ N) {f g : MvPowerSeries (Fin 2) ℤ}
    (h : EqBelowX N f g) : EqBelowX M f g :=
  fun d hd => h d (lt_of_lt_of_le hd hMN)

theorem add {N : ℕ} {f₁ f₂ g₁ g₂ : MvPowerSeries (Fin 2) ℤ}
    (hf : EqBelowX N f₁ f₂) (hg : EqBelowX N g₁ g₂) : EqBelowX N (f₁ + g₁) (f₂ + g₂) := by
  intro d hd
  simp [hf d hd, hg d hd]

theorem sub {N : ℕ} {f₁ f₂ g₁ g₂ : MvPowerSeries (Fin 2) ℤ}
    (hf : EqBelowX N f₁ f₂) (hg : EqBelowX N g₁ g₂) : EqBelowX N (f₁ - g₁) (f₂ - g₂) := by
  intro d hd
  simp [hf d hd, hg d hd]

theorem mul {N : ℕ} {f₁ f₂ g₁ g₂ : MvPowerSeries (Fin 2) ℤ}
    (hf : EqBelowX N f₁ f₂) (hg : EqBelowX N g₁ g₂) : EqBelowX N (f₁ * g₁) (f₂ * g₂) := by
  intro d hd
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : p.1 0 + p.2 0 = d 0 := by
    have hmem := Finset.mem_antidiagonal.mp hp
    simpa [Finsupp.add_apply] using congr($hmem 0)
  rw [hf p.1 (by omega), hg p.2 (by omega)]

theorem pow {N : ℕ} {f g : MvPowerSeries (Fin 2) ℤ} (h : EqBelowX N f g) (m : ℕ) :
    EqBelowX N (f ^ m) (g ^ m) := by
  induction m with
  | zero => exact refl N 1
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem unit_inv {N : ℕ} {u v : (MvPowerSeries (Fin 2) ℤ)ˣ}
    (h : EqBelowX N u.val v.val) : EqBelowX N (u⁻¹).val (v⁻¹).val := by
  have hid : (u⁻¹).val - (v⁻¹).val = (u⁻¹).val * (v.val - u.val) * (v⁻¹).val := by
    have hu : (u⁻¹).val * u.val = 1 := Units.inv_mul u
    have hv : v.val * (v⁻¹).val = 1 := Units.mul_inv v
    calc (u⁻¹).val - (v⁻¹).val
        = (u⁻¹).val * (v.val * (v⁻¹).val) - ((u⁻¹).val * u.val) * (v⁻¹).val := by
          rw [hv, hu]; ring
      _ = (u⁻¹).val * (v.val - u.val) * (v⁻¹).val := by ring
  have hdiff0 : EqBelowX N (v.val - u.val) 0 := by
    intro d hd
    simp [h d hd]
  have hmul0 : EqBelowX N ((u⁻¹).val * (v.val - u.val) * (v⁻¹).val) 0 := by
    have hm := ((refl N (u⁻¹).val).mul hdiff0).mul (refl N (v⁻¹).val)
    simpa only [mul_zero, zero_mul] using hm
  intro d hd
  have h0 := hmul0 d hd
  rw [← hid, map_sub, MvPowerSeries.coeff_zero] at h0
  omega

theorem unit_zpow {N : ℕ} {u v : (MvPowerSeries (Fin 2) ℤ)ˣ}
    (h : EqBelowX N u.val v.val) (m : ℤ) : EqBelowX N (u ^ m).val (v ^ m).val := by
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val] using h.pow k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact h.unit_inv.pow (k + 1)

theorem mvX_pow_mul {N t : ℕ} (ht : 1 ≤ t) {f g : MvPowerSeries (Fin 2) ℤ}
    (h : EqBelowX N f g) : EqBelowX (N + 1) (mvX ^ t * f) (mvX ^ t * g) := by
  intro d hd
  rw [mvX, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · have ht0 : t ≤ d 0 := by simpa using hle 0
    have hsub : (d - Finsupp.single (0 : Fin 2) t) 0 < N := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [h _ hsub]
  · rfl

theorem sq_sub_one_zero {u : (MvPowerSeries (Fin 2) ℤ)ˣ}
    (hu1 : EqBelowX 1 u.val 1) : EqBelowX 2 ((u.val - 1) ^ 2) 0 := by
  intro d hd
  rw [sq, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_zero]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp0 : p.1 0 + p.2 0 = d 0 := by
    have hmem := Finset.mem_antidiagonal.mp hp
    simpa [Finsupp.add_apply] using congr($hmem 0)
  rcases Nat.eq_zero_or_pos (p.1 0) with hp1 | hp1
  · simp [hu1 p.1 (by omega)]
  · simp [hu1 p.2 (by omega)]

theorem sq_sub_one_congr {N : ℕ} {u v : (MvPowerSeries (Fin 2) ℤ)ˣ}
    (hu1 : EqBelowX 1 u.val 1) (hv1 : EqBelowX 1 v.val 1)
    (h : EqBelowX N u.val v.val) :
    EqBelowX (N + 1) ((u.val - 1) ^ 2) ((v.val - 1) ^ 2) := by
  intro d hd
  rw [sq, sq, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : p.1 0 + p.2 0 = d 0 := by
    have hmem := Finset.mem_antidiagonal.mp hp
    simpa [Finsupp.add_apply] using congr($hmem 0)
  rcases Nat.eq_zero_or_pos (p.1 0) with hp1 | hp1
  · simp [hu1 p.1 (by omega), hv1 p.1 (by omega)]
  · rcases Nat.eq_zero_or_pos (p.2 0) with hp2 | hp2
    · simp [hu1 p.2 (by omega), hv1 p.2 (by omega)]
    · simp [h p.1 (by omega), h p.2 (by omega)]

theorem inv_mul_sub_one_sq {N : ℕ} {u v : (MvPowerSeries (Fin 2) ℤ)ˣ}
    (hu1 : EqBelowX 1 u.val 1) (hv1 : EqBelowX 1 v.val 1)
    (h : EqBelowX N u.val v.val) :
    EqBelowX (N + 1) ((u⁻¹).val * (u.val - 1) ^ 2) ((v⁻¹).val * (v.val - 1) ^ 2) := by
  have hsq0_u := sq_sub_one_zero hu1
  have hsq0_v := sq_sub_one_zero hv1
  have hsq := sq_sub_one_congr hu1 hv1 h
  have hinv := h.unit_inv
  intro d hd
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : p.1 0 + p.2 0 = d 0 := by
    have hmem := Finset.mem_antidiagonal.mp hp
    simpa [Finsupp.add_apply] using congr($hmem 0)
  rcases lt_or_ge (p.2 0) 2 with hp2 | hp2
  · rw [hsq0_u p.2 hp2, hsq0_v p.2 hp2, MvPowerSeries.coeff_zero, mul_zero, mul_zero]
  · rw [hinv p.1 (by omega), hsq p.2 (by omega)]

end EqBelowX

/-! ### 2. Contraction Fixed Point, Existence, Uniqueness & Triangularity -/

/-- Canonical unit wrapper for any bivariate series with constant coefficient `1`. -/
noncomputable def unitOfConstOne (A : MvPowerSeries (Fin 2) ℤ)
    (hA : MvPowerSeries.constantCoeff A = 1) : (MvPowerSeries (Fin 2) ℤ)ˣ :=
  ⟨A, MvPowerSeries.invOfUnit A 1,
    MvPowerSeries.mul_invOfUnit A 1 (hA.trans Units.val_one.symm),
    MvPowerSeries.invOfUnit_mul A 1 (hA.trans Units.val_one.symm)⟩

@[simp]
theorem val_unitOfConstOne (A : MvPowerSeries (Fin 2) ℤ)
    (hA : MvPowerSeries.constantCoeff A = 1) :
    (unitOfConstOne A hA).val = A := rfl

theorem hannaPairedTerm_zero_eq_sub_sq (u : (MvPowerSeries (Fin 2) ℤ)ˣ) :
    hannaPairedTerm u 0 = (u.val - 1) - (u⁻¹).val * (u.val - 1) ^ 2 := by
  rw [hannaPairedTerm_zero]
  have hu : (u⁻¹).val * u.val = 1 := Units.inv_mul u
  calc (1 : MvPowerSeries (Fin 2) ℤ) - (u⁻¹).val
      = (u.val - 1) - (((u⁻¹).val * u.val) * (u.val - 2) + (u⁻¹).val) := by rw [hu]; ring
    _ = (u.val - 1) - (u⁻¹).val * (u.val - 1) ^ 2 := by ring

/-- Recursive RHS determining `[x^(d 0) y^(d 1)] A_r` for `d 0 ≥ 1` solely from `x`-degrees `< d 0`. -/
noncomputable def nextCoeff (r : ℤ) (u : (MvPowerSeries (Fin 2) ℤ)ˣ) (d : Fin 2 →₀ ℕ) : ℤ :=
  MvPowerSeries.coeff d (mvX * mvY * (u ^ r).val) +
    MvPowerSeries.coeff d ((u⁻¹).val * (u.val - 1) ^ 2) -
    ∑ m ∈ Finset.Ico 1 (d 0 + 1), MvPowerSeries.coeff d (hannaPairedTerm u m)

theorem nextCoeff_congr (r : ℤ) {N : ℕ} {u v : (MvPowerSeries (Fin 2) ℤ)ˣ}
    (hu1 : EqBelowX 1 u.val 1) (hv1 : EqBelowX 1 v.val 1)
    (h : EqBelowX N u.val v.val) {d : Fin 2 →₀ ℕ} (hd : d 0 < N + 1) :
    nextCoeff r u d = nextCoeff r v d := by
  unfold nextCoeff
  have hrhs : MvPowerSeries.coeff d (mvX * mvY * (u ^ r).val) =
      MvPowerSeries.coeff d (mvX * mvY * (v ^ r).val) := by
    have h1 := EqBelowX.mvX_pow_mul (t := 1) (by omega)
      ((EqBelowX.refl N mvY).mul (h.unit_zpow r))
    simpa only [pow_one, mul_assoc] using h1 d hd
  have hsq := EqBelowX.inv_mul_sub_one_sq hu1 hv1 h d hd
  have hsum : ∑ m ∈ Finset.Ico 1 (d 0 + 1), MvPowerSeries.coeff d (hannaPairedTerm u m) =
      ∑ m ∈ Finset.Ico 1 (d 0 + 1), MvPowerSeries.coeff d (hannaPairedTerm v m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have htri : 1 ≤ m * (m + 1) / 2 := by
      have hle := le_triExp_natCast m
      rw [triExp_natCast] at hle
      omega
    have hdiff := (h.unit_zpow (m : ℤ)).sub (h.unit_zpow (-1 - (m : ℤ)))
    have hm_term := EqBelowX.mvX_pow_mul htri
      ((EqBelowX.refl N ((-1 : MvPowerSeries (Fin 2) ℤ) ^ m)).mul hdiff) d hd
    have hc1 : hannaPairedTerm u m = mvX ^ (m * (m + 1) / 2) *
        ((-1 : MvPowerSeries (Fin 2) ℤ) ^ m * ((u ^ (m : ℤ)).val - (u ^ (-1 - (m : ℤ))).val)) := by
      unfold hannaPairedTerm; ring
    have hc2 : hannaPairedTerm v m = mvX ^ (m * (m + 1) / 2) *
        ((-1 : MvPowerSeries (Fin 2) ℤ) ^ m * ((v ^ (m : ℤ)).val - (v ^ (-1 - (m : ℤ))).val)) := by
      unfold hannaPairedTerm; ring
    rwa [hc1, hc2]
  rw [hrhs, hsq, hsum]

theorem isHannaParamSeries_unit_iff (r : ℤ) (u : (MvPowerSeries (Fin 2) ℤ)ˣ) :
    IsHannaParamSeries r u.val ↔
      EqBelowX 1 u.val 1 ∧
        ∀ d : Fin 2 →₀ ℕ, 1 ≤ d 0 → MvPowerSeries.coeff d u.val = nextCoeff r u d := by
  rw [isHannaParamSeries_iff_forall_coeff]
  constructor
  · rintro ⟨v, hvu, hcoeff⟩
    have hv : v = u := Units.ext hvu
    subst hv
    have hinv1 : EqBelowX 1 (v⁻¹).val 1 := by
      intro d hd
      have hd0 : d 0 = 0 := by omega
      have h0 := hcoeff d
      have hrhs0 : MvPowerSeries.coeff d (mvX * mvY * (v ^ r).val) = 0 := by
        simpa only [pow_one, mul_assoc] using
          coeff_mvX_pow_mul_eq_zero (d := d) (t := 1) (by omega) (mvY * (v ^ r).val)
      rw [hd0, zero_add, Finset.sum_range_one, hannaPairedTerm_zero, map_sub, hrhs0] at h0
      omega
    have hv1 : EqBelowX 1 v.val 1 := by
      simpa using EqBelowX.unit_inv (u := v⁻¹) (v := 1) hinv1
    refine ⟨hv1, fun d hd1 => ?_⟩
    have hd_ne : d ≠ 0 := fun h => by simp [h] at hd1
    have hc1 : MvPowerSeries.coeff d (1 : MvPowerSeries (Fin 2) ℤ) = 0 := by
      rw [MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => (hd_ne h).elim]
    have hsplit : Finset.range (d 0 + 1) = insert 0 (Finset.Ico 1 (d 0 + 1)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hcd := hcoeff d
    rw [hsplit, Finset.sum_insert (by simp), hannaPairedTerm_zero_eq_sub_sq,
      map_sub, map_sub, hc1] at hcd
    unfold nextCoeff
    omega
  · rintro ⟨hu1, hrec⟩
    refine ⟨u, rfl, fun d => ?_⟩
    rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd1
    · have hinv1 : EqBelowX 1 (u⁻¹).val 1 := by
        simpa using EqBelowX.unit_inv (u := u) (v := 1) hu1
      have hrhs0 : MvPowerSeries.coeff d (mvX * mvY * (u ^ r).val) = 0 := by
        simpa only [pow_one, mul_assoc] using
          coeff_mvX_pow_mul_eq_zero (d := d) (t := 1) (by omega) (mvY * (u ^ r).val)
      rw [hd0, zero_add, Finset.sum_range_one, hannaPairedTerm_zero, map_sub, hrhs0,
        hinv1 d (by omega), sub_self]
    · have hd_ne : d ≠ 0 := fun h => by simp [h] at hd1
      have hc1 : MvPowerSeries.coeff d (1 : MvPowerSeries (Fin 2) ℤ) = 0 := by
        rw [MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => (hd_ne h).elim]
      have hsplit : Finset.range (d 0 + 1) = insert 0 (Finset.Ico 1 (d 0 + 1)) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hcd := hrec d hd1
      unfold nextCoeff at hcd
      rw [hsplit, Finset.sum_insert (by simp), hannaPairedTerm_zero_eq_sub_sq,
        map_sub, map_sub, hc1]
      omega

private noncomputable def approxStepF (r : ℤ) (u : (MvPowerSeries (Fin 2) ℤ)ˣ) :
    MvPowerSeries (Fin 2) ℤ :=
  fun d => if d 0 = 0 then MvPowerSeries.coeff d (1 : MvPowerSeries (Fin 2) ℤ) else nextCoeff r u d

private theorem constantCoeff_approxStepF (r : ℤ) (u : (MvPowerSeries (Fin 2) ℤ)ˣ) :
    MvPowerSeries.constantCoeff (approxStepF r u) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_apply, approxStepF]
  simp [MvPowerSeries.coeff_zero_one]

private noncomputable def approx (r : ℤ) : ℕ → (MvPowerSeries (Fin 2) ℤ)ˣ
  | 0 => 1
  | n + 1 => unitOfConstOne (approxStepF r (approx r n)) (constantCoeff_approxStepF r (approx r n))

private theorem coeff_approx_succ (r : ℤ) (n : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (approx r (n + 1)).val =
      if d 0 = 0 then MvPowerSeries.coeff d (1 : MvPowerSeries (Fin 2) ℤ)
      else nextCoeff r (approx r n) d :=
  rfl

private theorem approx_eqBelowX_one (r : ℤ) (n : ℕ) :
    EqBelowX 1 (approx r n).val 1 := by
  cases n with
  | zero => exact EqBelowX.refl 1 1
  | succ n =>
    intro d hd
    have hd0 : d 0 = 0 := by omega
    rw [coeff_approx_succ, ite_eq_left_iff.mpr fun h => (h hd0).elim]

private theorem approx_succ_agree (r : ℤ) (n : ℕ) :
    EqBelowX (n + 1) (approx r n).val (approx r (n + 1)).val := by
  induction n with
  | zero =>
    exact (approx_eqBelowX_one r 0).trans (approx_eqBelowX_one r 1).symm
  | succ n ih =>
    intro d hd
    rw [coeff_approx_succ, coeff_approx_succ]
    split_ifs with hd0
    · rfl
    · exact nextCoeff_congr r (approx_eqBelowX_one r n) (approx_eqBelowX_one r (n + 1)) ih hd

private theorem approx_le_agree (r : ℤ) {n m : ℕ} (hnm : n ≤ m) :
    EqBelowX (n + 1) (approx r n).val (approx r m).val := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact EqBelowX.refl _ _
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · exact EqBelowX.refl _ _
    · exact (ih (by omega)).trans ((approx_succ_agree r m).mono (by omega))

private noncomputable def hannaConstruct (r : ℤ) : MvPowerSeries (Fin 2) ℤ :=
  fun d => MvPowerSeries.coeff d (approx r (d 0)).val

private theorem hannaConstruct_agree (r : ℤ) (N : ℕ) :
    EqBelowX (N + 1) (hannaConstruct r) (approx r N).val := by
  intro d hd
  change MvPowerSeries.coeff d (approx r (d 0)).val = MvPowerSeries.coeff d (approx r N).val
  exact approx_le_agree r (by omega) d (by omega)

private theorem isHannaParamSeries_hannaConstruct (r : ℤ) :
    IsHannaParamSeries r (hannaConstruct r) := by
  have h1 : EqBelowX 1 (hannaConstruct r) 1 :=
    (hannaConstruct_agree r 0).trans (approx_eqBelowX_one r 0)
  have hc0 : MvPowerSeries.constantCoeff (hannaConstruct r) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h1 0 (by simp),
      MvPowerSeries.coeff_zero_one]
  let u := unitOfConstOne (hannaConstruct r) hc0
  have hu_val : u.val = hannaConstruct r := rfl
  rw [← hu_val, isHannaParamSeries_unit_iff]
  refine ⟨h1, fun d hd1 => ?_⟩
  have hN : EqBelowX (d 0) u.val (approx r (d 0)).val :=
    (hannaConstruct_agree r (d 0)).mono (by omega)
  have hstep : MvPowerSeries.coeff d u.val =
      MvPowerSeries.coeff d (approx r (d 0 + 1)).val :=
    hannaConstruct_agree r (d 0 + 1) d (by omega)
  have hne0 : d 0 ≠ 0 := by omega
  rw [hstep, coeff_approx_succ, ite_eq_right_iff.mpr fun h => (hne0 h).elim]
  exact nextCoeff_congr r (approx_eqBelowX_one r (d 0)) h1 hN.symm (d := d) (by omega)

/-- Existence and uniqueness of `A_r(x, y) ∈ ℤ⟦x, y⟧` solving `IsHannaParamSeries r`. -/
theorem hanna_param_series_exists_unique_proof (r : ℤ) :
    ∃! A : MvPowerSeries (Fin 2) ℤ, IsHannaParamSeries r A := by
  refine ⟨hannaConstruct r, isHannaParamSeries_hannaConstruct r, fun A hA => ?_⟩
  rcases hA with ⟨u, rfl, hsum_u⟩
  have hA' : IsHannaParamSeries r u.val := ⟨u, rfl, hsum_u⟩
  have hc0 : MvPowerSeries.constantCoeff (hannaConstruct r) = 1 :=
    constantCoeff_eq_one_of_isHannaParamSeries (isHannaParamSeries_hannaConstruct r)
  let v := unitOfConstOne (hannaConstruct r) hc0
  have hv' : IsHannaParamSeries r v.val := isHannaParamSeries_hannaConstruct r
  obtain ⟨hu1, hurec⟩ := (isHannaParamSeries_unit_iff r u).mp hA'
  obtain ⟨hv1, hvrec⟩ := (isHannaParamSeries_unit_iff r v).mp hv'
  have hEq : ∀ N : ℕ, EqBelowX N u.val v.val := by
    intro N
    induction N with
    | zero => intro d hd; omega
    | succ N ih =>
      intro d hd
      rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd1
      · exact (hu1 d (by omega)).trans (hv1 d (by omega)).symm
      · rw [hurec d hd1, hvrec d hd1]
        exact nextCoeff_congr r hu1 hv1 ih hd
  ext d
  exact hEq (d 0 + 1) d (by omega)

/-- Existence and uniqueness of `A(x, y) ∈ ℤ⟦x, y⟧` solving OEIS A355350 (`IsHannaSeries`). -/
theorem hanna_series_exists_unique_proof :
    ∃! A : MvPowerSeries (Fin 2) ℤ, IsHannaSeries A := by
  simpa only [isHannaParamSeries_zero_iff] using hanna_param_series_exists_unique_proof 0

theorem isHannaParamSeries_hannaParamSeries (r : ℤ) :
    IsHannaParamSeries r (hannaParamSeries r) :=
  Classical.epsilon_spec (hanna_param_series_exists_unique_proof r).exists

theorem isHannaSeries_hannaSeries : IsHannaSeries hannaSeries :=
  Classical.epsilon_spec hanna_series_exists_unique_proof.exists

theorem hannaSeries_eq_hannaParamSeries_zero : hannaSeries = hannaParamSeries 0 :=
  hanna_series_exists_unique_proof.unique isHannaSeries_hannaSeries
    ((isHannaParamSeries_zero_iff _).mp (isHannaParamSeries_hannaParamSeries 0))

@[simp]
theorem T_eq_TParam_zero (n k : ℕ) : T n k = TParam 0 n k := by
  simp [T, TParam, hannaSeries_eq_hannaParamSeries_zero]

/-- Triangularity predicate: coefficients vanish above the main diagonal (`d 0 < d 1`). -/
private def IsTriangular (f : MvPowerSeries (Fin 2) ℤ) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, d 0 < d 1 → MvPowerSeries.coeff d f = 0

private theorem isTriangular_one : IsTriangular 1 := by
  intro d hd
  have hd_ne : d ≠ 0 := fun h => by simp [h] at hd
  rw [MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => (hd_ne h).elim]

private theorem isTriangular_neg_one : IsTriangular (-1) := by
  intro d hd
  simp [isTriangular_one d hd]

private theorem isTriangular_mul {f g : MvPowerSeries (Fin 2) ℤ}
    (hf : IsTriangular f) (hg : IsTriangular g) : IsTriangular (f * g) := by
  intro d hd
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hmem := Finset.mem_antidiagonal.mp hp
  have hp0 : p.1 0 + p.2 0 = d 0 := by simpa [Finsupp.add_apply] using congr($hmem 0)
  have hp1 : p.1 1 + p.2 1 = d 1 := by simpa [Finsupp.add_apply] using congr($hmem 1)
  rcases lt_or_ge (p.1 0) (p.1 1) with h1 | h1
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

private theorem isTriangular_pow {f : MvPowerSeries (Fin 2) ℤ} (hf : IsTriangular f) (m : ℕ) :
    IsTriangular (f ^ m) := by
  induction m with
  | zero => exact isTriangular_one
  | succ m ih => simpa only [pow_succ] using isTriangular_mul ih hf

private theorem isTriangular_unit_inv {u : (MvPowerSeries (Fin 2) ℤ)ˣ}
    (hc : MvPowerSeries.constantCoeff u.val = 1) (hu : IsTriangular u.val) :
    IsTriangular (u⁻¹).val := by
  have hkey : ∀ s : ℕ, ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 ≤ s → d 0 < d 1 →
      MvPowerSeries.coeff d (u⁻¹).val = 0 := by
    intro s
    induction s with
    | zero => intro d hle hd; omega
    | succ s ih =>
      intro d hle hd
      have hd_ne : d ≠ 0 := fun h => by simp [h] at hd
      have hmul : MvPowerSeries.coeff d (u.val * (u⁻¹).val) = 0 := by
        rw [Units.mul_inv, MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => (hd_ne h).elim]
      have hmem0 : ((0 : Fin 2 →₀ ℕ), d) ∈ Finset.antidiagonal d := by
        rw [Finset.mem_antidiagonal, zero_add]
      rw [MvPowerSeries.coeff_mul, ← Finset.insert_erase hmem0,
        Finset.sum_insert (Finset.notMem_erase _ _)] at hmul
      dsimp only at hmul
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc, one_mul] at hmul
      have hrest : ∑ x ∈ (Finset.antidiagonal d).erase (0, d),
          MvPowerSeries.coeff x.1 u.val * MvPowerSeries.coeff x.2 (u⁻¹).val = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        obtain ⟨hne, had⟩ := Finset.mem_erase.mp hp
        have hsum := Finset.mem_antidiagonal.mp had
        have hp0 : p.1 0 + p.2 0 = d 0 := by simpa [Finsupp.add_apply] using congr($hsum 0)
        have hp1 : p.1 1 + p.2 1 = d 1 := by simpa [Finsupp.add_apply] using congr($hsum 1)
        have hp1_ne : p.1 ≠ 0 := by
          intro h0
          apply hne
          rw [h0, zero_add] at hsum
          exact Prod.ext h0 hsum
        have hp1_pos : 0 < p.1 0 + p.1 1 := by
          by_contra hle0
          apply hp1_ne
          ext ⟨i, hi⟩
          rcases i with _ | _ | i
          · change p.1 0 = 0; omega
          · change p.1 1 = 0; omega
          · omega
        rcases lt_or_ge (p.1 0) (p.1 1) with hlt1 | hge1
        · rw [hu p.1 hlt1, zero_mul]
        · rw [ih p.2 (by omega) (by omega), mul_zero]
      rw [hrest, add_zero] at hmul
      exact hmul
  exact fun d hd => hkey (d 0 + d 1) d le_rfl hd

private theorem isTriangular_unit_zpow {u : (MvPowerSeries (Fin 2) ℤ)ˣ}
    (hc : MvPowerSeries.constantCoeff u.val = 1) (hu : IsTriangular u.val) (m : ℤ) :
    IsTriangular (u ^ m).val := by
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val] using
      isTriangular_pow hu k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact isTriangular_pow (isTriangular_unit_inv hc hu) (k + 1)

private theorem isTriangular_approx (r : ℤ) (n : ℕ) :
    IsTriangular (approx r n).val := by
  induction n with
  | zero => exact isTriangular_one
  | succ n ih =>
    have hc : MvPowerSeries.constantCoeff (approx r n).val = 1 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        approx_eqBelowX_one r n 0 (by simp), MvPowerSeries.coeff_zero_one]
    intro d hd
    rw [coeff_approx_succ]
    split_ifs with hd0
    · exact isTriangular_one d hd
    · unfold nextCoeff
      have hrhs : MvPowerSeries.coeff d (mvX * mvY * (approx r n ^ r).val) = 0 := by
        have hxy : mvX * mvY = MvPowerSeries.monomial (bideg 1 1) (1 : ℤ) := by
          rw [mvX, mvY, MvPowerSeries.X_def, MvPowerSeries.X_def,
            MvPowerSeries.monomial_mul_monomial, one_mul, bideg]
        rw [hxy, MvPowerSeries.coeff_monomial_mul]
        split_ifs with hle
        · have h0 : 1 ≤ d 0 := by simpa using hle 0
          have h1 : 1 ≤ d 1 := by simpa using hle 1
          rw [one_mul]
          refine isTriangular_unit_zpow hc ih r (d - bideg 1 1) ?_
          simp only [Finsupp.tsub_apply, bideg_zero_apply, bideg_one_apply]
          omega
        · rfl
      have hsub1 : IsTriangular ((approx r n).val - 1) := by
        intro e he; simp [ih e he, isTriangular_one e he]
      have hsq : MvPowerSeries.coeff d
          (((approx r n)⁻¹).val * ((approx r n).val - 1) ^ 2) = 0 :=
        isTriangular_mul (isTriangular_unit_inv hc ih) (isTriangular_pow hsub1 2) d hd
      have hsum : ∑ m ∈ Finset.Ico 1 (d 0 + 1),
          MvPowerSeries.coeff d (hannaPairedTerm (approx r n) m) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have hcomm : hannaPairedTerm (approx r n) m =
            mvX ^ (m * (m + 1) / 2) * ((-1 : MvPowerSeries (Fin 2) ℤ) ^ m *
              ((approx r n ^ (m : ℤ)).val - (approx r n ^ (-1 - (m : ℤ))).val)) := by
          unfold hannaPairedTerm; ring
        rw [hcomm, mvX, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul]
        split_ifs with hle
        · rw [one_mul]
          have htri_diff : IsTriangular ((-1 : MvPowerSeries (Fin 2) ℤ) ^ m *
              ((approx r n ^ (m : ℤ)).val - (approx r n ^ (-1 - (m : ℤ))).val)) := by
            refine isTriangular_mul (isTriangular_pow isTriangular_neg_one m) fun e he => ?_
            rw [map_sub, isTriangular_unit_zpow hc ih (m : ℤ) e he,
              isTriangular_unit_zpow hc ih (-1 - (m : ℤ)) e he, sub_zero]
          refine htri_diff (d - Finsupp.single (0 : Fin 2) (m * (m + 1) / 2)) ?_
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          omega
        · rfl
      rw [hrhs, hsq, hsum]
      ring

/-- Triangularity of `T_r(n, k)`: every entry strictly above the main diagonal vanishes. -/
theorem TParam_eq_zero_of_lt (r : ℤ) {n k : ℕ} (hnk : n < k) : TParam r n k = 0 := by
  have hEq : hannaParamSeries r = hannaConstruct r :=
    (hanna_param_series_exists_unique_proof r).unique
      (isHannaParamSeries_hannaParamSeries r) (isHannaParamSeries_hannaConstruct r)
  unfold TParam
  rw [hEq, ← bideg, hannaConstruct_agree r n (bideg n k) (by simp)]
  exact isTriangular_approx r n (bideg n k) (by simp [hnk])

theorem T_eq_zero_of_lt {n k : ℕ} (hnk : n < k) : T n k = 0 := by
  rw [T_eq_TParam_zero]
  exact TParam_eq_zero_of_lt 0 hnk

/-! ### 3. Generalized Integer Binomials `zbinom` & Algebraic Taylor Remainder -/

/-- Generalized integer binomial coefficient `C(m, k) ∈ ℤ` for `m : ℤ` and `k : ℕ`. -/
def zbinom : ℤ → ℕ → ℤ
  | Int.ofNat n, k => (Nat.choose n k : ℤ)
  | Int.negSucc n, k => (-1 : ℤ) ^ k * (Nat.choose (n + k) k : ℤ)

@[simp]
theorem zbinom_zero_right (m : ℤ) : zbinom m 0 = 1 := by
  cases m <;> simp [zbinom]

@[simp]
theorem zbinom_zero_left (k : ℕ) : zbinom 0 (k + 1) = 0 := by
  simp [zbinom]

theorem zbinom_add_one (m : ℤ) (k : ℕ) :
    zbinom (m + 1) (k + 1) = zbinom m (k + 1) + zbinom m k := by
  cases m with
  | ofNat n =>
    change zbinom (Int.ofNat (n + 1)) (k + 1) =
      zbinom (Int.ofNat n) (k + 1) + zbinom (Int.ofNat n) k
    simp only [zbinom, Nat.choose_succ_succ, Nat.cast_add]
    ring
  | negSucc n =>
    cases n with
    | zero =>
      have hm : Int.negSucc 0 + 1 = 0 := by omega
      rw [hm]
      simp only [zbinom, zero_add, Nat.choose_zero_succ, Nat.choose_self, Nat.cast_zero,
        Nat.cast_one, pow_succ]
      ring
    | succ n =>
      have hm : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [hm]
      simp only [zbinom]
      have hch : (n + 1 + (k + 1)).choose (k + 1) =
          (n + k + 1).choose k + (n + k + 1).choose (k + 1) := by
        simpa only [show n + 1 + (k + 1) = (n + k + 1) + 1 by omega] using
          Nat.choose_succ_succ (n + k + 1) k
      have hn1 : n + (k + 1) = n + k + 1 := by omega
      have hn2 : n + 1 + k = n + k + 1 := by omega
      rw [hch, hn1, hn2, Nat.cast_add, pow_succ]
      ring

private theorem zbinom_int_ind {P : ℤ → Prop} (h0 : P 0)
    (hup : ∀ z : ℤ, P z → P (z + 1)) (hdown : ∀ z : ℤ, P (z + 1) → P z) (m : ℤ) : P m := by
  cases m with
  | ofNat n =>
    induction n with
    | zero => exact h0
    | succ n ih =>
      simpa only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] using hup (n : ℤ) ih
  | negSucc n =>
    induction n with
    | zero =>
      have hm : Int.negSucc 0 + 1 = 0 := by omega
      exact hdown _ (hm ▸ h0)
    | succ n ih =>
      have hm : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      exact hdown _ (hm ▸ ih)

theorem zbinom_one (m : ℤ) : zbinom m 1 = m := by
  refine zbinom_int_ind (P := fun z => zbinom z 1 = z) (by rfl) (fun z hz => ?_)
    (fun z hz => ?_) m
  · rw [zbinom_add_one, hz, zbinom_zero_right]
  · have h := zbinom_add_one z 0
    change zbinom (z + 1) 1 = zbinom z 1 + zbinom z 0 at h
    rw [hz, zbinom_zero_right] at h
    omega

theorem two_mul_zbinom_two (m : ℤ) : 2 * zbinom m 2 = m * (m - 1) := by
  refine zbinom_int_ind (P := fun z => 2 * zbinom z 2 = z * (z - 1)) (by rfl)
    (fun z hz => ?_) (fun z hz => ?_) m
  · rw [zbinom_add_one, mul_add, hz, zbinom_one]; ring
  · have h : 2 * zbinom (z + 1) 2 = 2 * zbinom z 2 + 2 * zbinom z 1 := by
      rw [zbinom_add_one, mul_add]
    rw [hz, zbinom_one] at h
    have hid : (z + 1) * (z + 1 - 1) - 2 * z = z * (z - 1) := by ring
    omega

theorem six_mul_zbinom_three (m : ℤ) : 6 * zbinom m 3 = m * (m - 1) * (m - 2) := by
  refine zbinom_int_ind (P := fun z => 6 * zbinom z 3 = z * (z - 1) * (z - 2)) (by rfl)
    (fun z hz => ?_) (fun z hz => ?_) m
  · have h : 6 * zbinom (z + 1) 3 = 6 * zbinom z 3 + 3 * (2 * zbinom z 2) := by
      rw [zbinom_add_one]; ring
    rw [h, hz, two_mul_zbinom_two]; ring
  · have h : 6 * zbinom (z + 1) 3 = 6 * zbinom z 3 + 3 * (2 * zbinom z 2) := by
      rw [zbinom_add_one]; ring
    rw [hz, two_mul_zbinom_two] at h
    have hid : (z + 1) * (z + 1 - 1) * (z + 1 - 2) - 3 * (z * (z - 1)) =
        z * (z - 1) * (z - 2) := by ring
    omega

theorem twentyfour_mul_zbinom_four (m : ℤ) :
    24 * zbinom m 4 = m * (m - 1) * (m - 2) * (m - 3) := by
  refine zbinom_int_ind (P := fun z => 24 * zbinom z 4 = z * (z - 1) * (z - 2) * (z - 3))
    (by rfl) (fun z hz => ?_) (fun z hz => ?_) m
  · have h : 24 * zbinom (z + 1) 4 = 24 * zbinom z 4 + 4 * (6 * zbinom z 3) := by
      rw [zbinom_add_one]; ring
    rw [h, hz, six_mul_zbinom_three]; ring
  · have h : 24 * zbinom (z + 1) 4 = 24 * zbinom z 4 + 4 * (6 * zbinom z 3) := by
      rw [zbinom_add_one]; ring
    rw [hz, six_mul_zbinom_three] at h
    have hid : (z + 1) * (z + 1 - 1) * (z + 1 - 2) * (z + 1 - 3) -
        4 * (z * (z - 1) * (z - 2)) = z * (z - 1) * (z - 2) * (z - 3) := by ring
    omega

theorem zbinom_pair_one (m : ℕ) :
    zbinom (m : ℤ) 1 - zbinom (-1 - (m : ℤ)) 1 = 2 * (m : ℤ) + 1 := by
  rw [zbinom_one, zbinom_one, binom1_pair_diff]

theorem zbinom_pair_two (m : ℕ) :
    zbinom (m : ℤ) 2 - zbinom (-1 - (m : ℤ)) 2 = -(2 * (m : ℤ) + 1) := by
  have h := binom2_pair_diff (m : ℤ)
  rw [← two_mul_zbinom_two, ← two_mul_zbinom_two] at h
  omega

theorem three_mul_zbinom_pair_three (m : ℕ) :
    3 * (zbinom (m : ℤ) 3 - zbinom (-1 - (m : ℤ)) 3) =
      (2 * (m : ℤ) + 1) * (((m * (m + 1) / 2 : ℕ) : ℤ) + 3) := by
  have htri := two_mul_natCast_triExp (m : ℤ)
  rw [triExp_natCast] at htri
  have key : 6 * (zbinom (m : ℤ) 3 - zbinom (-1 - (m : ℤ)) 3) =
      2 * ((2 * (m : ℤ) + 1) * (((m * (m + 1) / 2 : ℕ) : ℤ) + 3)) := by
    calc 6 * (zbinom (m : ℤ) 3 - zbinom (-1 - (m : ℤ)) 3)
        = 6 * zbinom (m : ℤ) 3 - 6 * zbinom (-1 - (m : ℤ)) 3 := by ring
      _ = (2 * (m : ℤ) + 1) * ((m : ℤ) * ((m : ℤ) + 1) + 6) := by
            rw [six_mul_zbinom_three, six_mul_zbinom_three, binom3_pair_diff]
      _ = (2 * (m : ℤ) + 1) * (2 * ((m * (m + 1) / 2 : ℕ) : ℤ) + 6) := by rw [← htri]
      _ = 2 * ((2 * (m : ℤ) + 1) * (((m * (m + 1) / 2 : ℕ) : ℤ) + 3)) := by ring
  omega

theorem three_mul_zbinom_pair_four (m : ℕ) :
    3 * (zbinom (m : ℤ) 4 - zbinom (-1 - (m : ℤ)) 4) =
      -(2 * (m : ℤ) + 1) * (2 * ((m * (m + 1) / 2 : ℕ) : ℤ) + 3) := by
  have htri := two_mul_natCast_triExp (m : ℤ)
  rw [triExp_natCast] at htri
  have key : 24 * (zbinom (m : ℤ) 4 - zbinom (-1 - (m : ℤ)) 4) =
      8 * (-(2 * (m : ℤ) + 1) * (2 * ((m * (m + 1) / 2 : ℕ) : ℤ) + 3)) := by
    calc 24 * (zbinom (m : ℤ) 4 - zbinom (-1 - (m : ℤ)) 4)
        = 24 * zbinom (m : ℤ) 4 - 24 * zbinom (-1 - (m : ℤ)) 4 := by ring
      _ = -8 * (2 * (m : ℤ) + 1) * ((m : ℤ) * ((m : ℤ) + 1) + 3) := by
            rw [twentyfour_mul_zbinom_four, twentyfour_mul_zbinom_four, binom4_pair_diff]
      _ = -8 * (2 * (m : ℤ) + 1) * (2 * ((m * (m + 1) / 2 : ℕ) : ℤ) + 3) := by rw [← htri]
      _ = 8 * (-(2 * (m : ℤ) + 1) * (2 * ((m * (m + 1) / 2 : ℕ) : ℤ) + 3)) := by ring
  omega

/-- Truncated binomial expansion `∑_{j=0}^N C(m, j) B^j` over any commutative ring `A`. -/
def zbinomSum {A : Type*} [CommRing A] (B : A) (m : ℤ) (N : ℕ) : A :=
  ∑ j ∈ Finset.range (N + 1), (zbinom m j : A) * B ^ j

theorem zbinomSum_mul_one_add {A : Type*} [CommRing A] (B : A) (m : ℤ) (N : ℕ) :
    zbinomSum B m N * (1 + B) =
      zbinomSum B (m + 1) N + (zbinom m N : A) * B ^ (N + 1) := by
  induction N with
  | zero =>
    simp only [zbinomSum, zero_add, Finset.sum_range_one, zbinom_zero_right, Int.cast_one,
      pow_zero, pow_one, mul_one]
    ring
  | succ N ih =>
    have hsplit : ∀ z : ℤ, zbinomSum B z (N + 1) =
        zbinomSum B z N + (zbinom z (N + 1) : A) * B ^ (N + 1) := by
      intro z
      unfold zbinomSum
      rw [Finset.sum_range_succ (n := N + 1)]
    rw [hsplit m, hsplit (m + 1), add_mul, ih, zbinom_add_one, Int.cast_add,
      pow_succ B (N + 1)]
    ring

/-- Algebraic Taylor remainder theorem for `u^m` (`m ∈ ℤ`) around `1`: in any commutative ring
`A`, `(u.val - 1)^(N + 1)` divides `(u^m).val - ∑_{j=0}^N C(m, j) (u.val - 1)^j`. -/
theorem dvd_zpow_sub_zbinomSum {A : Type*} [CommRing A] (u : Aˣ) (m : ℤ) (N : ℕ) :
    (u.val - 1) ^ (N + 1) ∣ (u ^ m).val - zbinomSum (u.val - 1) m N := by
  set B : A := u.val - 1
  have huB : u.val = 1 + B := by simp [B]
  have hstep_eq : ∀ z : ℤ, (u ^ (z + 1)).val - zbinomSum B (z + 1) N =
      ((u ^ z).val - zbinomSum B z N) * u.val + (zbinom z N : A) * B ^ (N + 1) := by
    intro z
    have hz : (u ^ (z + 1)).val = (u ^ z).val * u.val := by
      rw [zpow_add_one, Units.val_mul]
    have hmul := zbinomSum_mul_one_add B z N
    rw [← huB] at hmul
    calc (u ^ (z + 1)).val - zbinomSum B (z + 1) N
        = (u ^ z).val * u.val - (zbinomSum B z N * u.val - (zbinom z N : A) * B ^ (N + 1)) := by
            rw [hz, hmul]; ring
      _ = ((u ^ z).val - zbinomSum B z N) * u.val + (zbinom z N : A) * B ^ (N + 1) := by
            ring
  refine zbinom_int_ind (P := fun z => B ^ (N + 1) ∣ (u ^ z).val - zbinomSum B z N)
    ?_ (fun z hz => ?_) (fun z hz => ?_) m
  · have h0 : zbinomSum B 0 N = 1 := by
      unfold zbinomSum
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rcases Nat.exists_eq_succ_of_ne_zero hj0 with ⟨k, rfl⟩
        simp [zbinom_zero_left]
      · simp
    simp [h0]
  · rw [hstep_eq z]
    exact dvd_add (hz.mul_right _) (dvd_mul_left _ _)
  · have hmul_u : B ^ (N + 1) ∣ ((u ^ z).val - zbinomSum B z N) * u.val := by
      have hsub := dvd_sub hz (dvd_mul_left (B ^ (N + 1)) (zbinom z N : A))
      rwa [hstep_eq z, add_sub_cancel_right] at hsub
    have hinv := hmul_u.mul_right (u⁻¹).val
    rwa [mul_assoc, Units.mul_inv, mul_one] at hinv

/-! ### 4. Bivariate-to-Column Bridge (`colSeries`) & Column Equations (`k = 0..4`) -/

/-- Column `k` generating function `∑_{n ≥ 0} T_r(n, k) X^n ∈ ℤ⟦X⟧`. -/
noncomputable def colSeries (r : ℤ) (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => TParam r n k

@[simp]
theorem coeff_colSeries (r : ℤ) (k n : ℕ) : (colSeries r k).coeff n = TParam r n k :=
  PowerSeries.coeff_mk n _

@[simp]
theorem coeff_colSeries_zero (k n : ℕ) : (colSeries 0 k).coeff n = T n k := by
  rw [coeff_colSeries, T_eq_TParam_zero]

/-- Slice `[y^k] F ∈ ℤ⟦X⟧` of a bivariate formal power series `F ∈ ℤ⟦x, y⟧`. -/
noncomputable def ySlice (k : ℕ) (F : MvPowerSeries (Fin 2) ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => MvPowerSeries.coeff (bideg n k) F

/-- Ring homomorphism viewing `ℤ⟦x, y⟧` as `(ℤ⟦X⟧)⟦Y⟧` (`X = x`, outer variable `Y = y`). -/
noncomputable def toYSeries : MvPowerSeries (Fin 2) ℤ →+* PowerSeries (PowerSeries ℤ) where
  toFun F := PowerSeries.mk fun k => ySlice k F
  map_zero' := by
    ext k n
    simp [ySlice]
  map_one' := by
    ext k n
    simp only [PowerSeries.coeff_mk, ySlice, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [↓reduceIte, PowerSeries.coeff_one]
      split_ifs with hb hn hn
      · rfl
      · exfalso; apply hn; simpa using congr($hb 0)
      · exfalso; apply hb; simp [hn]
      · rfl
    · have hk0 : k ≠ 0 := by omega
      have hb0 : bideg n k ≠ 0 := fun h => by simpa [hk0] using congr($h 1)
      simp [hk0, hb0]
  map_add' F G := by
    ext k n
    simp [ySlice]
  map_mul' F G := by
    ext k n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, ySlice,
      MvPowerSeries.coeff_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun a => ((a.1 1, a.2 1), (a.1 0, a.2 0)))
      (fun b => (bideg b.2.1 b.1.1, bideg b.2.2 b.1.2))
      ?_ ?_ ?_ ?_ ?_
    · intro a ha
      have hsum := Finset.mem_antidiagonal.mp ha
      have h0 : a.1 0 + a.2 0 = n := by simpa [Finsupp.add_apply] using congr($hsum 0)
      have h1 : a.1 1 + a.2 1 = k := by simpa [Finsupp.add_apply] using congr($hsum 1)
      simp [Finset.mem_product, Finset.mem_antidiagonal, h0, h1]
    · intro b hb
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at hb
      rw [Finset.mem_antidiagonal, bideg_add, hb.2, hb.1]
    · intro a _
      exact Prod.ext (bideg_eta a.1) (bideg_eta a.2)
    · intro b _
      simp
    · intro a _
      simp [bideg_eta]

@[simp]
theorem coeff_coeff_toYSeries (F : MvPowerSeries (Fin 2) ℤ) (k n : ℕ) :
    ((toYSeries F).coeff k).coeff n = MvPowerSeries.coeff (bideg n k) F := by
  change ((PowerSeries.mk fun k => ySlice k F).coeff k).coeff n = _
  rw [PowerSeries.coeff_mk, ySlice, PowerSeries.coeff_mk]

@[simp]
theorem toYSeries_mvX : toYSeries mvX = PowerSeries.C PowerSeries.X := by
  ext k n
  rw [coeff_coeff_toYSeries, mvX, MvPowerSeries.coeff_X, PowerSeries.coeff_C]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [↓reduceIte, PowerSeries.coeff_X]
    split_ifs with hb hn hn
    · rfl
    · exfalso; apply hn; simpa using congr($hb 0)
    · exfalso; apply hb; subst hn; simp [bideg]
    · rfl
  · have hk0 : k ≠ 0 := by omega
    have hb : bideg n k ≠ Finsupp.single 0 1 := fun h => by simpa [hk0] using congr($h 1)
    simp [hk0, hb]

@[simp]
theorem toYSeries_mvY : toYSeries mvY = PowerSeries.X := by
  ext k n
  rw [coeff_coeff_toYSeries, mvY, MvPowerSeries.coeff_X, PowerSeries.coeff_X]
  by_cases hk : k = 1
  · subst hk
    simp only [↓reduceIte, PowerSeries.coeff_one]
    split_ifs with hb hn hn
    · rfl
    · exfalso; apply hn; simpa using congr($hb 0)
    · exfalso; apply hb; subst hn; simp [bideg]
    · rfl
  · have hb : bideg n k ≠ Finsupp.single 1 1 := fun h => hk (by simpa using congr($h 1))
    simp [hk, hb]

private noncomputable def hannaUnit (r : ℤ) : (MvPowerSeries (Fin 2) ℤ)ˣ :=
  unitOfConstOne (hannaParamSeries r)
    (constantCoeff_eq_one_of_isHannaParamSeries (isHannaParamSeries_hannaParamSeries r))

private noncomputable def hannaYUnit (r : ℤ) : (PowerSeries (PowerSeries ℤ))ˣ :=
  Units.map toYSeries.toMonoidHom (hannaUnit r)

private theorem coeff_hannaYUnit (r : ℤ) (k : ℕ) :
    (hannaYUnit r).val.coeff k = colSeries r k := by
  ext n
  change ((toYSeries (hannaParamSeries r)).coeff k).coeff n = (colSeries r k).coeff n
  rw [coeff_coeff_toYSeries, coeff_colSeries, TParam, bideg]

private theorem hannaY_paired_sum_coeff (r : ℤ) (k n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      (((-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
        ((hannaYUnit r ^ (m : ℤ)).val.coeff k -
          (hannaYUnit r ^ (-1 - (m : ℤ))).val.coeff k)).coeff n) =
      ((PowerSeries.X * (PowerSeries.C PowerSeries.X * (hannaYUnit r ^ r).val)).coeff k).coeff n := by
  obtain ⟨v, hvu, hcoeff⟩ :=
    (isHannaParamSeries_iff_forall_coeff r (hannaParamSeries r)).mp
      (isHannaParamSeries_hannaParamSeries r)
  have hv : v = hannaUnit r := Units.ext hvu
  subst hv
  have hd := hcoeff (bideg n k)
  simp only [bideg_zero_apply] at hd
  have hrhs :
      MvPowerSeries.coeff (bideg n k) (mvX * mvY * (hannaUnit r ^ r).val) =
        ((PowerSeries.X *
          (PowerSeries.C PowerSeries.X * (hannaYUnit r ^ r).val)).coeff k).coeff n := by
    rw [← coeff_coeff_toYSeries]
    have hmap : toYSeries (mvX * mvY * (hannaUnit r ^ r).val) =
        PowerSeries.X * (PowerSeries.C PowerSeries.X * (hannaYUnit r ^ r).val) := by
      have hz : toYSeries (hannaUnit r ^ r).val = (hannaYUnit r ^ r).val :=
        congrArg Units.val (map_zpow (Units.map toYSeries.toMonoidHom) (hannaUnit r) r)
      rw [map_mul, map_mul, toYSeries_mvX, toYSeries_mvY, hz]
      ring
    rw [hmap]
  rw [← hrhs, ← hd]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← coeff_coeff_toYSeries]
  have hterm : (toYSeries (hannaPairedTerm (hannaUnit r) m)).coeff k =
      (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
        ((hannaYUnit r ^ (m : ℤ)).val.coeff k -
          (hannaYUnit r ^ (-1 - (m : ℤ))).val.coeff k) := by
    have hz1 : toYSeries (hannaUnit r ^ (m : ℤ)).val = (hannaYUnit r ^ (m : ℤ)).val :=
      congrArg Units.val (map_zpow (Units.map toYSeries.toMonoidHom) (hannaUnit r) (m : ℤ))
    have hz2 : toYSeries (hannaUnit r ^ (-1 - (m : ℤ))).val = (hannaYUnit r ^ (-1 - (m : ℤ))).val :=
      congrArg Units.val (map_zpow (Units.map toYSeries.toMonoidHom) (hannaUnit r) (-1 - (m : ℤ)))
    have hmap_term : toYSeries (hannaPairedTerm (hannaUnit r) m) =
        PowerSeries.C ((-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2)) *
          ((hannaYUnit r ^ (m : ℤ)).val - (hannaYUnit r ^ (-1 - (m : ℤ))).val) := by
      unfold hannaPairedTerm
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, toYSeries_mvX, map_sub, hz1, hz2]
      have hC : (-1 : PowerSeries (PowerSeries ℤ)) ^ m *
          PowerSeries.C PowerSeries.X ^ (m * (m + 1) / 2) =
          PowerSeries.C ((-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2)) := by
        simp
      rw [hC]
    rw [hmap_term, PowerSeries.coeff_C_mul, map_sub]
  rw [hterm]

/-- Column `0` of `A_r(x, y)` is identically `1` (`A_r(x, 0) = 1` for every `r : ℤ`). -/
@[simp]
theorem colSeries_zero (r : ℤ) : colSeries r 0 = 1 := by
  let v₀ : (PowerSeries ℤ)ˣ := Units.map PowerSeries.constantCoeff.toMonoidHom (hannaYUnit r)
  have hv0_val : v₀.val = colSeries r 0 := by
    change PowerSeries.constantCoeff (hannaYUnit r).val = colSeries r 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hannaYUnit]
  suffices ∀ n : ℕ, v₀.val.coeff n = (1 : PowerSeries ℤ).coeff n by
    rw [← hv0_val]
    exact PowerSeries.ext this
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [hv0_val, coeff_colSeries, PowerSeries.coeff_zero_one]
      unfold TParam
      simpa using constantCoeff_eq_one_of_isHannaParamSeries (isHannaParamSeries_hannaParamSeries r)
    · have hdvd : (PowerSeries.X : PowerSeries ℤ) ^ n ∣ (v₀.val - 1) := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro i hi
        simp [ih i hi]
      rcases hdvd with ⟨q, hq⟩
      have hrel := hannaY_paired_sum_coeff r 0 n
      rw [PowerSeries.coeff_zero_X_mul, map_zero] at hrel
      have hz_coeff : ∀ z : ℤ, (hannaYUnit r ^ z).val.coeff 0 = (v₀ ^ z).val := by
        intro z
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact congrArg Units.val (map_zpow (Units.map PowerSeries.constantCoeff.toMonoidHom)
          (hannaYUnit r) z)
      have hsplit : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_insert (by simp)] at hrel
      have htail : ∑ m ∈ Finset.Ico 1 (n + 1),
          (((-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
            ((hannaYUnit r ^ (m : ℤ)).val.coeff 0 -
              (hannaYUnit r ^ (-1 - (m : ℤ))).val.coeff 0)).coeff n) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [hz_coeff (m : ℤ), hz_coeff (-1 - (m : ℤ))]
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have htri : 1 ≤ m * (m + 1) / 2 := by
          have hle := le_triExp_natCast m
          rw [triExp_natCast] at hle; omega
        have hd1 := dvd_zpow_sub_zbinomSum v₀ (m : ℤ) 0
        have hd2 := dvd_zpow_sub_zbinomSum v₀ (-1 - (m : ℤ)) 0
        simp only [zero_add, pow_one, zbinomSum, Finset.sum_range_one, zbinom_zero_right,
          Int.cast_one, pow_zero, mul_one] at hd1 hd2
        rcases hd1 with ⟨q₁, hq₁⟩
        rcases hd2 with ⟨q₂, hq₂⟩
        have htot_dvd : (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣
            (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
              ((v₀ ^ (m : ℤ)).val - (v₀ ^ (-1 - (m : ℤ))).val) := by
          refine ⟨(-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2 - 1) *
            q * (q₁ - q₂), ?_⟩
          have hdiff : (v₀ ^ (m : ℤ)).val - (v₀ ^ (-1 - (m : ℤ))).val =
              PowerSeries.X ^ n * q * (q₁ - q₂) := by
            calc (v₀ ^ (m : ℤ)).val - (v₀ ^ (-1 - (m : ℤ))).val
                = ((v₀ ^ (m : ℤ)).val - 1) - ((v₀ ^ (-1 - (m : ℤ))).val - 1) := by ring
              _ = (v₀.val - 1) * q₁ - (v₀.val - 1) * q₂ := by rw [hq₁, hq₂]
              _ = PowerSeries.X ^ n * q * (q₁ - q₂) := by rw [hq]; ring
          have hxp : (PowerSeries.X : PowerSeries ℤ) ^ (m * (m + 1) / 2) =
              PowerSeries.X * PowerSeries.X ^ (m * (m + 1) / 2 - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel htri]
          rw [hdiff, hxp, pow_succ]
          ring
        exact PowerSeries.X_pow_dvd_iff.mp htot_dvd n (by omega)
      have hm0 : (((-1 : PowerSeries ℤ) ^ 0 * PowerSeries.X ^ (0 * (0 + 1) / 2) *
          ((hannaYUnit r ^ ((0 : ℕ) : ℤ)).val.coeff 0 -
            (hannaYUnit r ^ (-1 - ((0 : ℕ) : ℤ))).val.coeff 0)).coeff n) =
          v₀.val.coeff n := by
        have hneg : (-1 - (0 : ℤ)) = -1 := by norm_num
        rw [Nat.cast_zero, hneg, hz_coeff 0, hz_coeff (-1), zpow_zero, zpow_neg_one]
        simp only [pow_zero, Nat.zero_mul, Nat.zero_div, one_mul, Units.val_one]
        have hinv_id : (1 : PowerSeries ℤ) - (v₀⁻¹).val =
            (v₀.val - 1) - (v₀⁻¹).val * (v₀.val - 1) ^ 2 := by
          have hv : (v₀⁻¹).val * v₀.val = 1 := Units.inv_mul v₀
          calc (1 : PowerSeries ℤ) - (v₀⁻¹).val
              = (v₀.val - 1) - (((v₀⁻¹).val * v₀.val) * (v₀.val - 2) + (v₀⁻¹).val) := by
                rw [hv]; ring
            _ = (v₀.val - 1) - (v₀⁻¹).val * (v₀.val - 1) ^ 2 := by ring
        have hsq_dvd : (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣
            (v₀⁻¹).val * (v₀.val - 1) ^ 2 := by
          refine ⟨(v₀⁻¹).val * PowerSeries.X ^ (n - 1) * q ^ 2, ?_⟩
          have h2n : PowerSeries.X ^ n * (PowerSeries.X : PowerSeries ℤ) ^ n =
              PowerSeries.X ^ (n + 1) * PowerSeries.X ^ (n - 1) := by
            rw [← pow_add, ← pow_add, show n + n = (n + 1) + (n - 1) by omega]
          calc (v₀⁻¹).val * (v₀.val - 1) ^ 2
              = (v₀⁻¹).val * (PowerSeries.X ^ n * PowerSeries.X ^ n) * q ^ 2 := by rw [hq]; ring
            _ = PowerSeries.X ^ (n + 1) * ((v₀⁻¹).val * PowerSeries.X ^ (n - 1) * q ^ 2) := by
                  rw [h2n]; ring
        have hsq0 := PowerSeries.X_pow_dvd_iff.mp hsq_dvd n (by omega)
        have hn0 : n ≠ 0 := by omega
        have hc1 : (1 : PowerSeries ℤ).coeff n = 0 := by
          rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => (hn0 h).elim]
        rw [hinv_id, map_sub, map_sub, hsq0, hc1]
        ring
      have hn0 : n ≠ 0 := by omega
      rw [hm0, htail, add_zero] at hrel
      rw [hrel, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => (hn0 h).elim]

theorem TParam_zero_right (r : ℤ) (n : ℕ) : TParam r n 0 = if n = 0 then 1 else 0 := by
  rw [← coeff_colSeries, colSeries_zero, PowerSeries.coeff_one]

theorem T_zero_right (n : ℕ) : T n 0 = if n = 0 then 1 else 0 := by
  rw [T_eq_TParam_zero, TParam_zero_right]

private noncomputable def hannaYB (r : ℤ) : PowerSeries (PowerSeries ℤ) :=
  (hannaYUnit r).val - 1

private noncomputable def hannaYBShift (r : ℤ) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun i => colSeries r (i + 1)

private theorem constantCoeff_hannaYB (r : ℤ) : (hannaYB r).constantCoeff = 0 := by
  unfold hannaYB
  rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_hannaYUnit, colSeries_zero, sub_self]

private theorem hannaYB_eq_X_mul (r : ℤ) :
    hannaYB r = PowerSeries.X * hannaYBShift r := by
  have h := PowerSeries.sub_const_eq_X_mul_shift (hannaYB r)
  rw [constantCoeff_hannaYB, map_zero, sub_zero] at h
  rw [h]
  congr 1
  ext i
  simp only [PowerSeries.coeff_mk, hannaYBShift, hannaYB, map_sub, coeff_hannaYUnit,
    PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_zero]

private theorem coeff_hannaYUnit_zpow (r : ℤ) (z : ℤ) (k : ℕ) :
    (hannaYUnit r ^ z).val.coeff k =
      ∑ j ∈ Finset.range (k + 1), (zbinom z j : PowerSeries ℤ) * ((hannaYB r) ^ j).coeff k := by
  have hdvdB : (PowerSeries.X : PowerSeries (PowerSeries ℤ)) ∣ hannaYB r := by
    rw [PowerSeries.X_dvd_iff]
    exact constantCoeff_hannaYB r
  have hdvd_pow : (PowerSeries.X : PowerSeries (PowerSeries ℤ)) ^ (k + 1) ∣
      (hannaYB r) ^ (k + 1) := pow_dvd_pow_of_dvd hdvdB (k + 1)
  have hdvd_rem := hdvd_pow.trans (dvd_zpow_sub_zbinomSum (hannaYUnit r) z k)
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd_rem k (by omega)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  unfold zbinomSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_intCast_mul]
  rfl

private theorem coeff_ps_mul_0 {R : Type*} [Semiring R] (f g : PowerSeries R) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  have had : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [PowerSeries.coeff_mul, had, Finset.sum_singleton]

private theorem coeff_ps_mul_1 {R : Type*} [Semiring R] (f g : PowerSeries R) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  have had : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [PowerSeries.coeff_mul, had, Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem coeff_ps_mul_2 {R : Type*} [Semiring R] (f g : PowerSeries R) :
    (f * g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := by
  have had : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [PowerSeries.coeff_mul, had, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

private theorem coeff_ps_mul_3 (f g : PowerSeries ℤ) :
    (f * g).coeff 3 =
      f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 +
        f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 := by
  have had : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [PowerSeries.coeff_mul, had, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem coeff_ps_mul_4 (f g : PowerSeries ℤ) :
    (f * g).coeff 4 =
      f.coeff 0 * g.coeff 4 + f.coeff 1 * g.coeff 3 + f.coeff 2 * g.coeff 2 +
        f.coeff 3 * g.coeff 1 + f.coeff 4 * g.coeff 0 := by
  have had : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  rw [PowerSeries.coeff_mul, had, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem coeff_hannaYB_one (r : ℤ) (k : ℕ) :
    (hannaYB r).coeff (k + 1) = colSeries r (k + 1) := by
  rw [hannaYB_eq_X_mul, PowerSeries.coeff_succ_X_mul, hannaYBShift, PowerSeries.coeff_mk]

private theorem coeff_hannaYB_sq_two (r : ℤ) :
    ((hannaYB r) ^ 2).coeff 2 = colSeries r 1 ^ 2 := by
  rw [hannaYB_eq_X_mul, mul_pow, show (2 : ℕ) = 0 + 2 from rfl, PowerSeries.coeff_X_pow_mul,
    sq (hannaYBShift r), coeff_ps_mul_0, hannaYBShift, PowerSeries.coeff_mk, sq]

private theorem coeff_hannaYB_sq_three (r : ℤ) :
    ((hannaYB r) ^ 2).coeff 3 = 2 * colSeries r 1 * colSeries r 2 := by
  rw [hannaYB_eq_X_mul, mul_pow, show (3 : ℕ) = 1 + 2 from rfl, PowerSeries.coeff_X_pow_mul,
    sq (hannaYBShift r), coeff_ps_mul_1, hannaYBShift, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  ring

private theorem coeff_hannaYB_sq_four (r : ℤ) :
    ((hannaYB r) ^ 2).coeff 4 = 2 * colSeries r 1 * colSeries r 3 + colSeries r 2 ^ 2 := by
  rw [hannaYB_eq_X_mul, mul_pow, show (4 : ℕ) = 2 + 2 from rfl, PowerSeries.coeff_X_pow_mul,
    sq (hannaYBShift r), coeff_ps_mul_2, hannaYBShift]
  simp only [PowerSeries.coeff_mk]
  ring

private theorem coeff_hannaYB_cube_three (r : ℤ) :
    ((hannaYB r) ^ 3).coeff 3 = colSeries r 1 ^ 3 := by
  rw [hannaYB_eq_X_mul, mul_pow, show (3 : ℕ) = 0 + 3 from rfl, PowerSeries.coeff_X_pow_mul,
    pow_succ (hannaYBShift r) 2, coeff_ps_mul_0, sq (hannaYBShift r), coeff_ps_mul_0,
    hannaYBShift, PowerSeries.coeff_mk]
  ring

private theorem coeff_hannaYB_cube_four (r : ℤ) :
    ((hannaYB r) ^ 3).coeff 4 = 3 * colSeries r 1 ^ 2 * colSeries r 2 := by
  rw [hannaYB_eq_X_mul, mul_pow, show (4 : ℕ) = 1 + 3 from rfl, PowerSeries.coeff_X_pow_mul,
    pow_succ (hannaYBShift r) 2, coeff_ps_mul_1, sq (hannaYBShift r), coeff_ps_mul_0,
    coeff_ps_mul_1, hannaYBShift, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  ring

private theorem coeff_hannaYB_pow4_four (r : ℤ) :
    ((hannaYB r) ^ 4).coeff 4 = colSeries r 1 ^ 4 := by
  rw [hannaYB_eq_X_mul, mul_pow, show (4 : ℕ) = 0 + 4 from rfl, PowerSeries.coeff_X_pow_mul,
    pow_succ (hannaYBShift r) 3, coeff_ps_mul_0, pow_succ (hannaYBShift r) 2, coeff_ps_mul_0,
    sq (hannaYBShift r), coeff_ps_mul_0, hannaYBShift, PowerSeries.coeff_mk]
  ring

/-- Strict monotonicity of the triangular numbers `m ↦ m * (m + 1) / 2` on `ℕ`. -/
theorem triNat_strictMono : StrictMono (fun m : ℕ => m * (m + 1) / 2) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have h1 := two_mul_natCast_triExp (m : ℤ)
  have h2 := two_mul_natCast_triExp ((m + 1 : ℕ) : ℤ)
  rw [triExp_natCast] at h1 h2
  have hstep : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) =
      (m : ℤ) * ((m : ℤ) + 1) + 2 * ((m : ℤ) + 1) := by push_cast; ring
  omega

theorem triNat_injective : Function.Injective (fun m : ℕ => m * (m + 1) / 2) :=
  triNat_strictMono.injective

open Classical in
/-- Auxiliary Jacobi-sum series `S₁(X) = ∑_{m ≥ 0} (-1)^m (2m + 1) X^(m * (m + 1) / 2)`.
Downstream modules identify `hannaS1` with `PowerSeries.jacobiCubeSeries ℤ` via `hasSum_hannaS1`. -/
noncomputable def hannaS1 : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if h : ∃ m : ℕ, m * (m + 1) / 2 = n then
      (-1 : ℤ) ^ h.choose * (2 * (h.choose : ℤ) + 1)
    else 0

@[simp]
theorem coeff_hannaS1_tri (m : ℕ) :
    hannaS1.coeff (m * (m + 1) / 2) = (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) := by
  classical
  have hex : ∃ k : ℕ, k * (k + 1) / 2 = m * (m + 1) / 2 := ⟨m, rfl⟩
  have hch : hex.choose = m := triNat_injective hex.choose_spec
  simp [hannaS1, hex, hch]

theorem coeff_hannaS1_of_forall_ne {n : ℕ} (hn : ∀ m : ℕ, m * (m + 1) / 2 ≠ n) :
    hannaS1.coeff n = 0 := by
  classical
  simp [hannaS1, hn]

@[simp]
theorem constantCoeff_hannaS1 : hannaS1.constantCoeff = 1 := by
  have h := coeff_hannaS1_tri 0
  norm_num at h
  exact h

/-- Unconditional `HasSum` presentation of `hannaS1` matching `Challenge.jacobi_cube_identity`. -/
theorem hasSum_hannaS1 :
    HasSum
      (fun m : ℕ =>
        ((-1 : PowerSeries ℤ) ^ m) * ((2 * m + 1 : ℕ) : PowerSeries ℤ) *
          PowerSeries.X ^ (m * (m + 1) / 2))
      hannaS1 := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro s
  rw [← PowerSeries.coeff_def (n := s ()) rfl]
  have hterm : ∀ m : ℕ,
      (((-1 : PowerSeries ℤ) ^ m) * ((2 * m + 1 : ℕ) : PowerSeries ℤ) *
        PowerSeries.X ^ (m * (m + 1) / 2)).coeff (s ()) =
        if m * (m + 1) / 2 = s () then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0 := by
    intro m
    have hC : ((-1 : PowerSeries ℤ) ^ m) * ((2 * m + 1 : ℕ) : PowerSeries ℤ) =
        PowerSeries.C ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) := by
      push_cast; simp
    rw [hC, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2 <;> [rfl; omega; omega; rfl]
  simp_rw [hterm]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = s ()
  · rcases hex with ⟨m₀, hm₀⟩
    rw [← hm₀, coeff_hannaS1_tri]
    let g : ℕ → ℤ := fun m =>
      if m * (m + 1) / 2 = m₀ * (m₀ + 1) / 2 then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0
    have hg0 : (-1 : ℤ) ^ m₀ * (2 * (m₀ : ℤ) + 1) = g m₀ := by simp [g]
    rw [hg0]
    exact hasSum_single m₀ fun m hm =>
      ite_eq_right_iff.mpr fun heq => (hm (triNat_injective heq)).elim
  · have hex' : ∀ m : ℕ, m * (m + 1) / 2 ≠ s () := fun m hm => hex ⟨m, hm⟩
    rw [coeff_hannaS1_of_forall_ne hex']
    have hfun : (fun m : ℕ => if m * (m + 1) / 2 = s () then
        (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0) = fun _ => 0 := by
      ext m
      exact ite_eq_right_iff.mpr fun heq => (hex' m heq).elim
    rw [hfun]
    exact hasSum_zero

theorem coeff_X_mul_derivative {R : Type*} [CommSemiring R] (f : PowerSeries R) (n : ℕ) :
    (PowerSeries.X * PowerSeries.derivative f).coeff n = (n : R) * f.coeff n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]
    push_cast
    rfl

private theorem coeff_mul_congr_le {P Q : PowerSeries ℤ} (F : PowerSeries ℤ) {n : ℕ}
    (hPQ : ∀ i ≤ n, P.coeff i = Q.coeff i) :
    (P * F).coeff n = (Q * F).coeff n := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hle : p.1 ≤ n := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  rw [hPQ p.1 hle]

private theorem sum_range_tri_mul_eq (F : PowerSeries ℤ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      (((-1 : PowerSeries ℤ) ^ m * (2 * (m : PowerSeries ℤ) + 1) *
        PowerSeries.X ^ (m * (m + 1) / 2) * F).coeff n) =
      (hannaS1 * F).coeff n := by
  rw [← map_sum, ← Finset.sum_mul]
  refine coeff_mul_congr_le F fun i hi => ?_
  rw [map_sum]
  have hterm : ∀ m : ℕ,
      ((-1 : PowerSeries ℤ) ^ m * (2 * (m : PowerSeries ℤ) + 1) *
        PowerSeries.X ^ (m * (m + 1) / 2)).coeff i =
        if m * (m + 1) / 2 = i then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0 := by
    intro m
    have hC : (-1 : PowerSeries ℤ) ^ m * (2 * (m : PowerSeries ℤ) + 1) =
        PowerSeries.C ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) := by simp
    rw [hC, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2 <;> [rfl; omega; omega; rfl]
  simp_rw [hterm]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = i
  · rcases hex with ⟨m₀, rfl⟩
    rw [coeff_hannaS1_tri, Finset.sum_eq_single m₀]
    · simp
    · intro m _ hm
      exact ite_eq_right_iff.mpr fun heq => (hm (triNat_injective heq)).elim
    · intro hm₀
      exfalso; apply hm₀
      rw [Finset.mem_range]
      have hle := le_triExp_natCast m₀
      rw [triExp_natCast] at hle; omega
  · have hex' : ∀ m : ℕ, m * (m + 1) / 2 ≠ i := fun m hm => hex ⟨m, hm⟩
    rw [coeff_hannaS1_of_forall_ne hex']
    exact Finset.sum_eq_zero fun m _ => ite_eq_right_iff.mpr fun heq => (hex' m heq).elim

private theorem sum_range_tri_deriv_mul_eq (F : PowerSeries ℤ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      (((-1 : PowerSeries ℤ) ^ m * (2 * (m : PowerSeries ℤ) + 1) *
        ((m * (m + 1) / 2 : ℕ) : PowerSeries ℤ) *
        PowerSeries.X ^ (m * (m + 1) / 2) * F).coeff n) =
      (PowerSeries.X * PowerSeries.derivative hannaS1 * F).coeff n := by
  rw [← map_sum, ← Finset.sum_mul]
  refine coeff_mul_congr_le F fun i hi => ?_
  rw [map_sum, coeff_X_mul_derivative]
  have hterm : ∀ m : ℕ,
      ((-1 : PowerSeries ℤ) ^ m * (2 * (m : PowerSeries ℤ) + 1) *
        ((m * (m + 1) / 2 : ℕ) : PowerSeries ℤ) *
        PowerSeries.X ^ (m * (m + 1) / 2)).coeff i =
        if m * (m + 1) / 2 = i then
          (i : ℤ) * ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) else 0 := by
    intro m
    set t : ℕ := m * (m + 1) / 2
    have hC : (-1 : PowerSeries ℤ) ^ m * (2 * (m : PowerSeries ℤ) + 1) *
        (t : PowerSeries ℤ) =
        PowerSeries.C ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) * (t : ℤ)) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, map_natCast]
    rw [hC, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · subst h1; ring
    · omega
    · omega
    · rfl
  simp_rw [hterm]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = i
  · rcases hex with ⟨m₀, rfl⟩
    rw [coeff_hannaS1_tri, Finset.sum_eq_single m₀]
    · simp
    · intro m _ hm
      exact ite_eq_right_iff.mpr fun heq => (hm (triNat_injective heq)).elim
    · intro hm₀
      exfalso; apply hm₀
      rw [Finset.mem_range]
      have hle := le_triExp_natCast m₀
      rw [triExp_natCast] at hle; omega
  · have hex' : ∀ m : ℕ, m * (m + 1) / 2 ≠ i := fun m hm => hex ⟨m, hm⟩
    rw [coeff_hannaS1_of_forall_ne hex', mul_zero]
    exact Finset.sum_eq_zero fun m _ => ite_eq_right_iff.mpr fun heq => (hex' m heq).elim

/-- Universal `[y^1]` column equation (`r ∈ ℤ`): `S₁(X) * colSeries r 1 = X`. -/
theorem hannaS1_mul_colSeries_one (r : ℤ) :
    hannaS1 * colSeries r 1 = PowerSeries.X := by
  ext n
  rw [← sum_range_tri_mul_eq (colSeries r 1) n]
  have hrel := hannaY_paired_sum_coeff r 1 n
  have hrhs : ((PowerSeries.X *
      (PowerSeries.C PowerSeries.X * (hannaYUnit r ^ r).val)).coeff 1).coeff n =
      (PowerSeries.X : PowerSeries ℤ).coeff n := by
    congr 1
    rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      coeff_hannaYUnit_zpow r r 0, Finset.sum_range_one, zbinom_zero_right,
      Int.cast_one, pow_zero, PowerSeries.coeff_zero_one, mul_one, mul_one]
  rw [hrhs] at hrel
  rw [← hrel]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [coeff_hannaYUnit_zpow r (m : ℤ) 1, coeff_hannaYUnit_zpow r (-1 - (m : ℤ)) 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    PowerSeries.coeff_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add,
    coeff_hannaYB_one r 0]
  have hp1 : (zbinom (m : ℤ) 1 : PowerSeries ℤ) - (zbinom (-1 - (m : ℤ)) 1 : PowerSeries ℤ) =
      2 * (m : PowerSeries ℤ) + 1 := by
    rw [← Int.cast_sub, zbinom_pair_one]; push_cast; rfl
  calc (-1 : PowerSeries ℤ) ^ m * (2 * ↑m + 1) * PowerSeries.X ^ (m * (m + 1) / 2) * colSeries r 1
      = (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
          (((zbinom (m : ℤ) 1 : PowerSeries ℤ) -
            (zbinom (-1 - (m : ℤ)) 1 : PowerSeries ℤ)) * colSeries r 1) := by
        rw [hp1]; ring
    _ = _ := by ring

/-- Universal `[y^2]` column equation (`r ∈ ℤ`): `S₁(X) * (A₂ - A₁²) = r * X * A₁`. -/
theorem hannaS1_mul_colSeries_two_sub_sq (r : ℤ) :
    hannaS1 * (colSeries r 2 - colSeries r 1 ^ 2) =
      (r : PowerSeries ℤ) * PowerSeries.X * colSeries r 1 := by
  ext n
  rw [← sum_range_tri_mul_eq (colSeries r 2 - colSeries r 1 ^ 2) n]
  have hrel := hannaY_paired_sum_coeff r 2 n
  have hrhs : ((PowerSeries.X *
      (PowerSeries.C PowerSeries.X * (hannaYUnit r ^ r).val)).coeff 2).coeff n =
      ((r : PowerSeries ℤ) * PowerSeries.X * colSeries r 1).coeff n := by
    congr 1
    rw [show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      coeff_hannaYUnit_zpow r r 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      PowerSeries.coeff_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add,
      coeff_hannaYB_one r 0, zbinom_one]
    ring
  rw [hrhs] at hrel
  rw [← hrel]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [coeff_hannaYUnit_zpow r (m : ℤ) 2, coeff_hannaYUnit_zpow r (-1 - (m : ℤ)) 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    PowerSeries.coeff_one, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add,
    coeff_hannaYB_one r 1, coeff_hannaYB_sq_two r]
  have hp1 : (zbinom (m : ℤ) 1 : PowerSeries ℤ) - (zbinom (-1 - (m : ℤ)) 1 : PowerSeries ℤ) =
      2 * (m : PowerSeries ℤ) + 1 := by
    rw [← Int.cast_sub, zbinom_pair_one]; push_cast; rfl
  have hp2 : (zbinom (m : ℤ) 2 : PowerSeries ℤ) - (zbinom (-1 - (m : ℤ)) 2 : PowerSeries ℤ) =
      -(2 * (m : PowerSeries ℤ) + 1) := by
    rw [← Int.cast_sub, zbinom_pair_two]; push_cast; rfl
  calc (-1 : PowerSeries ℤ) ^ m * (2 * ↑m + 1) * PowerSeries.X ^ (m * (m + 1) / 2) *
        (colSeries r 2 - colSeries r 1 ^ 2)
      = (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
          (((zbinom (m : ℤ) 1 : PowerSeries ℤ) -
              (zbinom (-1 - (m : ℤ)) 1 : PowerSeries ℤ)) * colSeries r 2 +
            ((zbinom (m : ℤ) 2 : PowerSeries ℤ) -
              (zbinom (-1 - (m : ℤ)) 2 : PowerSeries ℤ)) * colSeries r 1 ^ 2) := by
        rw [hp1, hp2]; ring
    _ = _ := by ring

/-- Exact closed relation for Column `2` across all `r ∈ ℤ`: `colSeries r 2 = (r + 1) * colSeries r 1 ^ 2`. -/
theorem colSeries_two (r : ℤ) :
    colSeries r 2 = (r + 1 : PowerSeries ℤ) * colSeries r 1 ^ 2 := by
  have h1 := hannaS1_mul_colSeries_one r
  have h2 := hannaS1_mul_colSeries_two_sub_sq r
  have hzero : hannaS1 * (colSeries r 2 - (r + 1 : PowerSeries ℤ) * colSeries r 1 ^ 2) = 0 := by
    calc hannaS1 * (colSeries r 2 - (r + 1 : PowerSeries ℤ) * colSeries r 1 ^ 2)
        = hannaS1 * (colSeries r 2 - colSeries r 1 ^ 2) -
            (r : PowerSeries ℤ) * (hannaS1 * colSeries r 1) * colSeries r 1 := by ring
      _ = (r : PowerSeries ℤ) * PowerSeries.X * colSeries r 1 -
            (r : PowerSeries ℤ) * PowerSeries.X * colSeries r 1 := by rw [h2, h1]
      _ = 0 := by ring
  have hinv := PowerSeries.invOfUnit_mul hannaS1 1 (by simp)
  have hcancel : colSeries r 2 - (r + 1 : PowerSeries ℤ) * colSeries r 1 ^ 2 = 0 := by
    calc colSeries r 2 - (r + 1 : PowerSeries ℤ) * colSeries r 1 ^ 2
        = (PowerSeries.invOfUnit hannaS1 1 * hannaS1) *
            (colSeries r 2 - (r + 1 : PowerSeries ℤ) * colSeries r 1 ^ 2) := by
              rw [hinv, one_mul]
      _ = PowerSeries.invOfUnit hannaS1 1 *
            (hannaS1 * (colSeries r 2 - (r + 1 : PowerSeries ℤ) * colSeries r 1 ^ 2)) := by ring
      _ = 0 := by rw [hzero, mul_zero]
  exact sub_eq_zero.mp hcancel

@[simp]
theorem colSeries_zero_two : colSeries 0 2 = colSeries 0 1 ^ 2 := by
  simpa using colSeries_two 0

/-- Exact `[y^3]` identity for OEIS A355350 (`r = 0`):
`3 * S₁(X) * (A₃ - A₁³) = -(X * S₁'(X)) * A₁³`. -/
theorem three_mul_hannaS1_mul_colSeries_three :
    (3 : PowerSeries ℤ) * hannaS1 * (colSeries 0 3 - colSeries 0 1 ^ 3) =
      -(PowerSeries.X * PowerSeries.derivative hannaS1) * colSeries 0 1 ^ 3 := by
  ext n
  have hrel := congrArg (3 * ·) (hannaY_paired_sum_coeff 0 3 n)
  have hrhs0 : ((PowerSeries.X *
      (PowerSeries.C PowerSeries.X * (hannaYUnit 0 ^ (0 : ℤ)).val)).coeff 3).coeff n = 0 := by
    rw [zpow_zero, Units.val_one, mul_one,
      show (3 : ℕ) = 2 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_of_ne_zero (by decide : (2 : ℕ) ≠ 0), map_zero]
  rw [hrhs0, mul_zero, Finset.mul_sum] at hrel
  have hsum_eq : ∑ m ∈ Finset.range (n + 1),
      3 * (((-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
        ((hannaYUnit 0 ^ (m : ℤ)).val.coeff 3 -
          (hannaYUnit 0 ^ (-1 - (m : ℤ))).val.coeff 3)).coeff n) =
      ((3 : PowerSeries ℤ) * hannaS1 * (colSeries 0 3 - colSeries 0 1 ^ 3) +
        (PowerSeries.X * PowerSeries.derivative hannaS1) * colSeries 0 1 ^ 3).coeff n := by
    rw [map_add, show (3 : PowerSeries ℤ) * hannaS1 * (colSeries 0 3 - colSeries 0 1 ^ 3) =
        hannaS1 * ((3 : PowerSeries ℤ) * (colSeries 0 3 - colSeries 0 1 ^ 3)) by ring,
      ← sum_range_tri_mul_eq _ n, ← sum_range_tri_deriv_mul_eq _ n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← PowerSeries.coeff_ofNat_mul, ← map_add]
    congr 1
    rw [coeff_hannaYUnit_zpow 0 (m : ℤ) 3, coeff_hannaYUnit_zpow 0 (-1 - (m : ℤ)) 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      PowerSeries.coeff_one, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add,
      coeff_hannaYB_one 0 2, coeff_hannaYB_sq_three 0, coeff_hannaYB_cube_three 0,
      colSeries_zero_two]
    have hp1 : (zbinom (m : ℤ) 1 : PowerSeries ℤ) - (zbinom (-1 - (m : ℤ)) 1 : PowerSeries ℤ) =
        2 * (m : PowerSeries ℤ) + 1 := by
      rw [← Int.cast_sub, zbinom_pair_one]; push_cast; rfl
    have hp2 : (zbinom (m : ℤ) 2 : PowerSeries ℤ) - (zbinom (-1 - (m : ℤ)) 2 : PowerSeries ℤ) =
        -(2 * (m : PowerSeries ℤ) + 1) := by
      rw [← Int.cast_sub, zbinom_pair_two]; push_cast; rfl
    have hp3 : (3 : PowerSeries ℤ) *
        ((zbinom (m : ℤ) 3 : PowerSeries ℤ) - (zbinom (-1 - (m : ℤ)) 3 : PowerSeries ℤ)) =
        (2 * (m : PowerSeries ℤ) + 1) * (((m * (m + 1) / 2 : ℕ) : PowerSeries ℤ) + 3) := by
      have h3 := congrArg (Int.cast (R := PowerSeries ℤ)) (three_mul_zbinom_pair_three m)
      push_cast at h3
      exact h3
    calc (3 : PowerSeries ℤ) * ((-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
          ((↑(zbinom (m : ℤ) 1) * colSeries 0 3 +
              ↑(zbinom (m : ℤ) 2) * (2 * colSeries 0 1 * colSeries 0 1 ^ 2) +
              ↑(zbinom (m : ℤ) 3) * colSeries 0 1 ^ 3) -
            (↑(zbinom (-1 - (m : ℤ)) 1) * colSeries 0 3 +
              ↑(zbinom (-1 - (m : ℤ)) 2) * (2 * colSeries 0 1 * colSeries 0 1 ^ 2) +
              ↑(zbinom (-1 - (m : ℤ)) 3) * colSeries 0 1 ^ 3)))
        = (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
            (3 * ((zbinom (m : ℤ) 1 : PowerSeries ℤ) -
                (zbinom (-1 - (m : ℤ)) 1 : PowerSeries ℤ)) * colSeries 0 3 +
              6 * ((zbinom (m : ℤ) 2 : PowerSeries ℤ) -
                (zbinom (-1 - (m : ℤ)) 2 : PowerSeries ℤ)) * colSeries 0 1 ^ 3 +
              ((3 : PowerSeries ℤ) *
                ((zbinom (m : ℤ) 3 : PowerSeries ℤ) -
                  (zbinom (-1 - (m : ℤ)) 3 : PowerSeries ℤ))) *
                colSeries 0 1 ^ 3) := by ring
      _ = _ := by rw [hp1, hp2, hp3]; ring
  rw [hsum_eq, map_add] at hrel
  rw [neg_mul, map_neg]
  omega

/-- Exact `[y^4]` identity for OEIS A355350 (`r = 0`):
`S₁(X) * (A₄ - A₁⁴) = -(X * S₁'(X)) * A₁⁴`. -/
theorem hannaS1_mul_colSeries_four :
    hannaS1 * (colSeries 0 4 - colSeries 0 1 ^ 4) =
      -(PowerSeries.X * PowerSeries.derivative hannaS1) * colSeries 0 1 ^ 4 := by
  suffices h3 : (3 : PowerSeries ℤ) *
      (hannaS1 * (colSeries 0 4 - colSeries 0 1 ^ 4) +
        (PowerSeries.X * PowerSeries.derivative hannaS1) * colSeries 0 1 ^ 4) = 0 by
    ext n
    have hn := congrArg (PowerSeries.coeff n) h3
    rw [PowerSeries.coeff_ofNat_mul, map_add, map_zero] at hn
    rw [neg_mul, map_neg]
    omega
  have h3_col3 := three_mul_hannaS1_mul_colSeries_three
  have hsum4 : (3 : PowerSeries ℤ) * hannaS1 *
      (colSeries 0 4 - 2 * colSeries 0 1 * colSeries 0 3 - colSeries 0 1 ^ 4) +
      ((6 : PowerSeries ℤ) * hannaS1 +
        (PowerSeries.X * PowerSeries.derivative hannaS1)) * colSeries 0 1 ^ 4 = 0 := by
    ext n
    rw [map_zero]
    have hrel := congrArg (3 * ·) (hannaY_paired_sum_coeff 0 4 n)
    have hrhs0 : ((PowerSeries.X *
        (PowerSeries.C PowerSeries.X * (hannaYUnit 0 ^ (0 : ℤ)).val)).coeff 4).coeff n = 0 := by
      rw [zpow_zero, Units.val_one, mul_one,
        show (4 : ℕ) = 3 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_of_ne_zero (by decide : (3 : ℕ) ≠ 0), map_zero]
    rw [hrhs0, mul_zero, Finset.mul_sum] at hrel
    refine Eq.trans ?_ hrel
    have hsplit_lhs :
        (3 : PowerSeries ℤ) * hannaS1 *
            (colSeries 0 4 - 2 * colSeries 0 1 * colSeries 0 3 - colSeries 0 1 ^ 4) +
          ((6 : PowerSeries ℤ) * hannaS1 +
            (PowerSeries.X * PowerSeries.derivative hannaS1)) * colSeries 0 1 ^ 4 =
        hannaS1 * ((3 : PowerSeries ℤ) *
            (colSeries 0 4 - 2 * colSeries 0 1 * colSeries 0 3 + colSeries 0 1 ^ 4)) +
          (PowerSeries.X * PowerSeries.derivative hannaS1) * colSeries 0 1 ^ 4 := by ring
    rw [hsplit_lhs, map_add, ← sum_range_tri_mul_eq _ n, ← sum_range_tri_deriv_mul_eq _ n,
      ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun m _ => ?_).symm
    rw [← PowerSeries.coeff_ofNat_mul, ← map_add]
    congr 1
    rw [coeff_hannaYUnit_zpow 0 (m : ℤ) 4, coeff_hannaYUnit_zpow 0 (-1 - (m : ℤ)) 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      PowerSeries.coeff_one, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add,
      coeff_hannaYB_one 0 3, coeff_hannaYB_sq_four 0, coeff_hannaYB_cube_four 0,
      coeff_hannaYB_pow4_four 0, colSeries_zero_two]
    have hp1 : (zbinom (m : ℤ) 1 : PowerSeries ℤ) - (zbinom (-1 - (m : ℤ)) 1 : PowerSeries ℤ) =
        2 * (m : PowerSeries ℤ) + 1 := by
      rw [← Int.cast_sub, zbinom_pair_one]; push_cast; rfl
    have hp2 : (zbinom (m : ℤ) 2 : PowerSeries ℤ) - (zbinom (-1 - (m : ℤ)) 2 : PowerSeries ℤ) =
        -(2 * (m : PowerSeries ℤ) + 1) := by
      rw [← Int.cast_sub, zbinom_pair_two]; push_cast; rfl
    have hp3 : (3 : PowerSeries ℤ) *
        ((zbinom (m : ℤ) 3 : PowerSeries ℤ) - (zbinom (-1 - (m : ℤ)) 3 : PowerSeries ℤ)) =
        (2 * (m : PowerSeries ℤ) + 1) * (((m * (m + 1) / 2 : ℕ) : PowerSeries ℤ) + 3) := by
      have h3 := congrArg (Int.cast (R := PowerSeries ℤ)) (three_mul_zbinom_pair_three m)
      push_cast at h3; exact h3
    have hp4 : (3 : PowerSeries ℤ) *
        ((zbinom (m : ℤ) 4 : PowerSeries ℤ) - (zbinom (-1 - (m : ℤ)) 4 : PowerSeries ℤ)) =
        -(2 * (m : PowerSeries ℤ) + 1) *
          (2 * ((m * (m + 1) / 2 : ℕ) : PowerSeries ℤ) + 3) := by
      have h4 := congrArg (Int.cast (R := PowerSeries ℤ)) (three_mul_zbinom_pair_four m)
      push_cast at h4; exact h4
    calc (3 : PowerSeries ℤ) * ((-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
          ((↑(zbinom (m : ℤ) 1) * colSeries 0 4 +
              ↑(zbinom (m : ℤ) 2) * (2 * colSeries 0 1 * colSeries 0 3 + (colSeries 0 1 ^ 2) ^ 2) +
              ↑(zbinom (m : ℤ) 3) * (3 * colSeries 0 1 ^ 2 * colSeries 0 1 ^ 2) +
              ↑(zbinom (m : ℤ) 4) * colSeries 0 1 ^ 4) -
            (↑(zbinom (-1 - (m : ℤ)) 1) * colSeries 0 4 +
              ↑(zbinom (-1 - (m : ℤ)) 2) *
                (2 * colSeries 0 1 * colSeries 0 3 + (colSeries 0 1 ^ 2) ^ 2) +
              ↑(zbinom (-1 - (m : ℤ)) 3) * (3 * colSeries 0 1 ^ 2 * colSeries 0 1 ^ 2) +
              ↑(zbinom (-1 - (m : ℤ)) 4) * colSeries 0 1 ^ 4)))
        = (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2) *
            (3 * ((zbinom (m : ℤ) 1 : PowerSeries ℤ) -
                (zbinom (-1 - (m : ℤ)) 1 : PowerSeries ℤ)) * colSeries 0 4 +
              3 * ((zbinom (m : ℤ) 2 : PowerSeries ℤ) -
                (zbinom (-1 - (m : ℤ)) 2 : PowerSeries ℤ)) *
                (2 * colSeries 0 1 * colSeries 0 3 + colSeries 0 1 ^ 4) +
              3 * ((3 : PowerSeries ℤ) *
                ((zbinom (m : ℤ) 3 : PowerSeries ℤ) -
                  (zbinom (-1 - (m : ℤ)) 3 : PowerSeries ℤ))) * colSeries 0 1 ^ 4 +
              ((3 : PowerSeries ℤ) *
                ((zbinom (m : ℤ) 4 : PowerSeries ℤ) -
                  (zbinom (-1 - (m : ℤ)) 4 : PowerSeries ℤ))) *
                colSeries 0 1 ^ 4) := by ring
      _ = _ := by rw [hp1, hp2, hp3, hp4]; ring
  calc (3 : PowerSeries ℤ) *
        (hannaS1 * (colSeries 0 4 - colSeries 0 1 ^ 4) +
          (PowerSeries.X * PowerSeries.derivative hannaS1) * colSeries 0 1 ^ 4)
      = ((3 : PowerSeries ℤ) * hannaS1 *
            (colSeries 0 4 - 2 * colSeries 0 1 * colSeries 0 3 - colSeries 0 1 ^ 4) +
          ((6 : PowerSeries ℤ) * hannaS1 +
            (PowerSeries.X * PowerSeries.derivative hannaS1)) * colSeries 0 1 ^ 4) +
          2 * colSeries 0 1 *
            ((3 : PowerSeries ℤ) * hannaS1 * (colSeries 0 3 - colSeries 0 1 ^ 3)) +
          2 * ((PowerSeries.X * PowerSeries.derivative hannaS1) * colSeries 0 1 ^ 4) := by ring
    _ = 0 + 2 * colSeries 0 1 *
          (-(PowerSeries.X * PowerSeries.derivative hannaS1) * colSeries 0 1 ^ 3) +
          2 * ((PowerSeries.X * PowerSeries.derivative hannaS1) * colSeries 0 1 ^ 4) := by
        rw [hsum4, h3_col3]
    _ = 0 := by ring

theorem zbinom_eq_intChoose (m : ℤ) (k : ℕ) : zbinom m k = intChoose m k := by
  cases m <;> rfl

private theorem coeff_ps_mul_3_gen {R : Type*} [CommRing R] (f g : PowerSeries R) :
    (f * g).coeff 3 =
      f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 +
        f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 := by
  have had : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [PowerSeries.coeff_mul, had, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem coeff_hannaYB_sq_five (r : ℤ) :
    ((hannaYB r) ^ 2).coeff 5 =
      2 * colSeries r 1 * colSeries r 4 + 2 * colSeries r 2 * colSeries r 3 := by
  rw [hannaYB_eq_X_mul, mul_pow, show (5 : ℕ) = 3 + 2 from rfl, PowerSeries.coeff_X_pow_mul,
    sq (hannaYBShift r), coeff_ps_mul_3_gen, hannaYBShift]
  simp only [PowerSeries.coeff_mk]
  ring

private theorem coeff_hannaYB_cube_five (r : ℤ) :
    ((hannaYB r) ^ 3).coeff 5 =
      3 * colSeries r 1 ^ 2 * colSeries r 3 + 3 * colSeries r 1 * colSeries r 2 ^ 2 := by
  rw [hannaYB_eq_X_mul, mul_pow, show (5 : ℕ) = 2 + 3 from rfl, PowerSeries.coeff_X_pow_mul,
    pow_succ (hannaYBShift r) 2, coeff_ps_mul_2, sq (hannaYBShift r), coeff_ps_mul_0,
    coeff_ps_mul_1, coeff_ps_mul_2, hannaYBShift]
  simp only [PowerSeries.coeff_mk]
  ring

private theorem coeff_hannaYB_pow4_five (r : ℤ) :
    ((hannaYB r) ^ 4).coeff 5 = 4 * colSeries r 1 ^ 3 * colSeries r 2 := by
  rw [hannaYB_eq_X_mul, mul_pow, show (5 : ℕ) = 1 + 4 from rfl, PowerSeries.coeff_X_pow_mul,
    pow_succ (hannaYBShift r) 3, coeff_ps_mul_1, pow_succ (hannaYBShift r) 2, coeff_ps_mul_0,
    coeff_ps_mul_1, sq (hannaYBShift r), coeff_ps_mul_0, coeff_ps_mul_1, hannaYBShift]
  simp only [PowerSeries.coeff_mk]
  ring

private theorem coeff_hannaYB_pow5_five (r : ℤ) :
    ((hannaYB r) ^ 5).coeff 5 = colSeries r 1 ^ 5 := by
  rw [hannaYB_eq_X_mul, mul_pow, show (5 : ℕ) = 0 + 5 from rfl, PowerSeries.coeff_X_pow_mul,
    pow_succ (hannaYBShift r) 4, coeff_ps_mul_0, pow_succ (hannaYBShift r) 3, coeff_ps_mul_0,
    pow_succ (hannaYBShift r) 2, coeff_ps_mul_0, sq (hannaYBShift r), coeff_ps_mul_0,
    hannaYBShift]
  simp only [PowerSeries.coeff_mk]
  ring

private theorem coeff_pairedBinomTerm_gt {k m i : ℕ} (hi : i < m * (m + 1) / 2) :
    (pairedBinomTerm k m).coeff i = 0 := by
  unfold pairedBinomTerm
  have hC :
      ((-1 : PowerSeries ℤ) ^ m) *
        ((intChoose (m : ℤ) k - intChoose (-1 - (m : ℤ)) k : ℤ) : PowerSeries ℤ) =
        PowerSeries.C ((-1 : ℤ) ^ m * (intChoose (m : ℤ) k - intChoose (-1 - (m : ℤ)) k)) := by
    simp
  rw [hC, PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff]
  intro heq
  omega

private theorem sum_range_pairedBinom_mul_eq (k : ℕ) (F : PowerSeries ℤ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      ((((-1 : PowerSeries ℤ) ^ m) *
        ((zbinom (m : ℤ) k - zbinom (-1 - (m : ℤ)) k : ℤ) : PowerSeries ℤ) *
        PowerSeries.X ^ (m * (m + 1) / 2) * F).coeff n) =
      (pairedBinomSeries k * F).coeff n := by
  have hterm_eq : ∀ m : ℕ,
      ((-1 : PowerSeries ℤ) ^ m) *
        ((zbinom (m : ℤ) k - zbinom (-1 - (m : ℤ)) k : ℤ) : PowerSeries ℤ) *
        PowerSeries.X ^ (m * (m + 1) / 2) = pairedBinomTerm k m := by
    intro m
    unfold pairedBinomTerm
    rw [zbinom_eq_intChoose, zbinom_eq_intChoose]
  simp_rw [hterm_eq, ← map_sum, ← Finset.sum_mul]
  refine coeff_mul_congr_le F fun i hi => ?_
  rw [map_sum, pairedBinomSeries, PowerSeries.coeff_mk,
    ← Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ n + 1)]
  have htail : ∑ m ∈ Finset.Ico (i + 1) (n + 1), (pairedBinomTerm k m).coeff i = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmi : i + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hle := le_triExp_natCast m
    rw [triExp_natCast] at hle
    exact coeff_pairedBinomTerm_gt (by omega)
  rw [htail, add_zero]

/-- Exact `[y^5]` bivariate-to-column relation for OEIS A355350 (`r = 0`). -/
theorem pairedBinomSeries_sum_colSeries_five :
    pairedBinomSeries 1 * colSeries 0 5 +
      pairedBinomSeries 2 *
        (2 * colSeries 0 1 * colSeries 0 4 + 2 * colSeries 0 2 * colSeries 0 3) +
      pairedBinomSeries 3 *
        (3 * colSeries 0 1 ^ 2 * colSeries 0 3 + 3 * colSeries 0 1 * colSeries 0 2 ^ 2) +
      pairedBinomSeries 4 * (4 * colSeries 0 1 ^ 3 * colSeries 0 2) +
      pairedBinomSeries 5 * colSeries 0 1 ^ 5 = 0 := by
  ext n
  rw [map_zero]
  have hrel := hannaY_paired_sum_coeff 0 5 n
  have hrhs0 : ((PowerSeries.X *
      (PowerSeries.C PowerSeries.X * (hannaYUnit 0 ^ (0 : ℤ)).val)).coeff 5).coeff n = 0 := by
    rw [zpow_zero, Units.val_one, mul_one,
      show (5 : ℕ) = 4 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_of_ne_zero (by decide : (4 : ℕ) ≠ 0), map_zero]
  rw [hrhs0] at hrel
  refine Eq.trans ?_ hrel
  rw [map_add, map_add, map_add, map_add,
    ← sum_range_pairedBinom_mul_eq 1 _ n,
    ← sum_range_pairedBinom_mul_eq 2 _ n,
    ← sum_range_pairedBinom_mul_eq 3 _ n,
    ← sum_range_pairedBinom_mul_eq 4 _ n,
    ← sum_range_pairedBinom_mul_eq 5 _ n,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_add, ← map_add, ← map_add, ← map_add]
  congr 1
  rw [coeff_hannaYUnit_zpow 0 (m : ℤ) 5, coeff_hannaYUnit_zpow 0 (-1 - (m : ℤ)) 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    PowerSeries.coeff_one, show (5 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add,
    coeff_hannaYB_one 0 4, coeff_hannaYB_sq_five 0, coeff_hannaYB_cube_five 0,
    coeff_hannaYB_pow4_five 0, coeff_hannaYB_pow5_five 0]
  push_cast
  ring

/-! ### 5. Initial-Value & Non-Vacuity Lock (`0 ≤ n ≤ 4`) -/

private theorem hannaS1_init :
    hannaS1.coeff 0 = 1 ∧ hannaS1.coeff 1 = -3 ∧ hannaS1.coeff 2 = 0 ∧
      hannaS1.coeff 3 = 5 ∧ hannaS1.coeff 4 = 0 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · have h := coeff_hannaS1_tri 1; norm_num at h; exact h
  · refine coeff_hannaS1_of_forall_ne fun m hm => ?_
    rcases m with _ | _ | _ | m
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · have h := triNat_strictMono (a := 2) (b := m + 1 + 1 + 1) (by omega)
      dsimp only at h
      rw [hm] at h
      omega
  · have h := coeff_hannaS1_tri 2; norm_num at h; exact h
  · refine coeff_hannaS1_of_forall_ne fun m hm => ?_
    rcases m with _ | _ | _ | _ | m
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · have h := triNat_strictMono (a := 3) (b := m + 1 + 1 + 1 + 1) (by omega)
      dsimp only at h
      rw [hm] at h
      omega

/-- Concrete initial-value check matching `Challenge.hanna_initial_values` across rows `0 ≤ n ≤ 4`. -/
theorem hanna_initial_values_proof :
    T 0 0 = 1 ∧ T 0 1 = 0 ∧
    T 1 0 = 0 ∧ T 1 1 = 1 ∧
    T 2 0 = 0 ∧ T 2 1 = 3 ∧ T 2 2 = 1 ∧
    T 3 0 = 0 ∧ T 3 1 = 9 ∧ T 3 2 = 6 ∧ T 3 3 = 1 ∧
    T 4 0 = 0 ∧ T 4 1 = 22 ∧ T 4 2 = 27 ∧ T 4 3 = 10 ∧ T 4 4 = 1 := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4⟩ := hannaS1_init
  have ht00 : T 0 0 = 1 := by rw [T_zero_right]; rfl
  have ht10 : T 1 0 = 0 := by rw [T_zero_right]; rfl
  have ht20 : T 2 0 = 0 := by rw [T_zero_right]; rfl
  have ht30 : T 3 0 = 0 := by rw [T_zero_right]; rfl
  have ht40 : T 4 0 = 0 := by rw [T_zero_right]; rfl
  have ht01 : T 0 1 = 0 := T_eq_zero_of_lt (by omega)
  have hc1_1 := congrArg (PowerSeries.coeff 1) (hannaS1_mul_colSeries_one 0)
  rw [coeff_ps_mul_1, hs0, hs1, coeff_colSeries_zero, coeff_colSeries_zero, ht01,
    PowerSeries.coeff_one_X] at hc1_1
  have ht11 : T 1 1 = 1 := by omega
  have hc1_2 := congrArg (PowerSeries.coeff 2) (hannaS1_mul_colSeries_one 0)
  rw [coeff_ps_mul_2, hs0, hs1, hs2, coeff_colSeries_zero, coeff_colSeries_zero,
    coeff_colSeries_zero, ht01, ht11, PowerSeries.coeff_X,
    ite_eq_right_iff.mpr fun h => by cases h] at hc1_2
  have ht21 : T 2 1 = 3 := by omega
  have hc1_3 := congrArg (PowerSeries.coeff 3) (hannaS1_mul_colSeries_one 0)
  rw [coeff_ps_mul_3, hs0, hs1, hs2, hs3, coeff_colSeries_zero, coeff_colSeries_zero,
    coeff_colSeries_zero, coeff_colSeries_zero, ht01, ht11, ht21,
    PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h => by cases h] at hc1_3
  have ht31 : T 3 1 = 9 := by omega
  have hc1_4 := congrArg (PowerSeries.coeff 4) (hannaS1_mul_colSeries_one 0)
  rw [coeff_ps_mul_4, hs0, hs1, hs2, hs3, hs4, coeff_colSeries_zero, coeff_colSeries_zero,
    coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero, ht01, ht11, ht21, ht31,
    PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h => by cases h] at hc1_4
  have ht41 : T 4 1 = 22 := by omega
  have ht02 : T 0 2 = 0 := T_eq_zero_of_lt (by omega)
  have ht12 : T 1 2 = 0 := T_eq_zero_of_lt (by omega)
  have hc2_2 := congrArg (PowerSeries.coeff 2) colSeries_zero_two
  rw [sq, coeff_ps_mul_2, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
    coeff_colSeries_zero, ht01, ht11, ht21] at hc2_2
  have ht22 : T 2 2 = 1 := by omega
  have hc2_3 := congrArg (PowerSeries.coeff 3) colSeries_zero_two
  rw [sq, coeff_ps_mul_3, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
    coeff_colSeries_zero, coeff_colSeries_zero, ht01, ht11, ht21, ht31] at hc2_3
  have ht32 : T 3 2 = 6 := by omega
  have hc2_4 := congrArg (PowerSeries.coeff 4) colSeries_zero_two
  rw [sq, coeff_ps_mul_4, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
    coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
    ht01, ht11, ht21, ht31, ht41] at hc2_4
  have ht42 : T 4 2 = 27 := by omega
  have ha1_cube : (colSeries 0 1 ^ 3).coeff 0 = 0 ∧ (colSeries 0 1 ^ 3).coeff 1 = 0 ∧
      (colSeries 0 1 ^ 3).coeff 2 = 0 ∧ (colSeries 0 1 ^ 3).coeff 3 = 1 ∧
      (colSeries 0 1 ^ 3).coeff 4 = 9 := by
    rw [pow_succ (colSeries 0 1) 2, ← colSeries_zero_two]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [coeff_ps_mul_0, coeff_colSeries_zero, coeff_colSeries_zero, ht02, ht01]; norm_num
    · rw [coeff_ps_mul_1, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        coeff_colSeries_zero, ht02, ht12, ht01, ht11]; norm_num
    · rw [coeff_ps_mul_2, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        ht02, ht12, ht22, ht01, ht11, ht21]; norm_num
    · rw [coeff_ps_mul_3, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        coeff_colSeries_zero, coeff_colSeries_zero,
        ht02, ht12, ht22, ht32, ht01, ht11, ht21, ht31]; norm_num
    · rw [coeff_ps_mul_4, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        ht02, ht12, ht22, ht32, ht42, ht01, ht11, ht21, ht31, ht41]; norm_num
  obtain ⟨hc30, hc31, hc32, hc33, hc34⟩ := ha1_cube
  have ht03 : T 0 3 = 0 := T_eq_zero_of_lt (by omega)
  have ht13 : T 1 3 = 0 := T_eq_zero_of_lt (by omega)
  have ht23 : T 2 3 = 0 := T_eq_zero_of_lt (by omega)
  have hc3_3 := congrArg (PowerSeries.coeff 3) three_mul_hannaS1_mul_colSeries_three
  rw [mul_assoc (3 : PowerSeries ℤ), PowerSeries.coeff_ofNat_mul, coeff_ps_mul_3,
    neg_mul, map_neg, coeff_ps_mul_3, hs0, hs1, hs2, hs3] at hc3_3
  simp only [map_sub, coeff_colSeries_zero, coeff_X_mul_derivative,
    ht03, ht13, ht23, hc30, hc31, hc32, hc33, hs0, hs1, hs2, hs3] at hc3_3
  have ht33 : T 3 3 = 1 := by omega
  have hc3_4 := congrArg (PowerSeries.coeff 4) three_mul_hannaS1_mul_colSeries_three
  rw [mul_assoc (3 : PowerSeries ℤ), PowerSeries.coeff_ofNat_mul, coeff_ps_mul_4,
    neg_mul, map_neg, coeff_ps_mul_4, hs0, hs1, hs2, hs3, hs4] at hc3_4
  simp only [map_sub, coeff_colSeries_zero, coeff_X_mul_derivative,
    ht03, ht13, ht23, ht33, hc30, hc31, hc32, hc33, hc34, hs0, hs1, hs2, hs3, hs4] at hc3_4
  have ht43 : T 4 3 = 10 := by omega
  have ha1_pow4 : (colSeries 0 1 ^ 4).coeff 0 = 0 ∧ (colSeries 0 1 ^ 4).coeff 1 = 0 ∧
      (colSeries 0 1 ^ 4).coeff 2 = 0 ∧ (colSeries 0 1 ^ 4).coeff 3 = 0 ∧
      (colSeries 0 1 ^ 4).coeff 4 = 1 := by
    rw [show colSeries 0 1 ^ 4 = colSeries 0 2 * colSeries 0 2 by rw [colSeries_zero_two]; ring]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [coeff_ps_mul_0, coeff_colSeries_zero, ht02]; norm_num
    · rw [coeff_ps_mul_1, coeff_colSeries_zero, coeff_colSeries_zero, ht02, ht12]; norm_num
    · rw [coeff_ps_mul_2, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        ht02, ht12, ht22]; norm_num
    · rw [coeff_ps_mul_3, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        coeff_colSeries_zero, ht02, ht12, ht22, ht32]; norm_num
    · rw [coeff_ps_mul_4, coeff_colSeries_zero, coeff_colSeries_zero, coeff_colSeries_zero,
        coeff_colSeries_zero, coeff_colSeries_zero, ht02, ht12, ht22, ht32, ht42]; norm_num
  obtain ⟨hc40, hc41, hc42, hc43, hc44⟩ := ha1_pow4
  have ht04 : T 0 4 = 0 := T_eq_zero_of_lt (by omega)
  have ht14 : T 1 4 = 0 := T_eq_zero_of_lt (by omega)
  have ht24 : T 2 4 = 0 := T_eq_zero_of_lt (by omega)
  have ht34 : T 3 4 = 0 := T_eq_zero_of_lt (by omega)
  have hc4_4 := congrArg (PowerSeries.coeff 4) hannaS1_mul_colSeries_four
  rw [coeff_ps_mul_4, neg_mul, map_neg, coeff_ps_mul_4, hs0, hs1, hs2, hs3, hs4] at hc4_4
  simp only [map_sub, coeff_colSeries_zero, coeff_X_mul_derivative,
    ht04, ht14, ht24, ht34, hc40, hc41, hc42, hc43, hc44, hs0, hs1, hs2, hs3, hs4] at hc4_4
  have ht44 : T 4 4 = 1 := by omega
  exact ⟨ht00, ht01, ht10, ht11, ht20, ht21, ht22, ht30, ht31, ht32, ht33,
    ht40, ht41, ht42, ht43, ht44⟩

end OeisA355350
