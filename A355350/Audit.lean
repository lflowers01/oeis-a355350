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
public import A355350.Existence
public import A355350.Columns
public import A355350.HigherColumns

/-!
# Definitional-Isomorphism, Signature & OEIS Regression Audit (`OEIS A355350`)

This module provides machine-checked faithfulness and regression locks for `A355350.Defs`,
`A355350.Existence`, `A355350.Columns`, and `A355350.HigherColumns`:

1. **Definitional Isomorphism (`coloredPartitionEquivMultiset`):** Proves that
   `ColoredPartition r n` (defined in `A355350.Defs` / `Challenge.lean` as an `r`-tuple of integer
   partitions whose weights sum to `n`) is constructively equivalent to a single multiset of
   `r`-colored positive integer parts summing to `n` (`ColoredMultiset r n`).
2. **Multiplicity-Vector Isomorphism & Computable Mirror (`partitionEquivMultVec`,
   `coloredPartitionCount_eq_mirror`):** Establishes `Nat.Partition m ≃ PartitionMultVec m` and
   proves `coloredPartitionCount r n = coloredPartitionCountMirror r n` for all `r, n : ℕ`.
3. **OEIS Value Locks (kernel-checked `decide`):** Kernel-checked values
   `coloredPartitionCount 3 0 = 1`, `3 1 = 3`, `3 2 = 9`, `3 3 = 22` (`OEIS A000716`),
   `coloredPartitionCount 6 0 = 1`, `6 1 = 6`, `6 2 = 27`, `6 3 = 98` (`OEIS A023005`), and
   `coloredPartitionCount 9 1 = 9` (`coloredPartitionCount_nine_one`, witnessing
   `T 4 3 ≠ coloredPartitionCount 9 1` in `T_four_three_ne_p9_one`), plus consistency with
   `T(n, 1)` and `T(n, 2)` for `n ≤ 4`.
4. **Truncation-Free `ℕ`-Subtraction & Signature Locks:** Confirms guarded `ℕ` subtractions in
   `Challenge.lean` agree with `ℤ` arithmetic and locks exact target theorem signatures.
-/

@[expose] public section

namespace OeisA355350

/-! ### 1. Definitional Isomorphism: `ColoredPartition r n ≃ ColoredMultiset r n` -/

/-- Standard combinatorial presentation of an `r`-colored partition of `n` as a single multiset
of pairs `(partSize, color) : ℕ × Fin r` with positive part sizes summing to `n`. -/
abbrev ColoredMultiset (r n : ℕ) : Type :=
  {s : Multiset (ℕ × Fin r) // (∀ x ∈ s, 0 < x.1) ∧ (s.map Prod.fst).sum = n}

/-- Extracts the multiset of part sizes carrying color `c : Fin r`. -/
def partsOfColor {r : ℕ} (s : Multiset (ℕ × Fin r)) (c : Fin r) : Multiset ℕ :=
  (s.filter fun x => x.2 = c).map Prod.fst

theorem partsOfColor_pos {r : ℕ} {s : Multiset (ℕ × Fin r)}
    (hs : ∀ x ∈ s, 0 < x.1) (c : Fin r) {k : ℕ} (hk : k ∈ partsOfColor s c) : 0 < k := by
  rcases Multiset.mem_map.mp hk with ⟨x, hx, rfl⟩
  exact hs x (Multiset.mem_of_mem_filter hx)

theorem partsOfColor_add {r : ℕ} (s₁ s₂ : Multiset (ℕ × Fin r)) (c : Fin r) :
    partsOfColor (s₁ + s₂) c = partsOfColor s₁ c + partsOfColor s₂ c := by
  simp [partsOfColor, Multiset.filter_add]

theorem sum_partsOfColor_sum {r : ℕ} (s : Multiset (ℕ × Fin r)) :
    ∑ c : Fin r, (partsOfColor s c).sum = (s.map Prod.fst).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [partsOfColor]
  | cons a s ih =>
    rcases a with ⟨k, c₀⟩
    have hstep : ∀ c : Fin r,
        (partsOfColor ((k, c₀) ::ₘ s) c).sum =
          (if c₀ = c then k else 0) + (partsOfColor s c).sum := by
      intro c
      rw [partsOfColor, Multiset.filter_cons]
      split_ifs with h <;> simp [partsOfColor]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ c₀]
    simp [ih]

theorem sum_map_partsOfColor {r : ℕ} (s : Multiset (ℕ × Fin r)) :
    ∑ c : Fin r, ((partsOfColor s c).map fun k => (k, c)) = s := by
  induction s using Multiset.induction_on with
  | empty => simp [partsOfColor]
  | cons a s ih =>
    rcases a with ⟨k, c₀⟩
    have hstep : ∀ c : Fin r,
        ((partsOfColor ((k, c₀) ::ₘ s) c).map fun m => (m, c)) =
          (if c₀ = c then {(k, c₀)} else 0) + ((partsOfColor s c).map fun m => (m, c)) := by
      intro c
      rw [partsOfColor, Multiset.filter_cons]
      split_ifs with h
      · subst h
        simp only [Multiset.map_cons, partsOfColor, Multiset.singleton_add]
      · simp [partsOfColor]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ c₀]
    simp [ih]

theorem partsOfColor_finset_sum {r : ℕ} (f : Fin r → Multiset ℕ)
    (S : Finset (Fin r)) (c : Fin r) :
    partsOfColor (∑ d ∈ S, ((f d).map fun k => (k, d))) c =
      if c ∈ S then f c else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [partsOfColor]
  | insert d S hd ih =>
    rw [Finset.sum_insert hd, partsOfColor_add, ih]
    have hsingle : partsOfColor ((f d).map fun k => (k, d)) c =
        if d = c then f d else 0 := by
      by_cases hdc : d = c
      · subst hdc
        simp only [↓reduceIte]
        rw [partsOfColor, Multiset.filter_eq_self.mpr (by simp), Multiset.map_map]
        exact Multiset.map_id' _
      · simp only [hdc, ↓reduceIte]
        rw [partsOfColor, Multiset.filter_eq_nil.mpr]
        · rfl
        · intro x hx
          rcases Multiset.mem_map.mp hx with ⟨k, _, rfl⟩
          exact hdc
    rw [hsingle]
    by_cases hdc : d = c
    · subst hdc
      simp [hd]
    · simp [hdc, Ne.symm hdc]

theorem mem_finset_sum_multiset {ι α : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → Multiset α) {x : α} (hx : x ∈ ∑ i ∈ S, f i) : ∃ i ∈ S, x ∈ f i := by
  induction S using Finset.induction_on with
  | empty => simp at hx
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add] at hx
    rcases hx with hxa | hxS
    · exact ⟨a, Finset.mem_insert_self a S, hxa⟩
    · rcases ih hxS with ⟨i, hi, hxi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

theorem map_fst_sum_finset_sum {ι β : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → Multiset (ℕ × β)) :
    ((∑ i ∈ S, f i).map Prod.fst).sum = ∑ i ∈ S, ((f i).map Prod.fst).sum := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, Finset.sum_insert ha, ih]

theorem sigma_partition_ext {a b : Σ m : ℕ, Nat.Partition m} (h : a.2.parts = b.2.parts) :
    a = b := by
  rcases a with ⟨ma, qa⟩
  rcases b with ⟨mb, qb⟩
  dsimp only at h
  have hm : ma = mb := by rw [← qa.parts_sum, h, qb.parts_sum]
  subst hm
  exact congrArg (Sigma.mk ma) (Nat.Partition.ext h)

/-- Constructive equivalence between `ColoredPartition r n` (`r`-tuples of partitions summing to
`n`) and `ColoredMultiset r n` (multisets of `r`-colored positive parts summing to `n`). -/
def coloredPartitionEquivMultiset (r n : ℕ) :
    ColoredPartition r n ≃ ColoredMultiset r n where
  toFun p :=
    ⟨∑ c : Fin r, ((p.1 c).2.parts.map fun k => (k, c)),
      ⟨by
        intro x hx
        rcases mem_finset_sum_multiset Finset.univ _ hx with ⟨c, _, hxc⟩
        rcases Multiset.mem_map.mp hxc with ⟨k, hk, rfl⟩
        exact (p.1 c).2.parts_pos hk,
       by
        rw [map_fst_sum_finset_sum]
        have hmap : ∀ c : Fin r,
            (((p.1 c).2.parts.map fun k => (k, c)).map Prod.fst) = (p.1 c).2.parts := by
          intro c
          rw [Multiset.map_map]
          exact Multiset.map_id' _
        simp_rw [hmap, Nat.Partition.parts_sum]
        exact p.2⟩⟩
  invFun s :=
    ⟨fun c => ⟨(partsOfColor s.1 c).sum,
        ⟨partsOfColor s.1 c, fun hk => partsOfColor_pos s.2.1 c hk, rfl⟩⟩,
      (sum_partsOfColor_sum s.1).trans s.2.2⟩
  left_inv p := by
    ext1
    funext c
    refine sigma_partition_ext ?_
    simpa using partsOfColor_finset_sum (fun d => (p.1 d).2.parts) Finset.univ c
  right_inv s := by
    ext1
    exact sum_map_partsOfColor s.1

theorem coloredPartitionCount_eq_natCard_multiset (r n : ℕ) :
    coloredPartitionCount r n = Nat.card (ColoredMultiset r n) := by
  rw [coloredPartitionCount_eq_natCard]
  exact Nat.card_congr (coloredPartitionEquivMultiset r n)

/-! ### 2. Multiplicity-Vector Isomorphism & Computable Mirror -/

/-- Multiplicity-vector representation of an integer partition of `m`: `v j` records the
multiplicity of part size `j + 1` (`0 ≤ j < m`). -/
abbrev PartitionMultVec (m : ℕ) : Type :=
  {v : Fin m → Fin (m + 1) // ∑ j : Fin m, (v j).1 * (j.1 + 1) = m}

def partsOfMultVec {m : ℕ} (v : Fin m → Fin (m + 1)) : Multiset ℕ :=
  ∑ j : Fin m, Multiset.replicate (v j).1 (j.1 + 1)

theorem partsOfMultVec_pos {m : ℕ} (v : Fin m → Fin (m + 1)) {x : ℕ}
    (hx : x ∈ partsOfMultVec v) : 0 < x := by
  rcases mem_finset_sum_multiset Finset.univ _ hx with ⟨j, _, hxj⟩
  rw [Multiset.eq_of_mem_replicate hxj]
  omega

theorem sum_partsOfMultVec_finset {m : ℕ} (v : Fin m → Fin (m + 1)) (S : Finset (Fin m)) :
    (∑ j ∈ S, Multiset.replicate (v j).1 (j.1 + 1)).sum =
      ∑ j ∈ S, (v j).1 * (j.1 + 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      Finset.sum_insert hj, ih]

theorem count_partsOfMultVec_finset {m : ℕ} (v : Fin m → Fin (m + 1)) (S : Finset (Fin m))
    (k : ℕ) :
    (∑ j ∈ S, Multiset.replicate (v j).1 (j.1 + 1)).count k =
      ∑ j ∈ S, if j.1 + 1 = k then (v j).1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Multiset.count_add, Multiset.count_replicate,
      Finset.sum_insert hj, ih]

theorem sum_count_mul_fin {m : ℕ} (s : Multiset ℕ) (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ m) :
    ∑ j : Fin m, s.count (j.1 + 1) * (j.1 + 1) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a ∧ a ≤ m := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 1 ≤ x ∧ x ≤ m := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    let j₀ : Fin m := ⟨a - 1, by omega⟩
    have hterm : ∀ j : Fin m,
        (a ::ₘ s).count (j.1 + 1) * (j.1 + 1) =
          (if j = j₀ then a else 0) + s.count (j.1 + 1) * (j.1 + 1) := by
      intro j
      rw [Multiset.count_cons]
      by_cases hj : j = j₀
      · subst hj
        have ha_eq : j₀.1 + 1 = a := by simp [j₀]; omega
        simp only [ha_eq, ↓reduceIte]
        ring
      · have hne : j.1 + 1 ≠ a := by
          intro heq; apply hj; ext; simp [j₀]; omega
        simp only [hj, hne, ↓reduceIte, add_zero, zero_add]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀, ih hs']
    simp

/-- Constructive equivalence between `Nat.Partition m` and multiplicity vectors `PartitionMultVec m`. -/
def partitionEquivMultVec (m : ℕ) : Nat.Partition m ≃ PartitionMultVec m where
  toFun p :=
    ⟨fun j => ⟨p.parts.count (j.1 + 1), by
        have hsum : ∑ i : Fin m, p.parts.count (i.1 + 1) * (i.1 + 1) = m :=
          (sum_count_mul_fin p.parts fun x hx => ⟨p.parts_pos hx, p.le_of_mem_parts hx⟩).trans
            p.parts_sum
        have hle : p.parts.count (j.1 + 1) * (j.1 + 1) ≤ m :=
          (Finset.single_le_sum (f := fun i : Fin m => p.parts.count (i.1 + 1) * (i.1 + 1))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq hsum
        have h1 : p.parts.count (j.1 + 1) * 1 ≤ p.parts.count (j.1 + 1) * (j.1 + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega⟩,
      (sum_count_mul_fin p.parts fun x hx => ⟨p.parts_pos hx, p.le_of_mem_parts hx⟩).trans
        p.parts_sum⟩
  invFun v :=
    ⟨partsOfMultVec v.1, fun hx => partsOfMultVec_pos v.1 hx,
      (sum_partsOfMultVec_finset v.1 Finset.univ).trans v.2⟩
  left_inv p := by
    ext k : 2
    change (partsOfMultVec _).count k = p.parts.count k
    rw [partsOfMultVec, count_partsOfMultVec_finset]
    by_cases hk : 1 ≤ k ∧ k ≤ m
    · let j₀ : Fin m := ⟨k - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj0 : j₀.1 + 1 = k := by simp [j₀]; omega
        simp [hj0]
      · intro j _ hj
        have hne : j.1 + 1 ≠ k := by
          intro heq; apply hj; ext; simp [j₀]; omega
        exact ite_eq_right_iff.mpr fun h => (hne h).elim
      · simp
    · have hnot : k ∉ p.parts := by
        intro hmem
        exact hk ⟨p.parts_pos hmem, p.le_of_mem_parts hmem⟩
      rw [Multiset.count_eq_zero_of_notMem hnot]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : j.1 + 1 ≠ k := by omega
      exact ite_eq_right_iff.mpr fun h => (hne h).elim
  right_inv v := by
    refine Subtype.ext (funext fun j₀ => Fin.ext ?_)
    change (partsOfMultVec v.1).count (j₀.1 + 1) = (v.1 j₀).1
    rw [partsOfMultVec, count_partsOfMultVec_finset, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      have hne : j.1 + 1 ≠ j₀.1 + 1 := fun h => hj (Fin.ext (by omega))
      exact ite_eq_right_iff.mpr fun h => (hne h).elim
    · simp

/-- Color-peeling equivalence splitting off color `0` from `ColoredPartition (r + 1) n`. -/
def coloredPartitionEquivSucc (r n : ℕ) :
    ColoredPartition (r + 1) n ≃
      Σ k : Fin (n + 1), Nat.Partition k.1 × ColoredPartition r (n - k.1) where
  toFun P :=
    ⟨⟨(P.1 0).1, by
        have hsum : (P.1 0).1 + ∑ i : Fin r, (P.1 i.succ).1 = n := by
          simpa only [Fin.sum_univ_succ] using P.2
        omega⟩,
      ((P.1 0).2,
        ⟨fun i => P.1 i.succ, by
          dsimp only
          have hsum : (P.1 0).1 + ∑ i : Fin r, (P.1 i.succ).1 = n := by
            simpa only [Fin.sum_univ_succ] using P.2
          omega⟩)⟩
  invFun S :=
    ⟨Fin.cons ⟨S.1.1, S.2.1⟩ S.2.2.1, by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h1 := S.2.2.2
      have h2 := S.1.2
      omega⟩
  left_inv P := by
    ext1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ]
  right_inv S := by
    rcases S with ⟨⟨k, hk⟩, q₀, ⟨Q, hQ⟩⟩
    rfl

theorem coloredPartitionCount_zero (n : ℕ) :
    coloredPartitionCount 0 n = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte, coloredPartitionCount]
    have hemp : IsEmpty (ColoredPartition 0 n) := ⟨fun x => hn0 x.2.symm⟩
    exact @Fintype.card_eq_zero _ _ hemp

theorem coloredPartitionCount_succ (r n : ℕ) :
    coloredPartitionCount (r + 1) n =
      ∑ k ∈ Finset.range (n + 1),
        Fintype.card (Nat.Partition k) * coloredPartitionCount r (n - k) := by
  rw [coloredPartitionCount, Fintype.card_congr (coloredPartitionEquivSucc r n),
    Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.card_prod, coloredPartitionCount]

/-- Fully transparent computable mirror of `coloredPartitionCount r n`. -/
def coloredPartitionCountMirror : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | r + 1, n =>
    ∑ k ∈ Finset.range (n + 1),
      Fintype.card (PartitionMultVec k) * coloredPartitionCountMirror r (n - k)

theorem coloredPartitionCount_eq_mirror (r n : ℕ) :
    coloredPartitionCount r n = coloredPartitionCountMirror r n := by
  induction r generalizing n with
  | zero => exact coloredPartitionCount_zero n
  | succ r ih =>
    rw [coloredPartitionCount_succ, coloredPartitionCountMirror]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.card_congr (partitionEquivMultVec k), ih]

/-! ### 3. Kernel-Checked OEIS Value Locks (`A000716` & `A023005`) -/

theorem coloredPartitionCount_three_zero : coloredPartitionCount 3 0 = 1 := by decide
theorem coloredPartitionCount_three_one : coloredPartitionCount 3 1 = 3 := by decide

theorem coloredPartitionCount_three_two : coloredPartitionCount 3 2 = 9 := by
  rw [coloredPartitionCount_eq_mirror]; decide

theorem coloredPartitionCount_three_three : coloredPartitionCount 3 3 = 22 := by
  rw [coloredPartitionCount_eq_mirror]; decide

theorem coloredPartitionCount_six_zero : coloredPartitionCount 6 0 = 1 := by decide
theorem coloredPartitionCount_six_one : coloredPartitionCount 6 1 = 6 := by decide

theorem coloredPartitionCount_six_two : coloredPartitionCount 6 2 = 27 := by
  rw [coloredPartitionCount_eq_mirror]; decide

theorem coloredPartitionCount_six_three : coloredPartitionCount 6 3 = 98 := by
  rw [coloredPartitionCount_eq_mirror]; decide

theorem coloredPartitionCount_nine_one : coloredPartitionCount 9 1 = 9 := by
  rw [coloredPartitionCount_eq_mirror]; decide

/-- Combined OEIS A000716 (`p_3(n)`) initial-value regression lock (`0 ≤ n ≤ 3`). -/
theorem a000716_initial_locks :
    coloredPartitionCount 3 0 = 1 ∧
    coloredPartitionCount 3 1 = 3 ∧
    coloredPartitionCount 3 2 = 9 ∧
    coloredPartitionCount 3 3 = 22 :=
  ⟨coloredPartitionCount_three_zero, coloredPartitionCount_three_one,
    coloredPartitionCount_three_two, coloredPartitionCount_three_three⟩

/-- Combined OEIS A023005 (`p_6(n)`) initial-value regression lock (`0 ≤ n ≤ 2`). -/
theorem a023005_initial_locks :
    coloredPartitionCount 6 0 = 1 ∧
    coloredPartitionCount 6 1 = 6 ∧
    coloredPartitionCount 6 2 = 27 :=
  ⟨coloredPartitionCount_six_zero, coloredPartitionCount_six_one, coloredPartitionCount_six_two⟩

/-- Cross-check between `T(n, 1)`, `T(n, 2)` (`n ≤ 4`) and `coloredPartitionCount` (`C.1`, `C.2`). -/
theorem hanna_initial_columns_match_partitions :
    (T 1 1 = (coloredPartitionCount 3 0 : ℤ) ∧
     T 2 1 = (coloredPartitionCount 3 1 : ℤ) ∧
     T 3 1 = (coloredPartitionCount 3 2 : ℤ) ∧
     T 4 1 = (coloredPartitionCount 3 3 : ℤ)) ∧
    (T 2 2 = (coloredPartitionCount 6 0 : ℤ) ∧
     T 3 2 = (coloredPartitionCount 6 1 : ℤ) ∧
     T 4 2 = (coloredPartitionCount 6 2 : ℤ)) := by
  obtain ⟨_, _, _, h11, _, h21, h22, _, h31, h32, _, _, h41, h42, _, _⟩ :=
    hanna_initial_values_proof
  rw [h11, h21, h31, h41, h22, h32, h42,
    coloredPartitionCount_three_zero, coloredPartitionCount_three_one,
    coloredPartitionCount_three_two, coloredPartitionCount_three_three,
    coloredPartitionCount_six_zero, coloredPartitionCount_six_one,
    coloredPartitionCount_six_two]
  decide

/-- Kernel-checked witness that pure-power collapse fails starting at column `k = 3`:
`T(4, 3) = 10` whereas `p_9(1) = coloredPartitionCount 9 1 = 9`. -/
theorem T_four_three_ne_p9_one : T 4 3 ≠ (coloredPartitionCount 9 1 : ℤ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h43, _⟩ := hanna_initial_values_proof
  rw [h43, coloredPartitionCount_nine_one]
  decide

/-! ### 4. Arithmetic Non-Truncation & Statement-Signature Locks -/

theorem natCast_sub_three_sub_eq {n r : ℕ} (hn : 3 ≤ n) (hr : r ∈ Finset.Icc 1 (n - 3)) :
    ((n - 3 - r : ℕ) : ℤ) = (n : ℤ) - 3 - (r : ℤ) := by
  have hr_le : r ≤ n - 3 := (Finset.mem_Icc.mp hr).2
  omega

theorem natCast_sub_four_sub_eq {n r : ℕ} (hn : 4 ≤ n) (hr : r ∈ Finset.Icc 1 (n - 4)) :
    ((n - 4 - r : ℕ) : ℤ) = (n : ℤ) - 4 - (r : ℤ) := by
  have hr_le : r ≤ n - 4 := (Finset.mem_Icc.mp hr).2
  omega

theorem natCast_sub_five_sub_eq {n r : ℕ} (hn : 5 ≤ n) (hr : r ∈ Finset.Icc 1 (n - 5)) :
    ((n - 5 - r : ℕ) : ℤ) = (n : ℤ) - 5 - (r : ℤ) := by
  have hr_le : r ≤ n - 5 := (Finset.mem_Icc.mp hr).2
  omega

theorem audit_sig_hanna_series_exists_unique :
    ∃! A : MvPowerSeries (Fin 2) ℤ, IsHannaSeries A :=
  hanna_series_exists_unique_proof

theorem audit_sig_hanna_param_series_exists_unique (r : ℤ) :
    ∃! A : MvPowerSeries (Fin 2) ℤ, IsHannaParamSeries r A :=
  hanna_param_series_exists_unique_proof r

theorem audit_sig_hanna_initial_values :
    T 0 0 = 1 ∧ T 0 1 = 0 ∧
    T 1 0 = 0 ∧ T 1 1 = 1 ∧
    T 2 0 = 0 ∧ T 2 1 = 3 ∧ T 2 2 = 1 ∧
    T 3 0 = 0 ∧ T 3 1 = 9 ∧ T 3 2 = 6 ∧ T 3 3 = 1 ∧
    T 4 0 = 0 ∧ T 4 1 = 22 ∧ T 4 2 = 27 ∧ T 4 3 = 10 ∧ T 4 4 = 1 :=
  hanna_initial_values_proof

end OeisA355350
