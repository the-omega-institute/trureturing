/- GID: D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Order.Partition.Finpartition, mathlib/module/Mathlib.Data.Finset.Sort, mathlib/module/Mathlib.Logic.Equiv.Fin.Basic, mathlib/module/Mathlib.SetTheory.Cardinal.Finite, mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset]
   utility: none
   digest: Ordered minima, even tails, and marked blocks on finite ground sets. -/

import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Ordered minima, even tails, and marked blocks on finite ground sets

Ehrenborg, Happ, Hedmark and Hettle, *Box polynomials and the excedance
matrix*, Questions 9.4 and 9.5, https://arxiv.org/abs/1708.09804v1.
Labels start at zero in Lean. Adding one recovers the paper's labels.
-/

namespace D5.S3.Combinatorics.Partitions.OddBlocks.Fibers

open Finset
open scoped BigOperators

abbrev Blocks (s : Finset ℕ) := Finpartition s

def OddPartitions (s : Finset ℕ) (k : ℕ) :=
  {P : Blocks s // P.parts.card = k ∧ ∀ A ∈ P.parts, A.card % 2 = 1}

def Source (m r : ℕ) := OddPartitions (range (m + 2 * r)) (2 * r)

/-- The number of preceding blocks in the order of increasing minimum. -/
def blockIndex {s : Finset ℕ} (P : Blocks s) (a : ℕ) : ℕ :=
  (P.parts.filter fun B => (B.filter fun b => b < a).Nonempty).card

def MinimumParity {s : Finset ℕ} (P : Blocks s) : Prop :=
  ∀ A, (hA : A ∈ P.parts) →
    A.min' (P.nonempty_of_mem_parts hA) % 2 =
      blockIndex P (A.min' (P.nonempty_of_mem_parts hA)) % 2

def LiteralTarget (m r : ℕ) :=
  {P : Blocks (range (m + r)) // P.parts.card = r ∧ MinimumParity P}

/-- The number of labels after the last first occurrence is even. The empty
partition satisfies this condition. -/
def EvenTail {n : ℕ} (P : Blocks (range n)) : Prop :=
  ∀ A, (hA : A ∈ P.parts) →
    (∀ B, (hB : B ∈ P.parts) →
      B.min' (P.nonempty_of_mem_parts hB) ≤ A.min' (P.nonempty_of_mem_parts hA)) →
    (n - 1 - A.min' (P.nonempty_of_mem_parts hA)) % 2 = 0

def Target (m r : ℕ) := {P : LiteralTarget m r // EvenTail P.val}

private theorem odd_card_congruence {s : Finset ℕ} {k : ℕ} (P : OddPartitions s k) :
    s.card % 2 = k % 2 := by
  have h : (∑ A ∈ P.val.parts, A.card % 2) = P.val.parts.card := by
    calc
      _ = ∑ _A ∈ P.val.parts, (1 : ℕ) := sum_congr rfl P.property.2
      _ = _ := by simp
  rw [← P.val.sum_card_parts, Finset.sum_nat_mod, h, P.property.1]

theorem odd_excess_empty (m r : ℕ) (hm : m % 2 = 1) : IsEmpty (Source m r) :=
  ⟨fun P => by
    have h := odd_card_congruence P
    simp only [card_range] at h
    omega⟩

def smallestLiteralTarget : LiteralTarget 1 1 := by
  have he : (range (1 + 1) : Finset ℕ) ≠ ⊥ := by decide
  refine ⟨Finpartition.indiscrete he, by simp, ?_⟩
  intro A hA
  have h : A = range (1 + 1) := by simpa using hA
  subst A
  have hm : (range (1 + 1)).min' (Finpartition.nonempty_of_mem_parts _ hA) = 0 := by
    apply le_antisymm
    · exact min'_le _ _ (by decide)
    · exact Nat.zero_le _
  rw [hm]
  simp [blockIndex]

theorem smallest_literal_counterexample :
    IsEmpty (Source 1 1) ∧
      smallestLiteralTarget.val.parts = {{0, 1}} ∧
      ¬ Nonempty (Source 1 1 ≃ LiteralTarget 1 1 × (Fin 1 → Bool)) := by
  have h := odd_excess_empty 1 1 (by decide)
  exact ⟨h, by decide, fun ⟨e⟩ => h.false (e.symm (smallestLiteralTarget, fun _ => false))⟩

theorem target_zero_blocks_empty (m : ℕ) (hm : 0 < m) : IsEmpty (LiteralTarget m 0) :=
  ⟨fun P => by
    have hp : P.val.parts = ∅ := card_eq_zero.mp P.property.1
    have h : (range (m + 0) : Finset ℕ) = ∅ := P.val.parts_eq_empty_iff.mp hp
    have hc := congrArg Finset.card h
    simp at hc
    omega⟩

theorem source_zero_blocks_empty (m : ℕ) (hm : 0 < m) : IsEmpty (Source m 0) :=
  ⟨fun P => by
    have hp : P.val.parts = ∅ := card_eq_zero.mp P.property.1
    have h := congrArg Finset.card (P.val.parts_eq_empty_iff.mp hp)
    simp [card_range, Nat.ne_of_gt hm] at h⟩


/-- Changing membership of one label reverses the cardinality parity. -/
private def toggle (x : ℕ) (A : Finset ℕ) : Finset ℕ := if x ∈ A then A.erase x else insert x A

private theorem mem_toggle (x y : ℕ) (A : Finset ℕ) :
    y ∈ toggle x A ↔ if y = x then y ∉ A else y ∈ A := by
  by_cases h : y = x
  · subst y
    by_cases hx : x ∈ A <;> simp [toggle, hx]
  · by_cases hx : x ∈ A <;> simp [toggle, h, hx]

private theorem toggle_toggle (x : ℕ) (A : Finset ℕ) : toggle x (toggle x A) = A := by
  ext y
  by_cases h : y = x <;> simp [mem_toggle, h]

private theorem toggle_parity (x : ℕ) (A : Finset ℕ) :
    (toggle x A).card % 2 = 1 - A.card % 2 := by
  by_cases h : x ∈ A
  · have hc := card_erase_add_one h
    simp only [toggle, ite_eq_left h]
    omega
  · rw [toggle, ite_eq_right h, card_insert_of_notMem h]
    omega

/-- An ordered split of a fixed set, allowing empty sets on either side. -/
structure Split (u : Finset ℕ) (parity : ℕ) where
  left : Finset ℕ
  right : Finset ℕ
  disjoint : Disjoint left right
  union_eq : left ∪ right = u
  left_parity : left.card % 2 = parity
  right_parity : right.card % 2 = parity

@[ext] theorem Split.ext {u : Finset ℕ} {p : ℕ} {A B : Split u p}
    (hl : A.left = B.left) (hr : A.right = B.right) : A = B := by
  cases A
  cases B
  cases hl
  cases hr
  rfl

private def flip {u : Finset ℕ} {p : ℕ} {x : ℕ} (hx : x ∈ u) (A : Split u p) :
    Split u (1 - p) where
  left := toggle x A.left
  right := toggle x A.right
  disjoint := by
    rw [Finset.disjoint_left]
    intro y hl hr
    have hd := Finset.disjoint_left.mp A.disjoint
    by_cases h : y = x
    · subst y
      simp [mem_toggle] at hl hr
      rw [← A.union_eq, mem_union] at hx
      exact hx.elim hl hr
    · simp only [mem_toggle, ite_eq_right h] at hl hr
      exact hd hl hr
  union_eq := by
    ext y
    have hrear : y ∈ u ↔ y ∈ A.left ∨ y ∈ A.right := by
      conv_lhs => rw [← A.union_eq]
      exact mem_union
    simp only [mem_union, mem_toggle, hrear]
    by_cases h : y = x
    · subst y
      have h₁ : x ∈ A.left ∨ x ∈ A.right := hrear.mp hx
      have h₂ : x ∈ A.left → x ∈ A.right → False := fun hl hr =>
        Finset.disjoint_left.mp A.disjoint hl hr
      simp only [ite_true]
      tauto
    · simp only [ite_eq_right h]
  left_parity := by rw [toggle_parity, A.left_parity]
  right_parity := by rw [toggle_parity, A.right_parity]

/-- Move the least label of the union to the other side. The two sides keep
their order, and the same move recovers the original split. -/
private def evenOddSplit {u : Finset ℕ} (hu : u.Nonempty) : Split u 0 ≃ Split u 1 where
  toFun := flip (min'_mem u hu)
  invFun := flip (min'_mem u hu)
  left_inv _A := Split.ext (toggle_toggle _ _) (toggle_toggle _ _)
  right_inv _A := Split.ext (toggle_toggle _ _) (toggle_toggle _ _)

/-- Delete an entire block. The other blocks retain their original labels. -/
def eraseBlock {s : Finset ℕ} (P : Blocks s) {A : Finset ℕ} (hA : A ∈ P.parts) :
    Blocks (s \ A) :=
  P.ofSubset (erase_subset A P.parts) (by
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_sdiff, mem_erase]
    constructor
    · rintro ⟨B, ⟨hne, hB⟩, hx⟩
      exact ⟨P.subset hB hx, fun hxA => hne (P.eq_of_mem_parts hB hA hx hxA)⟩
    · rintro ⟨hxs, hxA⟩
      obtain ⟨B, hB, hx⟩ := P.exists_mem hxs
      exact ⟨B, ⟨fun he => hxA (he ▸ hx), hB⟩, hx⟩)

@[simp] theorem eraseBlock_parts {s : Finset ℕ} (P : Blocks s) {A : Finset ℕ}
    (hA : A ∈ P.parts) : (eraseBlock P hA).parts = P.parts.erase A := rfl

/-- Add an occupied block back to its complement. -/
def addBlock {s A : Finset ℕ} (Q : Blocks (s \ A)) (hA : A ⊆ s) (hn : A ≠ ∅) :
    Blocks s :=
  Q.extend hn disjoint_sdiff_self_left (by rw [sup_comm]; exact sup_sdiff_cancel_right hA)

@[simp] theorem addBlock_parts {s A : Finset ℕ} (Q : Blocks (s \ A))
    (hA : A ⊆ s) (hn : A ≠ ∅) : (addBlock Q hA hn).parts = insert A Q.parts := rfl

theorem not_mem_complement_parts {s A : Finset ℕ} (Q : Blocks (s \ A))
    (hn : A ≠ ∅) : A ∉ Q.parts := by
  intro h
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hn
  exact (mem_sdiff.mp (Q.subset h hx)).2 hx

/-- The ordered pair may repeat a block. -/
abbrev Marked (s : Finset ℕ) (k : ℕ) :=
  Σ P : OddPartitions s k, {A // A ∈ P.val.parts} × {B // B ∈ P.val.parts}

theorem odd_nonempty {A : Finset ℕ} (h : A.card % 2 = 1) : A ≠ ∅ := by
  rintro rfl
  simp at h

/-- Remove two distinct blocks and retain the partition of their complement. -/
private def erasePair {s : Finset ℕ} (P : Blocks s) {A B : Finset ℕ}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hne : A ≠ B) : Blocks (s \ (A ∪ B)) :=
  ((eraseBlock P hA).ofSubset (erase_subset B _) (by
    have h : B ∈ (eraseBlock P hA).parts := mem_erase.mpr ⟨hne.symm, hB⟩
    have he := (eraseBlock (eraseBlock P hA) h).sup_parts
    simpa [sdiff_sdiff] using he) : Blocks (s \ (A ∪ B)))

@[simp] theorem erasePair_parts {s : Finset ℕ} (P : Blocks s) {A B : Finset ℕ}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hne : A ≠ B) :
    (erasePair P hA hB hne).parts = (P.parts.erase A).erase B := rfl

/-- Install two nonempty disjoint blocks in the complement of their union. -/
private def addPair {s u A B : Finset ℕ} (Q : Blocks (s \ u)) (hu : u ⊆ s)
    (hU : A ∪ B = u) (hd : Disjoint A B) (ha : A ≠ ∅) (hb : B ≠ ∅) :
    Blocks s := by
  have hAs : A ⊆ s := fun _ hx => hu (hU ▸ mem_union_left _ hx)
  have hBsA : B ⊆ s \ A := fun _ hx =>
    mem_sdiff.mpr ⟨hu (hU ▸ mem_union_right _ hx), fun hy => disjoint_left.mp hd hy hx⟩
  exact addBlock (addBlock (Q.copy (by rw [← hU, sdiff_sdiff]; rfl)) hBsA hb) hAs ha

@[simp] theorem addPair_parts {s u A B : Finset ℕ} (Q : Blocks (s \ u)) (hu : u ⊆ s)
    (hU : A ∪ B = u) (hd : Disjoint A B) (ha : A ≠ ∅) (hb : B ≠ ∅) :
    (addPair Q hu hU hd ha hb).parts = insert A (insert B Q.parts) := rfl

theorem left_ne_right {A B : Finset ℕ} (hd : Disjoint A B) (ha : A ≠ ∅) : A ≠ B :=
  fun h => ha (disjoint_self.mp (h ▸ hd))

private theorem not_mem_complement_of_subset {s u A : Finset ℕ}
    (Q : Blocks (s \ u)) (ha : A ≠ ∅) (hAu : A ⊆ u) : A ∉ Q.parts := by
  intro h
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr ha
  exact (mem_sdiff.mp (Q.subset h hx)).2 (hAu hx)

private theorem addPair_card {s u A B : Finset ℕ} (Q : Blocks (s \ u)) (hu : u ⊆ s)
    (hU : A ∪ B = u) (hd : Disjoint A B) (ha : A ≠ ∅) (hb : B ≠ ∅) :
    (addPair Q hu hU hd ha hb).parts.card = Q.parts.card + 2 := by
  have hAu : A ⊆ u := hU ▸ subset_union_left
  have hBu : B ⊆ u := hU ▸ subset_union_right
  have hnA := not_mem_complement_of_subset Q ha hAu
  have hnB := not_mem_complement_of_subset Q hb hBu
  rw [addPair_parts, card_insert_of_notMem, card_insert_of_notMem hnB]
  simp [left_ne_right hd ha, hnA]

theorem erasing_inserted_pair {A B : Finset ℕ} {parts : Finset (Finset ℕ)}
    (hne : A ≠ B) (ha : A ∉ parts) (hb : B ∉ parts) :
    ((insert A (insert B parts)).erase A).erase B = parts := by
  rw [erase_insert (by simp [hne, ha]), erase_insert hb]

theorem reinserting_erased_pair {A B : Finset ℕ} {parts : Finset (Finset ℕ)}
    (hA : A ∈ parts) (hB : B ∈ parts) (hne : A ≠ B) :
    insert A (insert B ((parts.erase A).erase B)) = parts := by
  rw [insert_erase (mem_erase.mpr ⟨hne.symm, hB⟩), insert_erase hA]

abbrev DistinctMarked (s : Finset ℕ) (k : ℕ) :=
  {M : Marked s k // M.2.1.val ≠ M.2.2.val}

/-- The union of the marked odd blocks, the partition off that union, and
an ordered even split of the union. Empty halves of the split are allowed. -/
abbrev EvenSplitFrame (s : Finset ℕ) (k : ℕ) :=
  Σ u : {u : Finset ℕ // u ⊆ s ∧ u.Nonempty}, OddPartitions (s \ u.val) k × Split u.val 0

def eraseOddPair {s : Finset ℕ} {k : ℕ} (P : OddPartitions s (k + 2))
    {A B : Finset ℕ} (hA : A ∈ P.val.parts) (hB : B ∈ P.val.parts) (hne : A ≠ B) :
    OddPartitions (s \ (A ∪ B)) k := by
  refine ⟨erasePair P.val hA hB hne, ?_, ?_⟩
  · rw [erasePair_parts]
    have h₁ := card_erase_add_one hA
    have h₂ := card_erase_add_one (mem_erase.mpr ⟨hne.symm, hB⟩)
    have h₃ := P.property.1
    omega
  · intro D hD
    exact P.property.2 D (mem_of_mem_erase (mem_of_mem_erase hD))

def addOddPair {s u : Finset ℕ} {k : ℕ} (Q : OddPartitions (s \ u) k)
    (hu : u ⊆ s) (O : Split u 1) : DistinctMarked s (k + 2) := by
  have hA := odd_nonempty O.left_parity
  have hB := odd_nonempty O.right_parity
  let P := addPair Q.val hu O.union_eq O.disjoint hA hB
  have hparts : P.parts = insert O.left (insert O.right Q.val.parts) := rfl
  have hcard : P.parts.card = k + 2 := by
    change (addPair _ _ _ _ _ _).parts.card = _
    rw [addPair_card, Q.property.1]
  refine ⟨⟨⟨P, hcard, ?_⟩, ⟨O.left, by simp [hparts]⟩, ⟨O.right, by simp [hparts]⟩⟩,
    left_ne_right O.disjoint hA⟩
  intro D hD
  rw [hparts, mem_insert, mem_insert] at hD
  rcases hD with rfl | rfl | hD
  · exact O.left_parity
  · exact O.right_parity
  · exact Q.property.2 D hD

private def toEvenFrame {s : Finset ℕ} {k : ℕ} (M : DistinctMarked s (k + 2)) :
    EvenSplitFrame s k := by
  rcases M with ⟨⟨P, ⟨A, hA⟩, ⟨B, hB⟩⟩, hne⟩
  have hAu : A ⊆ s := P.val.subset hA
  have hBu : B ⊆ s := P.val.subset hB
  have hn : (A ∪ B).Nonempty := by
    obtain ⟨x, hx⟩ := P.val.nonempty_of_mem_parts hA
    exact ⟨x, mem_union_left _ hx⟩
  exact ⟨⟨A ∪ B, union_subset hAu hBu, hn⟩, eraseOddPair P hA hB hne,
    (evenOddSplit hn).symm ⟨A, B, P.val.disjoint hA hB hne, rfl,
      P.property.2 A hA, P.property.2 B hB⟩⟩

private def fromEvenFrame {s : Finset ℕ} {k : ℕ} (M : EvenSplitFrame s k) :
    DistinctMarked s (k + 2) :=
  addOddPair M.2.1 M.1.property.1 (evenOddSplit M.1.property.2 M.2.2)

theorem marked_ext {s : Finset ℕ} {k : ℕ} {M N : Marked s k}
    (hp : M.1.val.parts = N.1.val.parts)
    (ha : M.2.1.val = N.2.1.val) (hb : M.2.2.val = N.2.2.val) : M = N := by
  rcases M with ⟨P, A, B⟩
  rcases N with ⟨Q, C, D⟩
  have hPQ : P = Q := Subtype.ext (Finpartition.ext hp)
  subst Q
  exact congrArg (Sigma.mk P) (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

private theorem frame_ext {s : Finset ℕ} {k : ℕ} {M N : EvenSplitFrame s k}
    (hu : M.1.val = N.1.val) (hp : M.2.1.val.parts = N.2.1.val.parts)
    (ha : M.2.2.left = N.2.2.left) (hb : M.2.2.right = N.2.2.right) : M = N := by
  rcases M with ⟨u, P, A⟩
  rcases N with ⟨v, Q, B⟩
  have huv : u = v := Subtype.ext hu
  subst v
  exact congrArg (Sigma.mk u)
    (Prod.ext (Subtype.ext (Finpartition.ext hp)) (Split.ext ha hb))

private theorem from_toEvenFrame {s : Finset ℕ} {k : ℕ} (M : DistinctMarked s (k + 2)) :
    fromEvenFrame (toEvenFrame M) = M := by
  rcases M with ⟨⟨P, ⟨A, hA⟩, ⟨B, hB⟩⟩, hne⟩
  apply Subtype.ext
  have hflip := (evenOddSplit (u := A ∪ B)
    (by
      obtain ⟨x, hx⟩ := P.val.nonempty_of_mem_parts hA
      exact ⟨x, mem_union_left _ hx⟩)).apply_symm_apply
      (⟨A, B, P.val.disjoint hA hB hne, rfl,
        P.property.2 A hA, P.property.2 B hB⟩ : Split (A ∪ B) 1)
  have hleft := congrArg Split.left hflip
  have hright := congrArg Split.right hflip
  apply marked_ext
  · dsimp only [fromEvenFrame, toEvenFrame, addOddPair, eraseOddPair]
    rw [addPair_parts, erasePair_parts, hleft, hright]
    exact reinserting_erased_pair hA hB hne
  · exact hleft
  · exact hright

private theorem to_fromEvenFrame {s : Finset ℕ} {k : ℕ} (M : EvenSplitFrame s k) :
    toEvenFrame (fromEvenFrame M) = M := by
  rcases M with ⟨⟨u, hu, hn⟩, Q, E⟩
  let O := evenOddSplit hn E
  have hAu : O.left ⊆ u := fun _ hx => by
    have h := mem_union_left O.right hx
    rwa [O.union_eq] at h
  have hBu : O.right ⊆ u := fun _ hx => by
    have h := mem_union_right O.left hx
    rwa [O.union_eq] at h
  have hUn : (O.left ∪ O.right).Nonempty := by
    rw [O.union_eq]
    exact hn
  apply frame_ext
  · exact O.union_eq
  · dsimp only [fromEvenFrame, toEvenFrame, addOddPair, eraseOddPair]
    change ((insert O.left (insert O.right Q.val.parts)).erase O.left).erase O.right = Q.val.parts
    exact erasing_inserted_pair (left_ne_right O.disjoint (odd_nonempty O.left_parity))
      (not_mem_complement_of_subset Q.val (odd_nonempty O.left_parity) hAu)
      (not_mem_complement_of_subset Q.val (odd_nonempty O.right_parity) hBu)
  · change (toggle ((O.left ∪ O.right).min' hUn) O.left) = E.left
    have he : (O.left ∪ O.right).min' hUn = u.min' hn := by simp [O.union_eq]
    rw [he]
    exact congrArg Split.left ((evenOddSplit hn).symm_apply_apply E)
  · change (toggle ((O.left ∪ O.right).min' hUn) O.right) = E.right
    have he : (O.left ∪ O.right).min' hUn = u.min' hn := by simp [O.union_eq]
    rw [he]
    exact congrArg Split.right ((evenOddSplit hn).symm_apply_apply E)

/-- The least-label transfer on an actual partition, with the complementary
partition and both ordered block positions preserved. -/
def distinctMarkedEquiv (s : Finset ℕ) (k : ℕ) :
    DistinctMarked s (k + 2) ≃ EvenSplitFrame s k where
  toFun := toEvenFrame
  invFun := fromEvenFrame
  left_inv := from_toEvenFrame
  right_inv := to_fromEvenFrame


theorem beforeMin_iff {B : Finset ℕ} (hB : B.Nonempty) (a : ℕ) :
    (B.filter fun b => b < a).Nonempty ↔ B.min' hB < a := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hb, hba⟩ := mem_filter.mp hb
    exact lt_of_le_of_lt (min'_le _ _ hb) hba
  · intro h
    exact ⟨B.min' hB, mem_filter.mpr ⟨min'_mem _ _, h⟩⟩

private theorem min_le_bound {n : ℕ} (P : Blocks (range n)) {A : Finset ℕ} (hA : A ∈ P.parts) :
    A.min' (P.nonempty_of_mem_parts hA) < n :=
  mem_range.mp (P.subset hA (min'_mem _ _))

theorem min_injective {s : Finset ℕ} (P : Blocks s) {A B : Finset ℕ}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts)
    (h : A.min' (P.nonempty_of_mem_parts hA) = B.min' (P.nonempty_of_mem_parts hB)) :
    A = B := P.eq_of_mem_parts hA hB (min'_mem _ _) (h.symm ▸ min'_mem _ _)

private theorem index_last {s : Finset ℕ} (P : Blocks s) {A : Finset ℕ}
    (hA : A ∈ P.parts)
    (hlast : ∀ B, (hB : B ∈ P.parts) →
      B.min' (P.nonempty_of_mem_parts hB) ≤ A.min' (P.nonempty_of_mem_parts hA)) :
    blockIndex P (A.min' (P.nonempty_of_mem_parts hA)) = P.parts.card - 1 := by
  have hh : (P.parts.filter fun B =>
        (B.filter fun b => b < A.min' (P.nonempty_of_mem_parts hA)).Nonempty) =
      P.parts.erase A := by
    ext B
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hB, h⟩
      exact ⟨fun he => by
        subst B
        exact (lt_irrefl _) ((beforeMin_iff (P.nonempty_of_mem_parts hA) _).mp h), hB⟩
    · rintro ⟨hne, hB⟩
      exact ⟨hB, (beforeMin_iff _ _).mpr (lt_of_le_of_ne (hlast B hB)
        (fun he => hne (min_injective P hB hA he)))⟩
  rw [blockIndex, hh, card_erase_of_mem hA]

/-- For positive block count, the parity of the actual tail is exactly the
parity of the excess, under the paper's minimum condition. -/
theorem tail_iff_even_excess {m r : ℕ} (P : LiteralTarget m r) (hr : 0 < r) :
    EvenTail P.val ↔ m % 2 = 0 := by
  have parity_at_last : ∀ A, (hA : A ∈ P.val.parts) →
      (∀ B, (hB : B ∈ P.val.parts) →
        B.min' (P.val.nonempty_of_mem_parts hB) ≤ A.min' (P.val.nonempty_of_mem_parts hA)) →
      (m + r - 1 - A.min' (P.val.nonempty_of_mem_parts hA)) % 2 = m % 2 := by
    intro A hA hl
    have hp := P.property.2 A hA
    rw [index_last P.val hA hl, P.property.1] at hp
    have hlt := min_le_bound P.val hA
    omega
  refine ⟨?_, fun hm A hA hl => (parity_at_last A hA hl).trans hm⟩
  intro H
  let f : P.val.parts → ℕ := fun B => B.val.min' (P.val.nonempty_of_mem_parts B.property)
  have hn : P.val.parts.attach.Nonempty := by
    rw [← card_pos, card_attach, P.property.1]
    exact hr
  obtain ⟨A, _, hmax⟩ := exists_max_image P.val.parts.attach f hn
  have ha := fun B hB => hmax ⟨B, hB⟩ (mem_attach _ _)
  exact (parity_at_last A.val A.property ha).symm.trans (H A.val A.property ha)

private theorem corrected_odd_excess_empty (m r : ℕ) (hm : m % 2 = 1) :
    IsEmpty (Target m r) :=
  ⟨fun P => by
    by_cases hr : r = 0
    · subst r
      exact (target_zero_blocks_empty m (by omega)).false P.val
    · have h0 := (tail_iff_even_excess P.val (Nat.pos_of_ne_zero hr)).mp P.property
      omega⟩

/-- With even excess the corrected target and the paper's target coincide. -/
def evenTailEquivLiteral (m r : ℕ) (hm : m % 2 = 0) : Target m r ≃ LiteralTarget m r where
  toFun := Subtype.val
  invFun P := ⟨P, by
    intro A hA hlast
    have hr : 0 < r := P.property.1 ▸ card_pos.mpr ⟨A, hA⟩
    exact (tail_iff_even_excess P hr).mpr hm A hA hlast⟩
  left_inv _ := rfl
  right_inv _ := rfl


private theorem card_eq_ground {s : Finset ℕ} (P : Blocks s) (hc : P.parts.card = s.card) :
    P = ⊥ := by
  have hOne : ∀ A ∈ P.parts, A.card = 1 := by
    intro A hA
    have hpos := card_pos.mpr (P.nonempty_of_mem_parts hA)
    by_contra hne
    have hlt : (∑ B ∈ P.parts, (1 : ℕ)) < ∑ B ∈ P.parts, B.card :=
      sum_lt_sum (fun B hB => card_pos.mpr (P.nonempty_of_mem_parts hB))
        ⟨A, hA, by omega⟩
    simp [P.sum_card_parts, hc] at hlt
  apply Finpartition.ext
  ext A
  constructor
  · intro hA
    obtain ⟨x, rfl⟩ := card_eq_one.mp (hOne A hA)
    exact Finpartition.mem_bot_iff.mpr ⟨x, P.subset hA (mem_singleton_self _), rfl⟩
  · intro hA
    obtain ⟨x, hx, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    obtain ⟨B, hB, hxB⟩ := P.exists_mem hx
    obtain ⟨y, rfl⟩ := card_eq_one.mp (hOne B hB)
    rwa [mem_singleton.mp hxB]

private theorem discrete_minimum_parity (r : ℕ) :
    MinimumParity (⊥ : Blocks (range r)) := by
  intro A hA
  obtain ⟨a, ha, rfl⟩ := Finpartition.mem_bot_iff.mp hA
  have hmin : ({a} : Finset ℕ).min' (Finpartition.nonempty_of_mem_parts _ hA) = a :=
    mem_singleton.mp (min'_mem _ _)
  rw [hmin]
  have hf : ((⊥ : Blocks (range r)).parts.filter fun B =>
    (B.filter fun b => b < a).Nonempty) = (⊥ : Blocks (range a)).parts := by
    ext B
    rw [mem_filter, Finpartition.mem_bot_iff]
    constructor
    · rintro ⟨⟨b, _, rfl⟩, hb⟩
      obtain ⟨c, hc⟩ := hb
      obtain ⟨hcb, hca⟩ := mem_filter.mp hc
      exact Finpartition.mem_bot_iff.mpr ⟨b,
        mem_range.mpr ((mem_singleton.mp hcb) ▸ hca), rfl⟩
    · intro hB
      obtain ⟨b, hb, rfl⟩ := Finpartition.mem_bot_iff.mp hB
      have hba := mem_range.mp hb
      exact ⟨⟨b, mem_range.mpr (hba.trans (mem_range.mp ha)), rfl⟩,
        ⟨b, mem_filter.mpr ⟨mem_singleton_self _, hba⟩⟩⟩
  rw [blockIndex, hf, Finpartition.card_bot, card_range]

/-- With no excess every block is a singleton and the bit string is empty. -/
private def zeroExcessLiteralEquiv (r : ℕ) : Source 0 r ≃ LiteralTarget 0 r × (Fin 0 → Bool) := by
  let S : Source 0 r := ⟨⊥, by simp, by
    intro A hA
    obtain ⟨_, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    simp⟩
  let T : LiteralTarget 0 r := ⟨⊥, by simp,
    (Eq.ndrec (motive := fun n => MinimumParity (⊥ : Blocks (range n)))
      (discrete_minimum_parity r) (Nat.zero_add r).symm)⟩
  refine ⟨fun _ => (T, Fin.elim0), fun _ => S, ?_, ?_⟩
  · intro P
    apply Subtype.ext
    exact (card_eq_ground P.val (by simpa using P.property.1)).symm
  · intro P
    apply Prod.ext
    · apply Subtype.ext
      exact (card_eq_ground P.1.val (by simpa using P.1.property.1)).symm
    · funext i
      exact i.elim0

def zeroExcessEquiv (r : ℕ) : Source 0 r ≃ Target 0 r × (Fin 0 → Bool) :=
  (zeroExcessLiteralEquiv r).trans ((evenTailEquivLiteral 0 r rfl).symm.prodCongr (Equiv.refl _))

private def emptyEquiv {A B : Type} (ha : IsEmpty A) (hb : IsEmpty B) : A ≃ B where
  toFun a := (ha.false a).elim
  invFun b := (hb.false b).elim
  left_inv a := (ha.false a).elim
  right_inv b := (hb.false b).elim

/-- The literal target first fails when there are three source labels. -/
theorem literal_counterexample_minimal (m r : ℕ) (hsize : m + 2 * r < 3) :
    Nonempty (Source m r ≃ LiteralTarget m r × (Fin m → Bool)) := by
  by_cases hm : m = 0
  · subst m
    exact ⟨zeroExcessLiteralEquiv r⟩
  · have hr : r = 0 := by omega
    subst r
    exact ⟨emptyEquiv (source_zero_blocks_empty m (by omega))
      ⟨fun P => (target_zero_blocks_empty m (by omega)).false P.1⟩⟩

def oddExcessEquiv (m r : ℕ) (hm : m % 2 = 1) :
    Source m r ≃ Target m r × (Fin m → Bool) :=
  emptyEquiv (odd_excess_empty m r hm) ⟨fun P => (corrected_odd_excess_empty m r hm).false P.1⟩

def zeroBlocksEquiv (m : ℕ) : Source m 0 ≃ Target m 0 × (Fin m → Bool) := by
  by_cases h : m = 0
  · subst m
    exact zeroExcessEquiv 0
  · exact emptyEquiv (source_zero_blocks_empty m (by omega))
      ⟨fun P => (target_zero_blocks_empty m (by omega)).false P.1.val⟩

/-- Enumerate the actual blocks in increasing order of their minimum. -/
private def blockOrder {s : Finset ℕ} {k : ℕ} (P : Blocks s) (hcard : P.parts.card = k) :
    P.parts ≃ Fin k := by
  let minima : P.parts ↪ ℕ :=
    ⟨fun A => A.val.min' (P.nonempty_of_mem_parts A.property),
      fun A B h => Subtype.ext (min_injective P A.property B.property h)⟩
  let image := P.parts.attach.map minima
  have hsize : image.card = k := by simp [image, hcard]
  have hin (n : image) : n.val ∈ s := by
    obtain ⟨A, _, he⟩ := mem_map.mp n.property
    rw [← he]
    exact P.subset A.property (min'_mem A.val (P.nonempty_of_mem_parts A.property))
  let e : P.parts ≃ image :=
    { toFun := fun A => ⟨minima A, mem_map.mpr ⟨A, mem_attach _ _, rfl⟩⟩
      invFun := fun n => ⟨P.part n.val, P.part_mem.mpr (hin n)⟩
      left_inv := fun A => Subtype.ext
        (P.part_eq_of_mem A.property (min'_mem A.val (P.nonempty_of_mem_parts A.property)))
      right_inv := fun n => Subtype.ext (by
        obtain ⟨A, _, he⟩ := mem_map.mp n.property
        have h : P.part n.val = A.val := by
          rw [← he]
          exact P.part_eq_of_mem A.property (min'_mem A.val (P.nonempty_of_mem_parts A.property))
        have hm : (⟨P.part n.val, P.part_mem.mpr (hin n)⟩ : P.parts) = A := Subtype.ext h
        exact (congrArg minima hm).trans he) }
  exact e.trans (image.orderIsoOfFin hsize).symm.toEquiv

/-- One choice of an old block is an alphabet letter and one bit. -/
private def blockLetterEquiv (r : ℕ) : Fin (2 * r) ≃ Fin r × Bool := by
  have he : 2 * r = r * 2 := Nat.mul_comm _ _
  let bit : Fin 2 ≃ Bool :=
    { toFun := fun x => decide (x.val = 1)
      invFun := fun x => if x then 1 else 0
      left_inv := by
        intro x
        apply Fin.ext
        have hx : x.val = 0 ∨ x.val = 1 := by omega
        rcases hx with h | h <;> simp [h]
      right_inv := by intro b; cases b <;> decide }
  exact (finCongr he).trans ((finProdFinEquiv (m := r) (n := 2)).symm.trans ((Equiv.refl _).prodCongr bit))

/-- An ordered pair of actual old blocks gives two letters and two bits.
The diagonal corresponds to choosing the same old block twice. -/
def markedLettersEquiv (s : Finset ℕ) (r : ℕ) :
    Marked s (2 * r) ≃ OddPartitions s (2 * r) × ((Fin r × Bool) × (Fin r × Bool)) where
  toFun M := by
    let e := (blockOrder M.1.val M.1.property.1).trans (blockLetterEquiv r)
    exact (M.1, e M.2.1, e M.2.2)
  invFun M := by
    let e := (blockOrder M.1.val M.1.property.1).trans (blockLetterEquiv r)
    exact ⟨M.1, e.symm M.2.1, e.symm M.2.2⟩
  left_inv := by
    rintro ⟨P, A, B⟩
    simp
  right_inv := by
    rintro ⟨P, a, b⟩
    simp

/-- The literal fiber requirement with minima parity alone. -/
def LiteralUniformFibers (m r : ℕ) : Prop :=
  ∃ f : Source m r → LiteralTarget m r,
    ∀ P : LiteralTarget m r, Nat.card {Q : Source m r // f Q = P} = 2 ^ m

end D5.S3.Combinatorics.Partitions.OddBlocks.Fibers
