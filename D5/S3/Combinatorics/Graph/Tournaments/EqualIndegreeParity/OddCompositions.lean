/- GID: D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/OddCompositions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/OddCompositions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Odd compositions of a positive total inject Fibonacci-many boundary sets. -/

import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Fib.Basic

namespace EqualIndegreeParity

/-- Ordered compositions all of whose positive parts are odd. -/
abbrev OddComposition (m : ℕ) :=
  {c : Composition m // ∀ a ∈ c.blocks, a % 2 = 1}

namespace OddComposition

variable {m : ℕ}

private def ofBlocks (blocks : List ℕ) (hsum : blocks.sum = m)
    (hodd : ∀ a ∈ blocks, a % 2 = 1) : OddComposition m :=
  ⟨⟨blocks, fun ha => by have := hodd _ ha; omega, hsum⟩, hodd⟩

private theorem ext_blocks {a b : OddComposition m} (h : a.val.blocks = b.val.blocks) :
    a = b :=
  Subtype.ext (Composition.ext h)

private def ones (m : ℕ) : OddComposition m :=
  ⟨Composition.ones m, fun a ha => by
    rw [Composition.ones_blocks] at ha
    rw [List.eq_of_mem_replicate ha]⟩

private theorem card_small (hm : m ≤ 2) : Fintype.card (OddComposition m) = 1 := by
  let : Unique (OddComposition m) :=
    { default := ones m
      uniq := fun c => Subtype.ext (Composition.eq_ones_iff.mpr fun a ha => by
        have := c.val.blocks_le ha
        have := c.property a ha
        omega) }
  exact Fintype.card_unique

private def prependOne (c : OddComposition m) : OddComposition (m + 1) :=
  ofBlocks (1 :: c.val.blocks) (by simp [Nat.add_comm]) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · decide
    · exact c.property a ha)

private def addTwoToFirst (c : OddComposition (m + 1)) : OddComposition (m + 3) :=
  ofBlocks (c.val.blocks.modifyHead (· + 2)) (by
    have hsum := c.val.blocks_sum
    cases h : c.val.blocks with
    | nil => simp [h] at hsum
    | cons a tail =>
      simp only [h, List.sum_cons] at hsum
      simp only [List.modifyHead, List.sum_cons]
      omega) (by
    intro x hx
    cases h : c.val.blocks with
    | nil => simp [h, List.modifyHead] at hx
    | cons a tail =>
      simp only [h, List.modifyHead] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have := c.property a (by simp [h])
        omega
      · exact c.property x (by simp [h, hx]))

private def merge (m : ℕ) :
    OddComposition (m + 2) ⊕ OddComposition (m + 1) → OddComposition (m + 3) :=
  Sum.elim prependOne addTwoToFirst

private theorem merge_injective (m : ℕ) : Function.Injective (merge m) := by
  rintro (a | b) (c | d) h
  all_goals have hblocks := congrArg (fun e : OddComposition (m + 3) => e.val.blocks) h
  · change 1 :: a.val.blocks = 1 :: c.val.blocks at hblocks
    exact congrArg Sum.inl (ext_blocks (List.cons.inj hblocks).2)
  · change 1 :: a.val.blocks = d.val.blocks.modifyHead (· + 2) at hblocks
    cases hd : d.val.blocks with
    | nil => simp [hd, List.modifyHead] at hblocks
    | cons x tail =>
      simp only [hd, List.modifyHead] at hblocks
      have := (List.cons.inj hblocks).1
      omega
  · change b.val.blocks.modifyHead (· + 2) = 1 :: c.val.blocks at hblocks
    cases hb : b.val.blocks with
    | nil => simp [hb, List.modifyHead] at hblocks
    | cons x tail =>
      simp only [hb, List.modifyHead] at hblocks
      have := (List.cons.inj hblocks).1
      omega
  · change b.val.blocks.modifyHead (· + 2) = d.val.blocks.modifyHead (· + 2) at hblocks
    apply congrArg Sum.inr
    apply ext_blocks
    cases hb : b.val.blocks <;> cases hd : d.val.blocks <;>
      simp only [hb, hd, List.modifyHead] at hblocks
    · rfl
    · simp at hblocks
    · simp at hblocks
    · obtain ⟨hfirst, htail⟩ := List.cons.inj hblocks
      congr
      omega

private theorem merge_surjective (m : ℕ) : Function.Surjective (merge m) := by
  intro c
  have hsum := c.val.blocks_sum
  cases hc : c.val.blocks with
  | nil => simp [hc] at hsum
  | cons a tail =>
    simp only [hc, List.sum_cons] at hsum
    have ha := c.property a (by simp [hc])
    have htail : ∀ x ∈ tail, x % 2 = 1 :=
      fun x hx => c.property x (by simp [hc, hx])
    by_cases h : a = 1
    · subst a
      let d : OddComposition (m + 2) := ofBlocks tail (by omega) htail
      refine ⟨Sum.inl d, ext_blocks ?_⟩
      exact hc.symm
    · let d : OddComposition (m + 1) :=
        ofBlocks ((a - 2) :: tail) (by simp only [List.sum_cons]; omega) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact htail x hx)
      refine ⟨Sum.inr d, ext_blocks ?_⟩
      change (a - 2 + 2) :: tail = c.val.blocks
      rw [hc, Nat.sub_add_cancel (by omega : 2 ≤ a)]

/-- Removing an initial one, or subtracting two from a larger initial part. -/
private theorem card_add_three (m : ℕ) :
    Fintype.card (OddComposition (m + 3)) =
      Fintype.card (OddComposition (m + 2)) + Fintype.card (OddComposition (m + 1)) := by
  let split := Equiv.ofBijective (merge m) ⟨merge_injective m, merge_surjective m⟩
  rw [Fintype.card_congr split.symm, Fintype.card_sum]

private theorem card_eq_fib (m : ℕ) (hm : 0 < m) :
    Fintype.card (OddComposition m) = Nat.fib m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | _ | m
    · omega
    · exact (card_small (by decide)).trans Nat.fib_one.symm
    · exact (card_small (by decide)).trans Nat.fib_two.symm
    · rw [card_add_three m, ih (m + 2) (by omega) (by omega),
        ih (m + 1) (by omega) (by omega), Nat.fib_add_two (n := m + 1), Nat.add_comm]

/-- The increasing sequence of cumulative sums, including zero and the total. -/
def boundary (c : OddComposition m) : Fin (c.val.length + 1) ↪o Fin (m + 1) :=
  c.val.boundary

/-- The finset of cumulative sums. -/
def boundaries (c : OddComposition m) : Finset (Fin (m + 1)) :=
  c.val.boundaries

private theorem boundaries_injective : Function.Injective (boundaries (m := m)) := by
  intro a b h
  apply Subtype.ext
  apply (compositionEquiv m).injective
  exact CompositionAsSet.ext h

private theorem boundary_mod_two (c : OddComposition m) (i : Fin (c.val.length + 1)) :
    (c.boundary i).val % 2 = i.val % 2 := by
  have prefix_mod_two (j : ℕ) (hj : j ≤ c.val.length) :
      c.val.sizeUpTo j % 2 = j % 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < c.val.length := Nat.lt_of_succ_le hj
      have hb := c.property c.val.blocks[j] (List.getElem_mem hj')
      rw [c.val.sizeUpTo_succ hj']
      have := ih hj'.le
      omega
  exact prefix_mod_two i.val (Nat.le_of_lt_succ i.isLt)

theorem boundaries_card_odd (c : OddComposition m) (hm : m % 2 = 0) :
    c.boundaries.card % 2 = 1 := by
  have h := c.boundary_mod_two (Fin.last c.val.length)
  change (c.val.boundary (Fin.last c.val.length)).val % 2 = c.val.length % 2 at h
  rw [Composition.boundary_last, Fin.val_last] at h
  change c.val.boundaries.card % 2 = 1
  rw [c.val.card_boundaries_eq_succ_length]
  omega

theorem orderEmbOfFin_mod_two (c : OddComposition m) (i : Fin c.boundaries.card) :
    (c.boundaries.orderEmbOfFin rfl i).val % 2 = i.val % 2 := by
  let j : Fin (c.val.length + 1) := Fin.cast c.val.card_boundaries_eq_succ_length i
  have h := c.boundary_mod_two j
  change (c.val.boundary j).val % 2 = i.val % 2 at h
  rw [← c.val.orderEmbOfFin_boundaries] at h
  exact h

/-- Any finite family containing these boundary sets has at least Fibonacci size. -/
theorem fib_le_card_of_mem (family : Finset (Finset (Fin (m + 1))))
    (hmem : ∀ c : OddComposition m, c.boundaries ∈ family) :
    Nat.fib m ≤ family.card := by
  cases m with
  | zero => simp
  | succ m =>
    rw [← card_eq_fib (m + 1) (Nat.succ_pos m), ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn boundaries (fun c _ => hmem c)
      boundaries_injective.injOn

end OddComposition
end EqualIndegreeParity
