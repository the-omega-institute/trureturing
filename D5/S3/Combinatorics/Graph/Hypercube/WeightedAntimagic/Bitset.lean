/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Bitset
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Checker.solves_of_reordered_full; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk000.checked
   digest: Bitset union and scan expose a witness at every covered position. -/

import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Lemmas
import Init.Omega

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.CubeBitset

def full (width : Nat) : Nat := (2 ^ width) - 1

def union (items : List α) (mask : α → Nat) : Nat :=
  items.foldr (fun item rest => mask item ||| rest) 0

theorem test_union {items : List α} {mask : α → Nat} {i : Nat} :
    (union items mask).testBit i = true ↔ ∃ a ∈ items, (mask a).testBit i = true := by
  induction items with
  | nil => simp [union]
  | cons a as ih =>
    simp only [union, List.foldr_cons] at ih ⊢
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨b, hb, hh⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr hb, hh⟩
    · rintro ⟨b, rfl | hb, hh⟩
      · exact Or.inl hh
      · exact Or.inr ⟨b, hb, hh⟩

def block (width index payload : Nat) : Nat :=
  (payload &&& full width) <<< (width * index)

theorem test_block {width key index payload offset : Nat} (ho : offset < width) :
    (block width key payload).testBit (width * index + offset) = true ↔
      key = index ∧ payload.testBit offset = true := by
  rw [block, Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true]
  simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · rintro ⟨hstart, hp, hend⟩
    have hk : key = index := by
      rcases Nat.lt_trichotomy key index with h | h | h
      · have hm := Nat.mul_le_mul_left width (show key + 1 ≤ index by omega)
        rw [Nat.mul_succ] at hm
        omega
      · exact h
      · have hm := Nat.mul_le_mul_left width (show index + 1 ≤ key by omega)
        rw [Nat.mul_succ] at hm
        omega
    subst key
    have he : width * index + offset - width * index = offset := by omega
    exact ⟨rfl, he ▸ hp⟩
  · rintro ⟨rfl, hp⟩
    have he : width * key + offset - width * key = offset := by omega
    rw [he]
    exact ⟨by omega, hp, ho⟩

/-- An early-stopping union. The initial mask can already contain witnesses. -/
def scan (target : Nat) (mask : α → Nat) : List α → Nat → Nat
  | [], soFar => soFar
  | a :: as, soFar =>
    if soFar == target then soFar else scan target mask as (soFar ||| mask a)

theorem test_scan {target soFar i : Nat} {mask : α → Nat} {items : List α}
    (h : (scan target mask items soFar).testBit i = true) :
    soFar.testBit i = true ∨ ∃ a ∈ items, (mask a).testBit i = true := by
  induction items generalizing soFar with
  | nil => exact Or.inl h
  | cons a as ih =>
    by_cases hs : soFar == target
    · exact Or.inl (by simpa only [scan, ite_eq_left hs] using h)
    · simp only [scan, ite_eq_right hs] at h
      rcases ih h with hab | ⟨b, hb, hi⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at hab
        exact hab.imp_right fun ha => ⟨a, List.mem_cons_self, ha⟩
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hi⟩

theorem witness_of_full {width i : Nat} {mask : α → Nat} {items : List α}
    (checked : scan (full width) mask items 0 = full width) (hi : i < width) :
    ∃ a ∈ items, (mask a).testBit i = true := by
  have hb : (scan (full width) mask items 0).testBit i = true := by
    rw [checked]
    simp [full, hi]
  simpa only [Nat.zero_testBit, Bool.false_eq_true, false_or] using test_scan hb

#print axioms witness_of_full
#print axioms test_block

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.CubeBitset
