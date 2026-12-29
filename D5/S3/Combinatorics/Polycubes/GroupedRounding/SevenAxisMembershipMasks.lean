/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisMembershipMasks
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equality of packed membership signatures is pointwise equality on the cover. -/
import Mathlib.Tactic
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateCore

/-! Equality of packed membership signatures is pointwise equality on the cover. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

namespace SevenPackedGroup

open Finset

def decode (mask : Nat) : Finset (Fin 7) :=
  univ.filter fun g => mask.testBit g.val

theorem column_exact : ∀ (g : Fin 7) (a : Fin 128),
    (columnMasks[g.val]!).testBit a.val = a.val.testBit g.val := by
  decide +kernel

theorem testBit_fold (p : ℕ → Bool) (xs : List ℕ) (acc i : ℕ) :
    (xs.foldl (fun n j => if p j then n ||| (1 <<< j) else n) acc).testBit i =
      (acc.testBit i || xs.any (fun j => p j && (j == i))) := by
  induction xs generalizing acc with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : p j = true
    · simp [h, Nat.shiftLeft_eq, Nat.testBit_two_pow, Bool.or_assoc, beq_eq_decide]
    · simp [h]

theorem build_mask_exact (p : Nat → Bool) (axis : Fin 7) :
    ((List.range 7).foldl (fun acc g => if p g then acc ||| (1 <<< g) else acc) 0).testBit axis.val =
      p axis.val := by
  rw [testBit_fold]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true_iff, beq_iff_eq]
  exact ⟨fun ⟨j, _, hp, eq⟩ => eq ▸ hp, fun h => ⟨axis.val, List.mem_range.mpr axis.isLt, h, rfl⟩⟩

theorem build_mask_bounded (p : Nat → Bool) :
    (List.range 7).foldl (fun acc g => if p g then acc ||| (1 <<< g) else acc) 0 < 128 := by
  apply Nat.lt_pow_two_of_testBit (n := 7)
  intro i hi
  rw [testBit_fold]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply List.any_eq_false.mpr
  intro g hg
  have lt := List.mem_range.mp hg
  simp [show g ≠ i by omega]

theorem signatures_exact (packed : Nat) (bound : packed < 2^128) (a b : Fin 7) :
    (packed &&& columnMasks[a.val]!) = (packed &&& columnMasks[b.val]!) ↔
      ∀ m : Fin 128, packed.testBit m.val = true → m.val.testBit a.val = m.val.testBit b.val := by
  constructor
  · intro equal m hit
    have bits := congrArg (fun bits => Nat.testBit bits m.val) equal
    simpa only [Nat.testBit_and, hit, Bool.true_and, column_exact] using bits
  · intro compare
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases inside : n < 128
    · let m : Fin 128 := ⟨n, inside⟩
      change (packed &&& columnMasks[a.val]!).testBit m.val =
        (packed &&& columnMasks[b.val]!).testBit m.val
      simp only [Nat.testBit_and, column_exact]
      cases hit : packed.testBit m.val with
      | false => rfl
      | true => simp [compare m hit]
    · have hit : packed.testBit n = false := Nat.testBit_lt_two_pow
        (bound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)))
      simp [hit]

theorem exceptional_mask_sound (packed : Nat) (bound : packed < 2^128) (axis j : Fin 7) :
    (packedGroup packed axis.val).testBit j.val = true ↔
      ∀ m : Fin 128, packed.testBit m.val = true → m.val.testBit axis.val = m.val.testBit j.val := by
  unfold packedGroup
  rw [build_mask_exact]
  exact beq_iff_eq.trans (eq_comm.trans (signatures_exact packed bound axis j))

theorem representative_mask_sound (packed : Nat) (bound : packed < 2^128) (axis j : Fin 7) :
    let signatures := columnMasks.map (fun column => column &&& packed)
    (ordinaryMask signatures axis.val).testBit j.val = true →
      ∃ m : Fin 128, packed.testBit m.val = true ∧ m.val.testBit axis.val ≠ m.val.testBit j.val := by
  classical
  intro signatures kept
  unfold ordinaryMask at kept
  rw [build_mask_exact] at kept
  have neq : signatures[j.val]?.getD 0 ≠ signatures[axis.val]?.getD 0 := by
    simpa using (Bool.and_eq_true_iff.mp kept).1
  have get (g : Fin 7) : signatures[g.val]?.getD 0 = packed &&& columnMasks[g.val]! := by
    have limits : columnMasks.size = 7 := rfl
    have inside : g.val < columnMasks.size := limits.symm ▸ g.isLt
    simp [signatures, getElem?_pos columnMasks g.val inside, getElem!_pos columnMasks g.val inside, Nat.and_comm]
  rw [get j, get axis] at neq
  have h : ¬ ∀ m : Fin 128, packed.testBit m.val = true → m.val.testBit axis.val = m.val.testBit j.val :=
    fun agrees => neq ((signatures_exact packed bound axis j).mpr agrees).symm
  push Not at h
  exact h

end SevenPackedGroup
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
