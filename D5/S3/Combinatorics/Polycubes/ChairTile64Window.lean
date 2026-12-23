/- GID: D5/S3/Combinatorics/Polycubes/ChairTile64Window
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ChairTile64Window
   mirror-E: none(waiver:chairtile64-window-roundtrip)
   anchors: []
   utility: none
   digest: Extraction and deposit compose to the identity on bytes and to the window mask on tile words. -/

import Init.Data.BitVec.Lemmas
import Init.Data.List.OfFn
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace ChairTile64Window

/-- The window position of a byte bit in low-x, then y, then z order. -/
def position (k : Fin 8) : Fin 64 :=
  ⟨42 + k.val % 2 + 4 * (k.val / 2 % 2) + 16 * (k.val / 4), by omega⟩

private def byteIndices : List (Fin 8) := List.ofFn id

private def pack {n : Nat} (bit : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn bit)).cast List.length_ofFn

private theorem read_pack {n : Nat} (bit : Fin n → Bool) (i : Fin n) :
    (pack bit).getLsbD i.val = bit i := by
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_eq_left, Option.getD_some]

/-- Gather the eight window positions into consecutive bits. -/
def pext (word : BitVec 64) : BitVec 8 :=
  pack fun k => word.getLsbD (position k).val

/-- Scatter the byte into the window positions, setting all other bits to zero. -/
def pdep (byte : BitVec 8) : BitVec 64 :=
  pack fun i => byteIndices.any fun k => position k == i && byte.getLsbD k.val

private theorem position_inj (j k : Fin 8) (h : position j = position k) : j = k := by
  have all : ∀ a b : Fin 8, position a = position b → a = b := by decide +kernel
  exact all j k h

/-- The mask of the eight selected sites in the tile. -/
def windowMask : BitVec 64 := 0xCC00CC0000000000

private theorem position_mask (i : Fin 64) :
    windowMask.getLsbD i.val = true ↔
      ∃ k : Fin 8, position k = i := by
  have all : ∀ j : Fin 64,
      windowMask.getLsbD j.val = true ↔
        ∃ k : Fin 8, position k = j := by decide +kernel
  exact all i

private theorem pdep_true (byte : BitVec 8) (i : Fin 64) :
    (pdep byte).getLsbD i.val = true ↔
      ∃ k : Fin 8, position k = i ∧ byte.getLsbD k.val = true := by
  rw [pdep, read_pack, List.any_eq_true]
  simp only [byteIndices, List.mem_ofFn, id_eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨k, _, hpos, hbit⟩
    exact ⟨k, hpos, hbit⟩
  · rintro ⟨k, hpos, hbit⟩
    exact ⟨k, ⟨k, rfl⟩, hpos, hbit⟩

/-- Extracting a deposited byte recovers the byte. -/
theorem pext_pdep (byte : BitVec 8) : pext (pdep byte) = byte := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  let k : Fin 8 := ⟨i, hi⟩
  change (pext (pdep byte)).getLsbD k.val = byte.getLsbD k.val
  rw [Bool.eq_iff_iff, pext, read_pack, pdep_true]
  constructor
  · rintro ⟨j, hj, hbit⟩
    simpa [position_inj j k hj] using hbit
  · intro hbit
    exact ⟨k, rfl, hbit⟩

/-- Depositing the extraction from an arbitrary word keeps precisely the window. -/
theorem pdep_pext (word : BitVec 64) :
    pdep (pext word) = (word &&& windowMask) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  let j : Fin 64 := ⟨i, hi⟩
  change (pdep (pext word)).getLsbD j.val =
    (word &&& windowMask).getLsbD j.val
  rw [Bool.eq_iff_iff, pdep_true, BitVec.getLsbD_and, Bool.and_eq_true, position_mask]
  constructor
  · rintro ⟨k, hpos, hk⟩
    rw [pext, read_pack, hpos] at hk
    exact ⟨hk, k, hpos⟩
  · rintro ⟨hiBit, k, hpos⟩
    refine ⟨k, hpos, ?_⟩
    rwa [pext, read_pack, hpos]

end ChairTile64Window
