/- GID: D5/S3/Quantum/Schatten/NikiforovS6/Encoding
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/Encoding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fifteen bits encode every normalized core and five bits encode every normalized row. -/

import D5.S3.Quantum.Schatten.NikiforovS6.SpectralReduction
import Mathlib.Data.Nat.Bitwise

/-! Exhaustive bit encodings of normalized cores and normalized row types. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix

def packBits : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => Nat.bit (f 0) (packBits n (fun i => f i.succ))

theorem pack_bits_lt (n : ℕ) (f : Fin n → Bool) : packBits n f < 2^n := by
  induction n with
  | zero => change 0 < 1; decide
  | succ n ih =>
    have h := ih (fun i => f i.succ)
    rw [packBits, pow_succ]
    cases h0 : f 0
    · rw [Nat.bit_false]
      dsimp only
      omega
    · rw [Nat.bit_true]
      dsimp only
      omega

theorem testBit_pack_bits (n : ℕ) (f : Fin n → Bool) (i : Fin n) :
    (packBits n f).testBit i.val = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.testBit_bit_zero _ _
    · rw [packBits, Fin.val_succ, Nat.testBit_bit_succ, ih]

/-- The index of an independent entry in the lower-right five-by-five block. -/
def corePosition (i j : Fin 6) : Fin 15 :=
  ![![0, 0, 0, 0, 0, 0],
    ![0,10, 0, 1, 2, 3],
    ![0, 0,11, 4, 5, 6],
    ![0, 1, 4,12, 7, 8],
    ![0, 2, 5, 7,13, 9],
    ![0, 3, 6, 8, 9,14]] i j

def coreEntry (k : Fin 15) : Fin 6 × Fin 6 :=
  ![(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),
    (1,1),(2,2),(3,3),(4,4),(5,5)] k

def coreMatrix (code : ℕ) : Matrix (Fin 6) (Fin 6) ℤ := fun i j =>
  if i = 0 ∨ j = 0 then 1
  else if code.testBit (corePosition i j) then -1 else 1

def typeVector (code : Fin 32) (i : Fin 6) : ℤ :=
  Fin.cases 1 (fun j => if code.val.testBit j then -1 else 1) i

theorem positions_complete : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 →
    coreEntry (corePosition i j) = (i,j) ∨ coreEntry (corePosition i j) = (j,i) := by
  decide

/-- Every real symmetric sign core with first row and column one has a
fifteen-bit integral encoding. -/
theorem exists_core_code (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hA : A.IsSymm) (hs : IsSignMatrix A) (h0 : ∀ j, A 0 j = 1) :
    ∃ c < 32768, A = (coreMatrix c).map (Int.castRingHom ℝ) := by
  let f : Fin 15 → Bool := fun k => decide (A (coreEntry k).1 (coreEntry k).2 = -1)
  refine ⟨packBits 15 f, pack_bits_lt 15 f, ?_⟩
  ext i j
  by_cases hc : i = 0 ∨ j = 0
  · rcases hc with rfl | rfl
    · simp [coreMatrix, h0]
    · simp [coreMatrix, hA.apply 0 i, h0]
  · simp only [not_or] at hc
    have hpair := positions_complete i j hc.1 hc.2
    have hb : (packBits 15 f).testBit (corePosition i j) = decide (A i j = -1) := by
      rw [testBit_pack_bits]
      rcases hpair with hh | hh
      · simp [f, hh]
      · simp [f, hh, hA.apply i j]
    rcases hs i j with hh | hh <;> simp [coreMatrix, hc.1, hc.2, hb, hh]

/-- Every normalized real sign row has a five-bit integral encoding. -/
theorem exists_type_code (v : Fin 6 → ℝ)
    (hs : ∀ j, v j = 1 ∨ v j = -1) (h0 : v 0 = 1) :
    ∃ c : Fin 32, ∀ j, v j = (typeVector c j : ℝ) := by
  let f : Fin 5 → Bool := fun j => decide (v j.succ = -1)
  let c : Fin 32 := ⟨packBits 5 f, pack_bits_lt 5 f⟩
  refine ⟨c, fun j => Fin.cases ?_ (fun i => ?_) j⟩
  · simp [typeVector, h0]
  · have h := testBit_pack_bits 5 f i
    rcases hs i.succ with hh | hh <;> simp [typeVector, c, h, f, hh]

theorem type_vector_injective : Function.Injective typeVector := by
  decide

theorem core_matrix_symmetric (c : ℕ) : (coreMatrix c).IsSymm := by
  ext i j
  have hpos : ∀ r s : Fin 6, corePosition r s = corePosition s r := by decide
  simp only [transpose_apply, coreMatrix, hpos j i, or_comm]

end D5.S3.Quantum.Schatten.NikiforovS6
