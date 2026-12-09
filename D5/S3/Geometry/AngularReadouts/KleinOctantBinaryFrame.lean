/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBinaryFrame
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBinaryFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two unary dimensions delimit a fixed-length Boolean payload. Parsing succeeds exactly on canonical encodings, and the length check precedes all payload indexing. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantUniformVerifier
import D5.S0.Computability.BinaryMachine.UnaryWords

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBinaryFrame
set_option autoImplicit false

open Complexity.SAT (writeNat readNat)
abbrev Bits (n : ℕ) := Fin n → Bool

structure Frame (size : ℕ → ℕ → ℕ) where
  first : ℕ
  second : ℕ
  data : Bits (size first second)

def pack {size : ℕ → ℕ → ℕ} (a : Frame size) :=
  writeNat a.first ++ (writeNat a.second ++ List.ofFn a.data)

def vector (n : ℕ) (xs : List Bool) : Option (Bits n) :=
  if h : xs.length=n then some (fun i => xs.get (Fin.cast h.symm i)) else none

theorem vector_eq {n : ℕ} (xs : List Bool) (v : Bits n) :
    vector n xs=some v ↔ xs=List.ofFn v := by
  constructor
  · unfold vector
    split
    · rename_i h
      intro same
      obtain rfl := Option.some.inj same
      subst n
      exact (List.ofFn_get xs).symm
    · simp
  · rintro rfl
    simp [vector,List.get_eq_getElem]

def parse (size : ℕ → ℕ → ℕ) (xs : List Bool) : Option (Frame size) := do
  let (m,ys) ← readNat xs
  let (b,tail) ← readNat ys
  let data ← vector (size m b) tail
  return ⟨m,b,data⟩

theorem parse_pack {size : ℕ → ℕ → ℕ} (a : Frame size) : parse size (pack a)=some a := by
  obtain ⟨m,b,v⟩ := a
  simp [parse,pack,(vector_eq _ v).2 rfl]

theorem canonical {size : ℕ → ℕ → ℕ} {xs : List Bool} {a : Frame size}
    (ok : parse size xs=some a) : xs=pack a := by
  cases h₁ : readNat xs with
  | none => simp [parse,h₁] at ok
  | some p =>
    obtain ⟨m,ys⟩ := p
    cases h₂ : readNat ys with
    | none => simp [parse,h₁,h₂] at ok
    | some p =>
      obtain ⟨b,tail⟩ := p
      cases h₃ : vector (size m b) tail with
      | none => simp [parse,h₁,h₂,h₃] at ok
      | some v =>
        simp [parse,h₁,h₂,h₃] at ok
        subst a
        exact (Complexity.SAT.readNat_eq_some h₁).trans (by
          rw [Complexity.SAT.readNat_eq_some h₂,(vector_eq _ _).1 h₃]; rfl)

theorem wrong_length {size : ℕ → ℕ → ℕ} (m b : ℕ) {tail : List Bool} (bad : tail.length≠size m b) :
    parse size (writeNat m++(writeNat b++tail))=none := by simp [parse,vector,bad]

theorem length_pack {size : ℕ → ℕ → ℕ} (a : Frame size) :
    (pack a).length=a.first+a.second+2+size a.first a.second := by simp [pack]; omega


end D5.S3.Geometry.AngularReadouts.KleinOctantBinaryFrame
