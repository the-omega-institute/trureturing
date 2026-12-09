/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantDimensionSchedule
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantDimensionSchedule
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All source-dependent validation and field extraction in the binary reduction run in polynomial time. The remaining uniform transducer receives only the two unary dimensions. Its commanded output has a quartic size bound in that header alone. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantCursorRouting
import D5.S3.Geometry.AngularReadouts.KleinOctantSourceFields
import D5.S3.Geometry.AngularReadouts.KleinOctantGuardedWord
import D5.S0.Computability.BinaryMachine.TransducerPair

namespace D5.S3.Geometry.AngularReadouts.KleinOctantDimensionSchedule
set_option autoImplicit false
open Complexity KleinOctantBinaryCNF KleinOctantBinaryFrame KleinOctantCursorRouting
open KleinOctantGuardedWord KleinOctantSourceFields

def dimensions (c n : ℕ) := SAT.writeNat c ++ SAT.writeNat n

/-- This total dimension-only function returns the empty stream on any other encoding. -/
def fromHeader (header : Word) : Word := Id.run do
  let some (c,ys) := SAT.readNat header | return []
  let some (n,tail) := SAT.readNat ys | return []
  return if tail.isEmpty then schedule c n else []

theorem encoded (c n : ℕ) : fromHeader (dimensions c n)=schedule c n := by
  have e : SAT.readNat (SAT.writeNat n)=some (n,[]) := by simpa using SAT.readNat_writeNat n []
  simp [fromHeader,dimensions,SAT.readNat_writeNat,e]

theorem size_schedule (c n : ℕ) : (schedule c n).length ≤ 54003*(c+n+2)^4 := by
  let a : Source := ⟨c,n,fun _ => false⟩
  have h := schedule_length a
  rw [target_length] at h
  refine h.trans ?_
  dsimp [a,KleinOctantUniformVerifier.denseInputBits,KleinOctantClauseLayout.width]
  ring_nf
  omega

theorem size_header (xs : Word) : (fromHeader xs).length≤54003*xs.length^4 := by
  cases h₁ : SAT.readNat xs with
  | none => simp [fromHeader,h₁]
  | some v =>
    obtain ⟨c,ys⟩ := v
    cases h₂ : SAT.readNat ys with
    | none => simp [fromHeader,h₁,h₂]
    | some p =>
      obtain ⟨n,tail⟩ := p
      cases tail with
      | nil =>
        have e := SAT.readNat_eq_some h₁
        rw [SAT.readNat_eq_some h₂,List.append_nil] at e
        rw [e,show SAT.writeNat c++SAT.writeNat n=dimensions c n from rfl,encoded]
        simpa [dimensions,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using size_schedule c n
      | cons b tail => simp [fromHeader,h₁,h₂]

/-- Each branch of the final pairing sees the same already validated source. -/
def withWriter (emit : Word → Word) (xs : Word) :=
  let valid := keep xs
  KleinOctantCursorTransducer.eval (pairWords (project false valid) (emit (project true valid)))

theorem writer_polytime {emit : Word → Word} (h : PolyTime emit) : PolyTime (withWriter emit) := by
  have left := KleinOctantSourceFields.polytime false
  have right := polyTime_comp h (KleinOctantSourceFields.polytime true)
  have paired := TransducerPair.polyTime_pair left right
  have applied := polyTime_comp KleinOctantCursorTransducer.polytime paired
  have total := polyTime_comp applied KleinOctantGuardedWord.polytime
  exact total

/-- The writer is consulted only on a canonical dimension word or the empty rejection sentinel. -/
theorem writer_eq (emit : Word → Word) (empty : emit []=[])
    (writes : ∀ c n, emit (dimensions c n)=schedule c n) (xs : Word) :
    withWriter emit xs=KleinOctantBinaryCNF.compile xs := by
  by_cases valid : KleinOctantSourceGuard.guard xs=true
  · cases hp : parse (fun c n => c*n*2) xs with
    | none =>
      exact ((KleinOctantCompilerGuard.correct xs).1 valid (by simp [KleinOctantBinaryCNF.compile,hp])).elim
    | some a =>
      have ok := (KleinOctantCompilerGuard.pack_guard a).1
      have repr := canonical hp
      rw [←repr] at ok
      simp only [withWriter,keep,valid,ite_true,project,Bool.false_eq_true,ite_false,
        KleinOctantBinaryCNF.compile,hp,compileMatrix,ite_eq_left (ok valid)]
      rw [repr]
      unfold pack
      rw [cut_encoded]
      change KleinOctantCursorTransducer.eval (pairWords (List.ofFn a.data) (emit (dimensions a.first a.second)))=_
      rw [writes,eval_target]
      rfl
  · have eq : KleinOctantBinaryCNF.compile xs=[] := by
      by_contra h
      exact valid ((KleinOctantCompilerGuard.correct xs).2 h)
    rw [eq]
    simp only [withWriter,keep,ite_eq_right valid,project,cut,Bool.false_eq_true,ite_false,ite_true,empty,
      KleinOctantCursorTransducer.eval,StackPair.decodePair_pairWords]
    rfl

theorem compiler_of_header (h : PolyTime fromHeader) : PolyTime KleinOctantBinaryCNF.compile := by
  rw [←funext (writer_eq fromHeader (by rfl) encoded)]
  exact writer_polytime h

theorem reduction_of_header (h : PolyTime fromHeader) : PolyRed sourceLanguage KleinOctantBinaryGrid.language :=
  ⟨KleinOctantBinaryCNF.compile,compiler_of_header h,KleinOctantBinaryCNF.correct⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantDimensionSchedule
