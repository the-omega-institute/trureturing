/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFairWordTrial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFairWordTrial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Evaluate a physical branch from the input word and an ordinary list of fair bits. A leading balancing bit is followed by two axes bits per vertex and an arbitrary ignored suffix. Failed file checks preserve the balancing vote. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchPadding
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchTape
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedWordMajority

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFairWordTrial
open Complexity
open KleinOctantSATAxisTableWords (Table emit file parse parse_iff verify verify_iff axisBits)
open KleinOctantSATSignedFaceBallot (Candidate)
open KleinOctantSATSignedBranchBallot (certificate)
open KleinOctantSATSignedBranchScan (bits program encoding state)
open KleinOctantSATSignedBranchTape (signedVote)
open KleinOctantSATSignedFaceMajority (accepts)
set_option autoImplicit false

def weightVote (cs weights : Word) (tie : Bool) : Bool :=
  let M := StackProgram.compile (program tie) encoding
  let q : StackMachine.Config M := ⟨encoding.encode (program tie).start,state cs weights⟩
  ((StackMachine.run M (cs.length+weights.length+3) q).map Prod.fst).getD tie

theorem weight_correct (t : Table 3) (a : Candidate t) (weights : Word) (b : Bool) :
    weightVote (certificate t a) weights b=signedVote t a weights b := by
  obtain ⟨u,R,lim,small⟩ := KleinOctantSATSignedBranchTape.scan t a weights b
  have len := KleinOctantSATFairBranchPadding.code_length a
  change (certificate t a).length=2*t.vertices at len
  rw [←len] at lim
  have run := StackMachine.run_mono _ lim _ _ (StackProgram.compile_exec encoding small)
  unfold weightVote
  change ((StackMachine.run (StackProgram.compile (program b) encoding) _ ⟨encoding.encode (KleinOctantSATSignedBranchScan.first 1),_⟩).map Prod.fst).getD b=_
  rw [run]; rfl

/-- The input header determines the used prefix. A failed parse or face guard casts the leading coin. -/
def trial (w : Word) : Word → Bool
  | [] => false
  | b::r => ((do
      let (faces,weights) ← StackPair.decodePair w
      let (v,_) ← SAT.readNat faces
      let cs := r.take (2*v)
      return if verify faces cs then weightVote cs weights b else b) : Option Bool).getD b

theorem on_file (t : Table 3) (weights : Word) (a : Candidate t) (b : Bool) (tail : Word) :
    trial (pairWords (file t) weights) (b::(certificate t a++tail))=
      (if verify (file t) (certificate t a) then signedVote t a weights b else b) := by
  have head : SAT.readNat (file t)=some (t.vertices,SAT.writeNat t.rows++
      emit (emit (fun i : Fin t.vertices => SAT.writeNat i.val)) t.atIndex) := by
    simp [file,List.append_assoc]
  have len := KleinOctantSATFairBranchPadding.code_length a
  change (certificate t a).length=2*t.vertices at len
  simp [trial,StackPair.decodePair_pairWords,head,←len,weight_correct]

theorem good_trial (t : Table 3) (weights : Word) (ks : List ℕ)
    (h : SAT.readMany SAT.readNat (t.vertices*3) weights=some (ks,[]))
    (a : Candidate t) (b : Bool) (tail : Word) :
    trial (pairWords (file t) weights) (b::(certificate t a++tail))=accepts t ks (a,b) := by
  obtain ⟨size,eq⟩ := KleinOctantSATSignedBranchTape.read_exact _ _ _ _ h
  rw [List.append_nil] at eq
  rw [on_file,eq]
  exact KleinOctantSATSignedBranchTape.guarded_vote t a ks size b

theorem bad_directory (t : Table 3) (weights : Word)
    (bad : ¬∃ ks,SAT.readMany SAT.readNat (t.vertices*3) weights=some (ks,[]))
    (a : Candidate t) (b : Bool) (tail : Word) :
    trial (pairWords (file t) weights) (b::(certificate t a++tail))=b := by
  rw [on_file]
  have same : signedVote t a weights b=b := by
    unfold signedVote
    cases h : SAT.readMany SAT.readNat (t.vertices*3) weights with
    | none => rfl
    | some p =>
      rcases p with ⟨ks,r⟩
      cases r with
      | nil => exact False.elim (bad ⟨ks,h⟩)
      | cons _ _ => rfl
  simp [same]

theorem bad_pair {w : Word} (bad : StackPair.decodePair w=none) (b : Bool) (r : Word) :
    trial w (b::r)=b := by simp [trial,bad]

theorem bad_faces (faces weights : Word) (bad : parse 3 faces=none) (b : Bool) (r : Word) :
    trial (pairWords faces weights) (b::r)=b := by
  have fail (cs : Word) : verify faces cs=false := by
    exact Bool.eq_false_iff.mpr (fun ok => by
      obtain ⟨t,_,eq,_,_⟩ := (verify_iff ..).mp ok
      have h := (parse_iff faces t).mpr eq
      simp [bad] at h)
  cases h : SAT.readNat faces <;> simp [trial,StackPair.decodePair_pairWords,h,fail]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFairWordTrial
