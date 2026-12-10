/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFairBranchMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFairBranchMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Combine the guarded certificate scan with the weight vote. The two balancing continuations share the same finite program shape and every branch has a linear primitive stack bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchGuard

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchMachine
open Complexity StackProgram
open StackMachine (Registers)
open KleinOctantSATFairBranchGuard (Parts eligible parts guard start)
open KleinOctantSATFairWordTrial (trial weightVote)
open KleinOctantSATAxisTableWords (verify emit axisBits)
open KleinOctantSATSignedBranchBallot (certificate)
set_option autoImplicit false

private def wire (i : Fin 2) : Fin 9 := ⟨7+i.val,by omega⟩
private def weigh (b : Bool) := StackFrame.lift wire (KleinOctantSATSignedBranchScan.program b)
private def yes (b : Bool) := StackControl.widenLeft (B:=Unit) (weigh b)
private def no (b : Bool) := StackControl.widenRight (A:=KleinOctantSATSignedBranchScan.Label) (stop 8 b)
def program (b : Bool) := StackControl.choose guard (yes b) (no b)
def encoding := StackControl.chooseEncoding KleinOctantSATFairBranchGuard.encoding
  (KleinOctantSATSignedBranchScan.encoding.sum Encoding.unit)

private theorem weigh_run (p : Parts) (valid : verify p.faces p.cert=true) (R : Registers 6) (b : Bool) :
    ∃ n S,n≤p.cert.length+p.weights.length+3 ∧ Exec (weigh b) (weigh b).start
      (StackFrame.extend R p.cert p.weights) n (weightVote p.cert p.weights b,S) := by
  obtain ⟨t,z,_,cz,_⟩ := (KleinOctantSATAxisTableWords.verify_iff ..).mp valid
  let a : KleinOctantSATSignedFaceBallot.Candidate t := fun i => (z i).castSucc
  have cv : p.cert=certificate t a := by
    rw [cz]
    have one (x : Fin 3) : axisBits x=KleinOctantSATSignedBranchScan.bits x.castSucc := by fin_cases x <;> rfl
    simp only [certificate,a,emit,List.flatMap_def,List.map_ofFn,Function.comp_def,one]
  obtain ⟨n,out,lim,run⟩ := KleinOctantSATSignedBranchTape.scan t a p.weights b
  have hinj : Function.Injective wire := by
    intro x y eq
    apply Fin.ext
    have h := congrArg (Fin.val (n:=9)) eq
    change 7+x.val=7+y.val at h; omega
  have ready : StackFrame.pull wire (StackFrame.extend R p.cert p.weights)=
      KleinOctantSATSignedBranchScan.state (certificate t a) p.weights := by
    rw [cv]; funext i; fin_cases i <;> rfl
  obtain ⟨S,done',_,_⟩ := StackFrame.exec_lift wire hinj _ run _ ready
  have val := KleinOctantSATFairWordTrial.weight_correct t a p.weights b
  rw [←cv] at val
  rw [←val] at done'
  refine ⟨_,_,?_,done'⟩
  rw [cv]
  simpa only [certificate,KleinOctantSATFairBranchPadding.code_length] using lim

private theorem vote_eq (w r : Word) (b : Bool) :
    trial w (b::r)=((eligible w r).map (fun p => weightVote p.cert p.weights b)).getD b := by
  cases pair : StackPair.decodePair w with
  | none => simp [trial,eligible,parts,pair]
  | some p =>
    obtain ⟨f,ws⟩ := p
    cases header : SAT.readNat f with
    | none => simp [trial,eligible,parts,pair,header]
    | some p =>
      obtain ⟨v,h⟩ := p
      cases ok : verify f (r.take (2*v)) <;> simp [trial,eligible,parts,pair,header,ok,Option.filter]

private theorem size {w r : Word} {p : Parts} (ok : eligible w r=some p) :
    p.cert.length≤r.length ∧ p.weights.length≤w.length := by
  cases pair : StackPair.decodePair w with
  | none => simp [eligible,parts,pair] at ok
  | some ab =>
    obtain ⟨f,ws⟩ := ab
    cases header : SAT.readNat f with
    | none => simp [eligible,parts,pair,header] at ok
    | some vh =>
      obtain ⟨v,h⟩ := vh
      obtain ⟨rfl,_⟩ : (⟨f,ws,r.take (2*v)⟩ : Parts)=p ∧ verify p.faces p.cert=true := by
        simpa [eligible,parts,pair,header] using ok
      have len := congrArg List.length ((StackPair.decodePair_eq_some_iff ..).mp pair)
      simp [pairWords_length] at len
      exact ⟨by simp [List.length_take],by change ws.length≤_; omega⟩

theorem runs (w r : Word) (b : Bool) : ∃ n R,n≤41*w.length+11*r.length+59 ∧
    Exec (program b) (program b).start (start w r) n (trial w (b::r),R) := by
  obtain ⟨t,R,lim,head,post⟩ := KleinOctantSATFairBranchGuard.runs w r
  rw [vote_eq]
  cases hp : eligible w r with
  | none =>
    rw [hp] at head
    have tail := StackControl.exec_widenRight (A:=KleinOctantSATSignedBranchScan.Label) _ (exec_stop 8 b R)
    exact ⟨t+1,R,by omega,StackControl.exec_choose guard (yes b) (no b) head tail⟩
  | some p =>
    obtain ⟨valid,S,rfl⟩ := post p hp
    rw [hp] at head
    obtain ⟨u,U,lim',body⟩ := weigh_run p valid S b
    have tail := StackControl.exec_widenLeft (B:=Unit) _ body
    obtain ⟨cs,ws⟩ := size hp
    exact ⟨t+u,U,by omega,StackControl.exec_choose guard (yes b) (no b) head tail⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchMachine
