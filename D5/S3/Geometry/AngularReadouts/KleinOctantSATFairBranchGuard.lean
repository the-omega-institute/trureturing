/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFairBranchGuard
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFairBranchGuard
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Run the nested file decoder, coin-prefix extraction and face verifier in one register frame. Accepted paths preserve a separate copy of the checked certificate and directory for the weight machine. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFairPrefixFrame

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchGuard
open Complexity StackProgram
open StackMachine (Registers)
open KleinOctantSATAxisTableWords (verify)
open KleinOctantSATFairPrefixFrame (frame prepare)
set_option autoImplicit false

structure Parts where
  faces : Word
  weights : Word
  cert : Word

def parts (w r : Word) : Option Parts := do
  let (f,ws) ← StackPair.decodePair w
  let (v,_) ← SAT.readNat f
  return ⟨f,ws,r.take (2*v)⟩

def eligible (w r : Word) := (parts w r).filter (fun p => verify p.faces p.cert)
def unpack := StackFrame.lift StackFrame.includeRegister StackPair.unpack
private def check := StackFrame.lift StackFrame.includeRegister KleinOctantSATAxisFileVerifier.program
def guard := seq unpack (seq prepare check)
def encoding := StackPair.unpackEncoding.sum
  (KleinOctantSATFairPrefixFrame.encoding.sum KleinOctantSATAxisFileVerifier.encoding)
def start (w r : Word) := StackFrame.extend (StackPair.initial w) r []

private theorem check_run (f cs ws : Word) : ∃ t R,t≤16*f.length+2*cs.length+18 ∧
    Exec check check.start (frame f cs cs ws) t (verify f cs,StackFrame.extend R cs ws) := by
  obtain ⟨t,R,lim,run⟩ := KleinOctantSATAxisFileVerifier.verifier_run f cs (fun _ => [])
  have init : StackPair.unpacked f cs=KleinOctantSATAxisCertificateMachine.state f cs [] 0 (fun _ => []) := by
    funext j; fin_cases j <;> rfl
  rw [←init] at run
  exact ⟨_,_,lim,StackFrame.exec_extend _ run cs ws⟩

theorem runs (w r : Word) : ∃ n R,n≤40*w.length+10*r.length+56 ∧
    Exec guard guard.start (start w r) n ((eligible w r).isSome,R) ∧
    ∀ p,eligible w r=some p → verify p.faces p.cert=true ∧ ∃ small,R=StackFrame.extend small p.cert p.weights := by
  have entry : guard.start=Sum.inl StackPair.unpack.start := rfl
  rw [entry]
  obtain ⟨u,U,lim,read,same⟩ := StackPair.unpack_runs w
  have beginRun := StackFrame.exec_extend _ read r []
  cases hp : StackPair.decodePair w with
  | none =>
    rw [hp] at beginRun
    refine ⟨u,StackFrame.extend U r [],by omega,?_,?_⟩
    · simpa [guard,start,unpack,eligible,parts,hp] using exec_seq_failure unpack (seq prepare check) beginRun
    · simp [eligible,parts,hp]
  | some p =>
    obtain ⟨f,ws⟩ := p
    obtain rfl := same f ws hp
    rw [hp] at beginRun
    obtain ⟨v,V,hv,prep,ready⟩ := KleinOctantSATFairPrefixFrame.runs f r ws
    have len := congrArg List.length ((StackPair.decodePair_eq_some_iff ..).mp hp)
    simp only [pairWords_length] at len
    cases head : SAT.readNat f with
    | none =>
      rw [head] at prep
      refine ⟨u+v,V,by omega,?_,?_⟩
      · simpa [guard,start,unpack,eligible,parts,hp,head] using exec_seq unpack _ beginRun (exec_seq_failure prepare check prep)
      · simp [eligible,parts,hp,head]
    | some p =>
      obtain ⟨n,body⟩ := p
      rw [head] at prep
      obtain rfl := ready n body head
      obtain ⟨k,K,hk,last⟩ := check_run f (r.take (2*n)) ws
      have full := exec_seq unpack _ beginRun (exec_seq prepare check prep last)
      have budget : u+(v+k)≤40*w.length+10*r.length+56 := by
        simp only [List.length_take] at hk; omega
      refine ⟨_,StackFrame.extend K (r.take (2*n)) ws,budget,?_,?_⟩
      · cases ok : verify f (r.take (2*n)) <;> simpa [guard,start,unpack,eligible,parts,hp,head,ok] using full
      · intro p eq
        obtain ⟨rfl,ok⟩ : (⟨f,ws,r.take (2*n)⟩ : Parts)=p ∧ verify p.faces p.cert=true := by
          simpa [eligible,parts,hp,head] using eq
        exact ⟨ok,_,rfl⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchGuard
