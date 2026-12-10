/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedWordVerifier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedWordVerifier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A guarded, quadratic-time stack verifier for every paired word. Unpacking and axis validation precede the incidence scan on the saved original file. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedFileScan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedWordVerifier
open Complexity StackProgram KleinOctantSATAxisTableWords
open StackMachine (Registers set)
set_option autoImplicit false

private def left (j : Fin 7) : Fin 21 := ⟨j.val,by omega⟩
private def right (j : Fin 14) : Fin 21 := ⟨7+j.val,by omega⟩
private theorem l_inj : Function.Injective left := fun _ _ h => Fin.ext (congrArg (fun j : Fin 21 => j.val) h)
private theorem r_inj : Function.Injective right := by
  intro i j h; apply Fin.ext
  have e := congrArg (fun k : Fin 21 => k.val) h
  change 7+i.val=7+j.val at e
  omega

private theorem left_run {A : Type} (p : Program 6 A) {s r : Registers 6} {b : Bool} {t : ℕ}
    (h : Exec p p.start s t (b,r)) (big : Registers 20) (input : StackFrame.pull left big=s) :
    ∃ out, Exec (StackFrame.lift left p) p.start big t (b,out) ∧ StackFrame.pull left out=r ∧
      StackFrame.pull right out=StackFrame.pull right big := by
  obtain ⟨out,run,hp,hf⟩ := StackFrame.exec_lift left l_inj p h big input
  refine ⟨out,run,hp,?_⟩
  funext i
  apply hf
  intro j eq
  have e := congrArg (fun k : Fin 21 => k.val) eq
  change 7+i.val=j.val at e
  omega

private def axis := StackFrame.lift left KleinOctantSATAxisFileVerifier.program
private def pairing := StackFrame.lift right KleinOctantSATPairedFileScan.program
private def guard := seq axis pairing

private theorem guard_run (w cs : Word) (big : Registers 20)
    (hl : StackFrame.pull left big=StackPair.unpacked w cs)
    (hr : StackFrame.pull right big=KleinOctantSATPairedFileScan.init w) :
    ∃ t out, t≤16*w.length+2*cs.length+18+130*(w.length+1)^2 ∧
      Exec guard guard.start big t (KleinOctantSATPairedRowCheck.verifier w cs,out) := by
  obtain ⟨s,R,hs,one⟩ := KleinOctantSATAxisFileVerifier.verifier_run w cs (fun _ => [])
  have small : StackPair.unpacked w cs=KleinOctantSATAxisCertificateMachine.state w cs [] 0 (fun _ => []) := by
    funext i; fin_cases i <;> rfl
  obtain ⟨mid,run,_,keep⟩ := left_run _ one big (hl.trans small)
  cases h : verify w cs <;> rw [h] at run
  · refine ⟨s,mid,by omega,?_⟩
    simp only [KleinOctantSATPairedRowCheck.verifier,h,Bool.false_and]
    exact exec_seq_failure axis pairing run
  · obtain ⟨T,a,hw,_,_⟩ := (verify_iff ..).mp h
    obtain ⟨t,U,ht,two⟩ := KleinOctantSATPairedFileScan.valid_run T
    rw [←hw] at two ht
    obtain ⟨out,finish,_,_⟩ := StackFrame.exec_lift right r_inj _ two mid (keep.trans hr)
    refine ⟨s+t,out,by omega,?_⟩
    simp only [KleinOctantSATPairedRowCheck.verifier,h,Bool.true_and,(parse_iff _ T).mpr hw,Option.any_some]
    exact exec_seq axis pairing run finish

private def unpack := StackFrame.lift left StackPair.unpack
private def save := StackWords.copy (k:=20) 0 7 8
def program := seq unpack (seq save guard)
def encoding := StackPair.unpackEncoding.sum (StackWords.copyMapEncoding.sum
  (KleinOctantSATAxisFileVerifier.encoding.sum KleinOctantSATPairedFileScan.encoding))
def stack := StackProgram.compile program encoding
def decision (word : Word) := (StackPair.decodePair word).any fun p => KleinOctantSATPairedRowCheck.verifier p.1 p.2
private def initial (word : Word) : Registers 20 := fun j => if j=0 then word else []

private theorem after_unpack (w cs : Word) (big : Registers 20)
    (hl : StackFrame.pull left big=StackPair.unpacked w cs)
    (hr : StackFrame.pull right big=fun _ => []) :
    ∃ t out, t≤21*w.length+2*cs.length+24+130*(w.length+1)^2 ∧
      Exec (seq save guard) (seq save guard).start big t (KleinOctantSATPairedRowCheck.verifier w cs,out) := by
  have h0 : big 0=w := congrFun hl 0
  have h7 : big 7=[] := congrFun hr 0
  have h8 : big 8=[] := congrFun hr 1
  have copy := StackWords.exec_copy (k:=20) 0 7 8 (by decide) (by decide) (by decide) big h8
  rw [h0,h7] at copy
  let mid := set big 7 w
  have keep : StackFrame.pull left mid=StackPair.unpacked w cs := by
    funext j
    have ne : left j≠7 := by intro h; have e := congrArg (fun i : Fin 21 => i.val) h; change j.val=7 at e; omega
    simpa only [StackFrame.pull,mid,StackMachine.set,ite_eq_right ne] using congrFun hl j
  have ready : StackFrame.pull right mid=KleinOctantSATPairedFileScan.init w := by
    funext j; fin_cases j
    · exact StackMachine.set_same _ _ _
    all_goals exact congrFun hr _
  obtain ⟨t,out,ht,run⟩ := guard_run w cs mid keep ready
  refine ⟨_,out,?_,exec_seq save guard copy run⟩
  change 0+5*w.length+6+t≤_
  omega

theorem stack_run (word : Word) : ∃ t out, t≤180*(word.length+1)^2 ∧
    StackMachine.runInput stack t word=some (decision word,out) := by
  let start := initial word
  have hl : StackFrame.pull left start=StackPair.initial word := by funext j; fin_cases j <;> rfl
  have hr : StackFrame.pull right start=fun _ => [] := by funext j; fin_cases j <;> rfl
  obtain ⟨t,U,ht,one,ok⟩ := StackPair.unpack_runs word
  obtain ⟨mid,run,leftOut,rightOut⟩ := left_run _ one start hl
  cases h : StackPair.decodePair word with
  | none =>
    rw [h] at run
    have done' := exec_seq_failure unpack (seq save guard) run
    refine ⟨t,mid,?_,?_⟩
    · nlinarith [Nat.zero_le (word.length^2)]
    · simp only [decision,h,Option.any_none]
      exact compile_exec encoding done'
  | some p =>
    obtain ⟨w,cs⟩ := p
    have same := ok w cs h
    rw [h] at run
    obtain ⟨s,out,hs,body⟩ := after_unpack w cs mid (leftOut.trans same) (rightOut.trans hr)
    have len := congrArg List.length ((StackPair.decodePair_eq_some_iff ..).mp h)
    simp only [pairWords,List.length_append,List.length_cons,List.length_replicate] at len
    refine ⟨t+s,out,?_,?_⟩
    · have le : w.length≤word.length := by omega
      have mono := Nat.pow_le_pow_left (Nat.add_le_add_right le 1) 2
      nlinarith only [ht,hs,len,le,mono,Nat.zero_le (word.length^2)]
    · simp only [decision,h,Option.any_some]
      exact compile_exec encoding (exec_seq unpack _ run body)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedWordVerifier
