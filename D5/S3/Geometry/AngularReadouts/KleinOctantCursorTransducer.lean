/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantCursorTransducer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantCursorTransducer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One binary single-tape machine evaluates the serialized permission commands on the paired source and command words. Its all-input running time includes unpacking and materializing the output. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantCursorStack
import D5.S0.Computability.BinaryMachine.StackControl
import D5.S0.Computability.BinaryMachine.StackCompile
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.AngularReadouts.KleinOctantCursorTransducer
set_option autoImplicit false

open Complexity StackProgram KleinOctantCursorStack
open StackMachine (Registers)
open StackControl (choose widenLeft widenRight)

def eval (xs : List Bool) := match StackPair.decodePair xs with
  | none => []
  | some (data,cmd) => (execute cmd ⟨[],data,[]⟩).output.reverse

private theorem sizes (cmd : List Bool) (s : Cursor) :
    let t := execute cmd s
    t.left.length+t.right.length=s.left.length+s.right.length ∧ t.output.length≤s.output.length+cmd.length := by
  induction cmd,s using execute.induct with
  | case1 a b v cmd s ih =>
    change (execute cmd (s.step (select a b v))).left.length+_= _ ∧ _
    have stepSize (op : OpCode) :
        (s.step op).left.length+(s.step op).right.length=s.left.length+s.right.length ∧
        (s.step op).output.length≤s.output.length+1 := by
      cases op with
      | emit => simp [Cursor.step]
      | read => simp [Cursor.step]
      | move d =>
        cases d with
        | false => cases e : s.right <;> simp [Cursor.step,e] ; omega
        | true => cases e : s.left <;> simp [Cursor.step,e] ; omega
    have cur := stepSize (select a b v)
    exact ⟨ih.1.trans cur.1,by change (execute cmd _).output.length≤_; simp only [List.length_cons]; omega⟩
  | case2 xs s short => rw [execute.eq_2 _ _ short]; omega

private def finish := seq (StackWords.clear (k:=6) 0) (StackWords.transfer 3 0)
private def successful := seq program finish
private def handler := choose StackPair.unpack (widenLeft successful) (widenRight (StackWords.clear (k:=6) 0))

private noncomputable def labels : Encoding Label :=
  let e := (Fintype.equivFin Label).trans (finCongr (show Fintype.card Label=Fintype.card Label-1+1 by
    have := Fintype.card_pos_iff.mpr (⟨Label.done⟩ : Nonempty Label)
    omega))
  ⟨_,e,e.symm,e.symm_apply_apply⟩

noncomputable def machine := StackProgram.compile handler
  (StackControl.chooseEncoding StackPair.unpackEncoding
    ((labels.sum (Encoding.bool.sum (Encoding.fin 3))).sum Encoding.bool))

private theorem finishExec (s : Cursor) :
    ∃ out, Exec finish finish.start (regs [] s) (s.right.length+2+(2*s.output.length+2)) (true,out) ∧
      out 0=s.output.reverse := by
  have a := StackWords.exec_clear (k:=6) 0 (regs [] s)
  let mid := StackMachine.set (regs [] s) 0 []
  have b := StackWords.exec_transfer (k:=6) 3 0 (by decide) mid
  have e := exec_seq _ _ a b
  refine ⟨StackMachine.set (StackMachine.set mid 3 []) 0 ((mid 3).reverse ++ mid 0),?_,?_⟩
  · exact e
  · simp [mid,regs]

private theorem successExec (data cmd : List Bool) :
    ∃ t out, t≤data.length+4*cmd.length+6 ∧ Exec successful successful.start (StackPair.unpacked data cmd) t (true,out) ∧
      out 0=(execute cmd ⟨[],data,[]⟩).output.reverse := by
  let init : Cursor := ⟨[],data,[]⟩
  have hi : regs cmd init=StackPair.unpacked data cmd := by funext j; fin_cases j <;> rfl
  obtain ⟨t,lim,h⟩ := exec_program cmd init
  obtain ⟨out,done,write⟩ := finishExec (execute cmd init)
  have e := exec_seq _ _ h done
  rw [hi] at e
  refine ⟨_,out,?_,e,write⟩
  have size := sizes cmd init
  change (execute cmd init).left.length+(execute cmd init).right.length=0+data.length ∧
    (execute cmd init).output.length≤0+cmd.length at size
  omega

private theorem compiled (xs : List Bool) {t : ℕ} {r : Registers 6}
    (h : Exec handler handler.start (StackPair.initial xs) t (true,r)) :
    StackMachine.runInput machine t xs=some (true,r) := by
  exact compile_exec _ h

theorem run_stack (xs : List Bool) : ∃ t out, t≤10*(xs.length+1)+8 ∧
    StackMachine.runInput machine t xs=some (true,out) ∧ out 0=eval xs := by
  cases p : StackPair.decodePair xs with
  | none =>
    obtain ⟨t,r,lim,h⟩ := StackPair.unpack_failure xs p
    have run : StackMachine.runInput (StackProgram.compile StackPair.unpack StackPair.unpackEncoding)
        t xs=some (false,r) := compile_exec _ h
    have size := StackMachine.runInput_length_le (StackProgram.compile StackPair.unpack StackPair.unpackEncoding) t xs (false,r) run 0
    have reset := StackControl.exec_widenRight (A:=Sum Label (Sum Bool (Fin 4))) (StackWords.clear (k:=6) 0)
      (StackWords.exec_clear (k:=6) 0 r)
    have e := StackControl.exec_choose StackPair.unpack (widenLeft successful) (widenRight (StackWords.clear 0)) h reset
    change (r (0 : Fin 7)).length ≤ xs.length+t at size
    refine ⟨_,_,?_,compiled xs e,?_⟩
    · change t+((r (0 : Fin 7)).length+2)≤_
      omega
    · rw [show eval xs=[] by simp [eval,p]]
      rfl
  | some v =>
    obtain ⟨data,cmd⟩ := v
    have eq := (StackPair.decodePair_eq_some_iff ..).1 p
    have first := StackPair.exec_unpack_pair data cmd
    rw [←eq] at first
    obtain ⟨t,r,lim,h,write⟩ := successExec data cmd
    have e := StackControl.exec_choose StackPair.unpack (widenLeft successful) (widenRight (StackWords.clear 0)) first
      (StackControl.exec_widenLeft successful h)
    refine ⟨_,r,?_,compiled xs e,?_⟩
    swap
    · unfold eval
      rw [p]
      exact write
    rw [eq]
    simp [pairWords]
    omega

/-- Single-tape steps, measured in the full paired file length including the command stream. -/
theorem run_tape (xs : List Bool) : ∃ t tape, t≤10000*(xs.length+1)^2 ∧
    Complexity.runInput (StackCompile.compile machine) t xs=some (true,tape) ∧ tape.output=eval xs := by
  obtain ⟨u,r,hu,hr,hw⟩ := run_stack xs
  obtain ⟨t,tape,ht,run,out⟩ := StackCompile.simulate machine u xs (true,r) hr
  refine ⟨t,tape,ht.trans ?_,run,out.trans hw⟩
  change 2*xs.length+2*6+9+u*(4*((6+1)*(xs.length+u+1)+1)+13)≤_
  calc
    _ ≤ 2*xs.length+2*6+9+(10*(xs.length+1)+8)*(4*((6+1)*(xs.length+(10*(xs.length+1)+8)+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem polytime : PolyTime eval := ⟨StackCompile.compile machine,10000,2,by
  intro xs
  simpa only [powerBound_eq] using run_tape xs⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantCursorTransducer
