/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original unary-indexed SAT word language has a uniform polynomial-time many-one reduction to the 107-coordinate geometric grid. The intermediate sparse-to-dense transducer handles every word within a quadratic primitive stack bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantDenseWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATReduction
set_option autoImplicit false
open Complexity StackProgram StackControl
open KleinOctantLiteralListReduction KleinOctantLiteralListGuard KleinOctantListCodec
open StackMachine (Registers set)

private def checkSlot (i : Fin 3) : Fin 11 := ⟨8+i.val,by omega⟩
private def writeSlot (i : Fin 8) : Fin 11 := ⟨i.val,by omega⟩
private def check := StackFrame.lift checkSlot validator
private def emit := StackFrame.lift writeSlot KleinOctantDenseWriter.writer
private def branch := choose check (widenLeft emit) (widenRight (StackWords.clear 0))
def program := seq (StackWords.copy (k:=10) 0 8 1) branch
def encoding := StackWords.copyMapEncoding.sum (chooseEncoding KleinOctantLiteralListGuard.encoding
  (KleinOctantDenseWriter.encoding.sum Encoding.bool))
def machine := StackProgram.compile program encoding

private def initial (xs : Word) : Registers 10 := fun j => if j=0 then xs else []

theorem exec_converter (xs : Word) : ∃ t regs, t≤230*(xs.length+1)^2 ∧
    Exec program program.start (initial xs) t (true,regs) ∧ regs 0=toDense xs := by
  let r := initial xs
  let saved := set r 8 xs
  have cp := StackWords.exec_copy (k:=10) 0 8 1 (by decide) (by decide) (by decide) r rfl
  change Exec _ _ _ (0+5*xs.length+6) (true,saved) at cp
  obtain ⟨t,regs,ht,run⟩ := exec_validate xs
  have hc : StackFrame.pull checkSlot saved=KleinOctantLiteralListGuard.state xs 0 0 := by
    funext i; fin_cases i <;> rfl
  obtain ⟨mid,checked,_,outside⟩ := StackFrame.exec_lift checkSlot (by decide +revert) validator run saved hc
  have hw : StackFrame.pull writeSlot mid=KleinOctantClauseWriter.state xs [] 0 0 0 [] := by
    funext i
    change mid (writeSlot i)=_
    rw [outside (writeSlot i) (by intro j eq; have := congrArg Fin.val eq; change i.val=8+j.val at this; omega)]
    fin_cases i <;> rfl
  have raw : mid 0=xs := congrFun hw 0
  cases hp : SAT.decode xs with
  | none =>
    rw [hp] at checked
    have finish := exec_choose check (widenLeft emit) (widenRight (StackWords.clear 0)) checked
      (exec_widenRight _ (StackWords.exec_clear 0 mid))
    have done := exec_seq _ _ cp finish
    refine ⟨_,_,?_,done,?_⟩
    · rw [raw]; ring_nf; omega
    · rw [StackMachine.set_same,converter_eq,hp]; rfl
  | some f =>
    have eq := decode_iff.mp hp
    rw [hp] at checked
    obtain ⟨s,small,hs,written,out⟩ := KleinOctantDenseWriter.exec_encoded f
    rw [←eq] at hs written
    obtain ⟨final,run',pull,_⟩ := StackFrame.exec_lift writeSlot (by decide +revert) _ written mid hw
    have finish := exec_choose check (widenLeft emit) (widenRight (StackWords.clear 0)) checked (exec_widenLeft _ run')
    have done := exec_seq _ _ cp finish
    refine ⟨_,final,?_,done,?_⟩
    · ring_nf at hs ⊢; omega
    · rw [converter_eq,hp]
      exact (congrFun pull 0).trans out

theorem polytime : PolyTime toDense := by
  apply StackCompile.polyTime_of_stack machine (fun n => 230*(n+1)^2) (PolynomialBound.power 230 2)
  intro xs
  obtain ⟨t,regs,lim,run,out⟩ := exec_converter xs
  exact ⟨t,regs,lim,compile_exec _ run,out⟩

theorem reduction : PolyRed SAT.SAT KleinOctantBinaryGrid.language := reduction_of_converter polytime


end D5.S3.Geometry.AngularReadouts.KleinOctantSATReduction
