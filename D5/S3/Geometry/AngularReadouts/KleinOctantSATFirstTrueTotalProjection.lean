/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTotalProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTotalProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the rational projection directory on arbitrary binary words. A linear stack grammar check selects the source writer or the empty error word, with quantitative bounds for both branches. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRawProjectionMachine
import D5.S3.Geometry.AngularReadouts.KleinOctantLiteralListGuard
import D5.S0.Computability.BinaryMachine.StackTableauProgram

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTotalProjection
open Complexity StackProgram StackTableauProgram
open StackMachine (Registers set)
open KleinOctantSATFirstTrueProjectionDirectory (directory)
open KleinOctantSATFirstTrueSourceProjection (generate)
set_option autoImplicit false

def output (w : Word) := (generate w).getD []
def initial (w : Word) : Registers 18 := fun i => if i=0 then w else []
private def checkSlot : Fin 3 → Fin 19 := ![16,17,18]
private def workSlot (i : Fin 16) : Fin 19 := ⟨i.val,by omega⟩
private def validate := StackFrame.lift checkSlot KleinOctantLiteralListGuard.validator
private def render := StackFrame.lift workSlot KleinOctantSATFirstTrueRawProjectionMachine.program
private def dispatch := select validate render (StackWords.clear (k:=18) 0)
def program := seq (StackWords.copy (k:=18) 0 16 1) dispatch
private noncomputable def encoding := StackWords.copyMapEncoding.sum (KleinOctantLiteralListGuard.encoding.sum
  (KleinOctantSATFirstTrueRawProjectionMachine.programEncoding.sum Encoding.bool))
noncomputable def machine := compile program encoding

private theorem work_inj : Function.Injective workSlot := fun _ _ h => Fin.ext (congrArg (fun i : Fin 19 => i.val) h)
private theorem work_view (w : Word) (r : Registers 18)
    (keeps : ∀ i, (∀ k, i≠checkSlot k) → r i=set (initial w) 16 w i) :
    StackFrame.pull workSlot r=KleinOctantSATFirstTrueRawStatistics.bank w [] 0 0 0 0 := by
  have disj (i : Fin 16) (k : Fin 3) : workSlot i≠checkSlot k := by
    intro h
    have e := congrArg (fun j : Fin 19 => j.val) h
    fin_cases k
    · change i.val=16 at e; omega
    · change i.val=17 at e; omega
    · change i.val=18 at e; omega
  funext i
  change r (workSlot i)=_
  rw [keeps _ (disj i)]
  have ne : workSlot i≠16 := disj i 0
  have z : workSlot i=0 ↔ i=0 := ⟨fun h => Fin.ext (congrArg (fun k : Fin 19 => k.val) h),congrArg workSlot⟩
  simp [StackMachine.set,ne,initial,z,KleinOctantSATFirstTrueRawStatistics.bank,KleinOctantSATFirstTrueLiteralProbe.unary]

/-- Empty output on a malformed word costs at most 16L+14 stack steps. -/
theorem program_run (w : Word) : let L := w.length
    ∃ u r, u≤28450*(L+1)^2 ∧ Exec program program.start (initial w) u (true,r) ∧ r 0=output w ∧
      (SAT.decode w=none → u≤16*L+14) := by
  let orig := initial w
  let saved := set orig 16 w
  have cp := StackWords.exec_copy (k:=18) 0 16 1 (by decide) (by decide) (by decide) orig rfl
  change Exec _ _ orig (0+5*w.length+6) (true,saved) at cp
  rw [Nat.zero_add] at cp
  obtain ⟨t,r,ht,small⟩ := KleinOctantLiteralListGuard.exec_validate w
  have view : StackFrame.pull checkSlot saved=KleinOctantLiteralListGuard.state w 0 0 := by
    funext i; fin_cases i <;> rfl
  obtain ⟨mid,g,_,keeps⟩ := StackFrame.exec_lift checkSlot (by decide) _ small saved view
  have clean := work_view w mid keeps
  have input : mid 0=w := congrFun clean 0
  cases ok : SAT.decode w with
  | none =>
    simp only [ok,Option.isSome_none] at g
    have erase := StackWords.exec_clear (k:=18) 0 mid
    rw [show (mid 0).length=w.length from congrArg List.length input] at erase
    have ex := exec_seq _ _ cp (exec_select_no _ render _ g erase)
    refine ⟨_,_,?_,ex,?_,by omega⟩
    · nlinarith only [ht,Nat.zero_le w.length,Nat.zero_le (w.length^2)]
    · simp [output,generate,ok,StackMachine.set]
  | some f =>
    have src := (KleinOctantSATFormulaGraphWords.decode_iff w f).mp ok
    simp only [ok,Option.isSome_some] at g
    obtain ⟨u,out,hu,h,ho⟩ := KleinOctantSATFirstTrueRawProjectionMachine.render f
    rw [src] at clean
    obtain ⟨last,rendered,post,_⟩ := StackFrame.exec_lift workSlot work_inj _ h mid clean
    have ex := exec_seq _ _ cp (exec_select_yes _ _ (StackWords.clear 0) g rendered)
    have bd := KleinOctantSATFirstTrueIndexedDirectory.directory_length f
    rw [←src] at hu bd
    refine ⟨_,last,?_,ex,?_,by simp⟩
    · nlinarith only [ht,hu,bd,Nat.zero_le w.length,Nat.zero_le (w.length^2)]
    · have eq : output w=directory f := by simp [output,generate,ok,KleinOctantSATFirstTrueSourceProjection.assemble_eq]
      exact (congrFun post 0).trans (ho.trans eq.symm)

theorem tape_run (w : Word) : let L := w.length
    ∃ t tape, t≤62000000000*(L+1)^4 ∧
      Complexity.runInput (StackCompile.compile machine) t w=some (true,tape) ∧ tape.output=output w ∧
      (SAT.decode w=none → t≤25000*(L+1)^2) := by
  let L := w.length
  obtain ⟨u,r,hu,h,ho,short⟩ := program_run w
  have start : (StackMachine.initial machine w).registers=initial w := rfl
  have stack : StackMachine.runInput machine u w=some (true,r) := by
    change StackMachine.run machine u ⟨machine.start,(StackMachine.initial machine w).registers⟩=_
    rw [start]
    exact compile_exec encoding h
  obtain ⟨t,tape,ht,ex,out⟩ := StackCompile.simulate machine u w _ stack
  change t≤2*L+2*18+9+u*(4*(19*(L+u+1)+1)+13) at ht
  refine ⟨t,tape,ht.trans ?_,ex,out.trans ho,fun bad => ht.trans ?_⟩
  · change u≤28450*(L+1)^2 at hu
    calc
      _ ≤ 2*L+2*18+9+(28450*(L+1)^2)*(4*(19*(L+28450*(L+1)^2+1)+1)+13) := by gcongr
      _ ≤ 62000000000*(L+1)^4 := by ring_nf; omega
  · have small : u≤16*L+14 := short bad
    calc
      _ ≤ 2*L+2*18+9+(16*L+14)*(4*(19*(L+(16*L+14)+1)+1)+13) := by gcongr
      _ ≤ 25000*(L+1)^2 := by ring_nf; omega

theorem polyTime : Complexity.PolyTime output := by
  refine ⟨StackCompile.compile machine,62000000000,4,fun w => ?_⟩
  obtain ⟨t,tape,ht,run,out,_⟩ := tape_run w
  exact ⟨t,tape,ht,run,out⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTotalProjection
