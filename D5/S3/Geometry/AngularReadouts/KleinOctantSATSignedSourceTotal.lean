/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedSourceTotal
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedSourceTotal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Validate every binary input, dispatch valid CNFs to the complete source-table writer, and emit the specified empty-formula table on malformed input. Prove a polynomial bound for both branches. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedSourceFileMachine
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTotalProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedSourceTotal
open Complexity StackProgram StackTableauProgram
open StackMachine (Registers set)
open KleinOctantSATFirstTrueSourceReduction (source sourceFile)
open KleinOctantSATDirectoryRowFrame (bank)
set_option autoImplicit false

def initial (w : Word) : Registers 15 := fun i => if i=0 then w else []
private def checks (i : Fin 3) : Fin 16 := ⟨13+i.val,by omega⟩
private def work (i : Fin 13) : Fin 16 := ⟨i.val,by omega⟩
private def validate := StackFrame.lift checks KleinOctantLiteralListGuard.validator
private def render := StackFrame.lift work KleinOctantSATSignedSourceFileMachine.writer
private def fallback := seq (StackWords.clear (k:=15) 0) (StackControl.write 0 [false,false])
def program := seq (StackWords.copy (k:=15) 0 13 1) (select validate render fallback)
def encoding := StackWords.copyMapEncoding.sum (KleinOctantLiteralListGuard.encoding.sum
  (KleinOctantSATSignedSourceFileMachine.encoding.sum (Encoding.bool.sum (StackControl.writeEncoding [false,false]))))

private theorem work_view (w : Word) (r : Registers 15)
    (keep : ∀ i,(∀ j,i≠checks j) → r i=set (initial w) 13 w i) :
    StackFrame.pull work r=bank w [] [] [] 0 0 0 0 0 := by
  have h (i : Fin 13) (j : Fin 3) : work i≠checks j := by
    intro e; have h := congrArg (Fin.val (n:=16)) e; change i.val=13+j.val at h; omega
  funext i; change r (work i)=_
  rw [keep _ (h i)]
  have nz : work i≠13 := h i 0
  simp only [StackMachine.set,ite_eq_right nz]
  fin_cases i <;> rfl

theorem run (w : Word) : ∃ u r, u≤840*(w.length+1)^3 ∧ Exec program program.start (initial w) u (true,r) ∧
    r 0=source w ∧ (SAT.decode w=none → u≤16*w.length+19) := by
  let s := set (initial w) 13 w
  have cp := StackWords.exec_copy (k:=15) 0 13 1 (by decide) (by decide) (by decide) (initial w) rfl
  change Exec _ _ _ (0+5*w.length+6) (true,s) at cp
  rw [Nat.zero_add] at cp
  obtain ⟨t,r,ht,guard⟩ := KleinOctantLiteralListGuard.exec_validate w
  have view : StackFrame.pull checks s=KleinOctantLiteralListGuard.state w 0 0 := by funext i; fin_cases i <;> rfl
  have inj : Function.Injective checks := by
    intro a b e; apply Fin.ext; have h := congrArg (Fin.val (n:=16)) e; change 13+a.val=13+b.val at h; omega
  obtain ⟨mid,g,_,keep⟩ := StackFrame.exec_lift checks inj _ guard s view
  have clean := work_view w mid keep
  have here : mid 0=w := congrFun clean 0
  cases ok : SAT.decode w with
  | none =>
    simp only [ok,Option.isSome_none] at g
    have drop := StackWords.exec_clear (k:=15) 0 mid
    rw [here] at drop
    have put := StackControl.exec_write (k:=15) 0 [false,false] (set mid 0 [])
    have ex := exec_seq _ _ cp (exec_select_no _ render _ g (exec_seq _ _ drop put))
    refine ⟨_,_,?_,ex,?_,?_⟩
    · change 5*w.length+6+(t+(w.length+2+5))≤840*(w.length+1)^3
      nlinarith only [ht,Nat.zero_le w.length,Nat.zero_le (w.length^2),Nat.zero_le (w.length^3)]
    · simp [source,ok,StackMachine.set]; rfl
    · intro _; change 5*w.length+6+(t+(w.length+2+5))≤16*w.length+19; omega
  | some f =>
    have src := (KleinOctantSATFormulaGraphWords.decode_iff w f).mp ok
    simp only [ok,Option.isSome_some] at g
    obtain ⟨u,hu,h⟩ := KleinOctantSATSignedSourceFileMachine.run f
    rw [src] at clean
    have winj : Function.Injective work := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=16)) e)
    obtain ⟨last,rendered,post,_⟩ := StackFrame.exec_lift work winj _ h mid clean
    have ex := exec_seq _ _ cp (exec_select_yes _ _ fallback g rendered)
    refine ⟨_,_,?_,ex,?_,by simp⟩
    · rw [←src] at hu
      nlinarith only [hu,ht,Nat.zero_le w.length,Nat.zero_le (w.length^2),Nat.zero_le (w.length^3)]
    · have out : last 0=sourceFile f := congrFun post 0
      simpa [source,ok] using out

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedSourceTotal
