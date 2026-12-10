/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySelectorTotal
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySelectorTotal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On arbitrary binary input validate the CNF before rewriting it. Produce the selector formula on valid words and an empty sentinel on all other words with a linear stack and quadratic single-tape bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorMachine
import D5.S3.Geometry.AngularReadouts.KleinOctantLiteralListGuard

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorTotal
open Complexity StackProgram StackTableauProgram
open SAT (encode)
open KleinOctantSATMajoritySelector (formula)
open KleinOctantSATMajoritySelectorFields (bank)
open StackMachine (Registers set)
set_option autoImplicit false

def prepare (w : Word) := ((SAT.decode w).map (fun f => encode (formula f))).getD []
def initial (w : Word) : Registers 11 := fun i => if i=0 then w else []
private def checks (i : Fin 3) : Fin 12 := ⟨9+i.val,by omega⟩
private def work (i : Fin 9) : Fin 12 := ⟨i.val,by omega⟩
private def validate := StackFrame.lift checks KleinOctantLiteralListGuard.validator
private def render := StackFrame.lift work KleinOctantSATMajoritySelectorMachine.writer
def program := seq (StackWords.copy (k:=11) 0 9 1) (select validate render (StackWords.clear 0))
def encoding := StackWords.copyMapEncoding.sum (KleinOctantLiteralListGuard.encoding.sum
  (KleinOctantSATMajoritySelectorMachine.encoding.sum Encoding.bool))
def machine := compile program encoding

private theorem view (w : Word) (mid : Registers 11)
    (keep : ∀ i,(∀ j,i≠checks j) → mid i=set (initial w) 9 w i) :
    StackFrame.pull work mid=bank w [] 0 0 0 := by
  have apart (i : Fin 9) (j : Fin 3) : work i≠checks j := by
    intro e; have he := congrArg (Fin.val (n:=12)) e; change i.val=9+j.val at he; omega
  funext i; change mid (work i)=_
  rw [keep _ (apart i)]
  have nz : work i≠9 := apart i 0
  simp only [StackMachine.set,ite_eq_right nz]
  fin_cases i <;> rfl

theorem run (w : Word) : ∃ t r,t≤42*w.length+55 ∧ Exec program program.start (initial w) t (true,r) ∧
    r 0=prepare w ∧ (SAT.decode w=none → t≤16*w.length+14) := by
  let saved := set (initial w) 9 w
  have cp := StackWords.exec_copy (k:=11) 0 9 1 (by decide) (by decide) (by decide) (initial w) rfl
  change Exec _ _ _ (0+5*w.length+6) (true,saved) at cp
  rw [Nat.zero_add] at cp
  obtain ⟨t,r,ht,guard⟩ := KleinOctantLiteralListGuard.exec_validate w
  have check : StackFrame.pull checks saved=KleinOctantLiteralListGuard.state w 0 0 := by funext i; fin_cases i <;> rfl
  have inj : Function.Injective checks := by
    intro a b e; apply Fin.ext; have h := congrArg (Fin.val (n:=12)) e; change 9+a.val=9+b.val at h; omega
  obtain ⟨mid,g,_,keep⟩ := StackFrame.exec_lift checks inj _ guard saved check
  have clean := view w mid keep
  have input : mid 0=w := congrFun clean 0
  cases ok : SAT.decode w with
  | none =>
    simp only [ok,Option.isSome_none] at g
    have erase := StackWords.exec_clear (k:=11) 0 mid
    rw [input] at erase
    have all := exec_seq _ _ cp (exec_select_no _ render _ g erase)
    exact ⟨_,_,by omega,all,by simp [prepare,ok,StackMachine.set],by omega⟩
  | some f =>
    have word := (KleinOctantSATFormulaGraphWords.decode_iff w f).mp ok
    rw [word] at clean
    simp only [ok,Option.isSome_some] at g
    have inj' : Function.Injective work := fun _ _ eq => Fin.ext (congrArg (Fin.val (n:=12)) eq)
    obtain ⟨last,rendered,post,_⟩ := StackFrame.exec_lift work inj' _ (KleinOctantSATMajoritySelectorMachine.run f) mid clean
    have all := exec_seq _ _ cp (exec_select_yes _ _ (StackWords.clear 0) g rendered)
    have cost := KleinOctantSATMajoritySelectorMachine.bound f
    rw [←word] at cost
    have output : last 0=encode (formula f) := congrFun post 0
    exact ⟨_,_,by omega,all,by simpa [prepare,ok] using output,by simp⟩

theorem tape_run (w : Word) : ∃ t tape,t≤155000*(w.length+1)^2 ∧
    runInput (StackCompile.compile machine) t w=some (true,tape) ∧ tape.output=prepare w := by
  obtain ⟨u,r,hu,h,out,_⟩ := run w
  have exec : StackMachine.runInput machine u w=some (true,r) := compile_exec _ h
  obtain ⟨t,tape,ht,run',output⟩ := StackCompile.simulate machine u w _ exec
  let L := w.length
  change t≤2*L+22+9+u*(4*(12*(L+u+1)+1)+13) at ht
  refine ⟨t,tape,ht.trans ?_,run',output.trans out⟩
  change u≤42*L+55 at hu
  change _≤155000*(L+1)^2
  calc
    _≤2*L+22+9+(42*L+55)*(4*(12*(L+(42*L+55)+1)+1)+13) := by gcongr
    _≤_ := by ring_nf; omega

theorem polyTime : PolyTime prepare := ⟨StackCompile.compile machine,155000,2,tape_run⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorTotal
