/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantQueryCellStack
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantQueryCellStack
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A counted position writer computes the unary address from the geometric loop registers, emits both digit commands for a source-dependent cell, and restores the grid frame including the address workspace. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantAddressStack
import D5.S3.Geometry.AngularReadouts.KleinOctantGridTraversal
import D5.S0.Computability.BinaryMachine.StackFrame

namespace D5.S3.Geometry.AngularReadouts.KleinOctantQueryCellStack
set_option autoImplicit false
open Complexity StackProgram KleinOctantScheduleCell KleinOctantAddressStack KleinOctantGridTraversal
open KleinOctantRouteEmitter KleinOctantCursorStack KleinOctantCursorRouting KleinOctantIndexedPins
open StackMachine (Registers)

def base (c n addr : ℕ) (out : Word) : Registers 12 := fun j =>
  if j=6 then out else if j=7 then unary n else if j=8 then unary addr else if j=12 then unary c else []

def state (c n r u x v h w addr : ℕ) (out : Word) := frame (extra:=6) r u x v h w (base c n addr out)

def arithmeticSlots : Fin 7 → Fin 13 := ![0,4,7,8,9,10,11]
def emitterSlots : Fin 3 → Fin 13 := ![8,9,6]

/-- Run a component in reserved registers, with a specified final state on the larger frame. -/
theorem exec_frame {k m : ℕ} {L : Type} {p : Program k L} (i : Fin (k+1) → Fin (m+1))
    (inj : Function.Injective i) {q : L} {big final : Registers m} {t : ℕ} {b : Bool}
    (h : Exec p q (StackFrame.pull i big) t (b,StackFrame.pull i final))
    (outside : ∀ z, (∀ j, z≠i j) → final z=big z) :
    Exec (StackFrame.lift i p) q big t (b,final) := by
  obtain ⟨result,run,eq,pres⟩ := StackFrame.exec_lift i inj p h big rfl
  have same : result=final := by
    funext z
    by_cases mem : ∃ j, z=i j
    · obtain ⟨j,rfl⟩ := mem; exact congrFun eq j
    · have no := not_exists.mp mem
      exact (pres z no).trans (outside z no).symm
  rwa [same] at run

private theorem inputs (c n r u x v h w a : ℕ) (out : Word) :
    StackFrame.pull arithmeticSlots (state c n r u x v h w a out)=bank r h n a 0 0 := by
  funext j; fin_cases j <;> rfl

private theorem pins (c n r u x v h w a : ℕ) (out : Word) :
    StackFrame.pull emitterSlots (state c n r u x v h w a out)=KleinOctantRouteEmitter.regs (unary a) [] out := by
  funext j; fin_cases j <;> rfl

private theorem store (c n r u x v h w a : ℕ) (out tail : Word) :
    StackMachine.set (state c n r u x v h w a out) 6 tail=state c n r u x v h w a tail := by
  funext j; fin_cases j <;> rfl

private theorem clearAddress (c n r u x v h w a : ℕ) (out : Word) :
    StackMachine.set (state c n r u x v h w a out) 8 []=state c n r u x v h w 0 out := by
  funext j; fin_cases j <;> rfl

def query (invert : Bool) := seq (StackControl.write (k:=12) 6 (bits (.emit true)).reverse)
  (seq (StackFrame.lift arithmeticSlots calculate) (seq (StackFrame.lift emitterSlots (emitter invert)) (StackWords.clear 8)))

def costQuery (n r h : ℕ) := ticks n r h+11*address n r h+15

def queryBits (n r h : ℕ) (invert : Bool) := bits (.emit true)++script (seek (address n r h) invert)

theorem exec_query (c n r u x v h w : ℕ) (invert : Bool) (out : Word) :
    Exec (query invert) (query invert).start (state c n r u x v h w 0 out) (costQuery n r h)
      (true,state c n r u x v h w 0 ((queryBits n r h invert).reverse++out)) := by
  let pre := (bits (.emit true)).reverse++out
  let z := address n r h
  let post := (script (seek z invert)).reverse++pre
  have first := StackControl.exec_write (k:=12) 6 (bits (.emit true)).reverse (state c n r u x v h w 0 out)
  change Exec _ _ _ 7 (true,StackMachine.set _ 6 pre) at first
  rw [store] at first
  have ar : Exec (StackFrame.lift arithmeticSlots calculate) calculate.start (state c n r u x v h w 0 pre)
      (ticks n r h) (true,state c n r u x v h w z pre) := by
    apply exec_frame arithmeticSlots (by decide)
    · rw [inputs,inputs]; exact exec_calculate n r h
    · intro j no
      have neq := no 3
      fin_cases j <;> first | rfl | exact (neq rfl).elim
  have cmd : Exec (StackFrame.lift emitterSlots (emitter invert)) (.count false) (state c n r u x v h w z pre)
      (10*z+6) (true,state c n r u x v h w z post) := by
    apply exec_frame emitterSlots (by decide)
    · rw [pins,pins]
      simpa only [unary,List.length_replicate] using emit_seek invert (unary z) pre
    · intro j no
      have neq := no 2
      fin_cases j <;> first | rfl | exact (neq rfl).elim
  have release := StackWords.exec_clear (k:=12) 8 (state c n r u x v h w z post)
  change Exec _ _ _ ((unary z).length+2) (true,StackMachine.set _ 8 []) at release
  rw [List.length_replicate,clearAddress] at release
  have e := exec_seq _ _ first (exec_seq _ _ ar (exec_seq _ _ cmd release))
  have eq : (queryBits n r h invert).reverse++out=post := by simp [queryBits,post,pre,z,List.append_assoc]
  rw [eq]
  convert e using 1 <;> first | rfl | (simp only [costQuery,z]; omega)

theorem pair_active {c n r x h : ℕ} (yes : active c n r x h true) :
    pairCode c n r x h=queryBits n r h (decide (x=70)) := by
  have first : cell c n r x h false=[.emit true] := by
    obtain ⟨_,hx,row,low,col⟩ := yes
    rcases hx with rfl|rfl <;>
      simp [cell,active,bit,window,show ¬h<2*r by omega,show h<2*r+(2*n+1) by omega]
  rw [pairCode,first,cell,ite_eq_left yes]
  simp [queryBits,script]

theorem exec_active {c n r u x v h w : ℕ} (yes : active c n r x h true) (out : Word) :
    Exec (query (decide (x=70))) (query (decide (x=70))).start (state c n r u x v h w 0 out) (costQuery n r h)
      (true,state c n r u x v h w 0 ((pairCode c n r x h).reverse++out)) := by
  rw [pair_active yes]
  exact exec_query ..

theorem active_bound {c n r x h : ℕ} (yes : active c n r x h true) :
    costQuery n r h ≤ 100*(c+n+2)^2 := by
  obtain ⟨_,_,row,low,col⟩ := yes
  have hh : h≤2*c+2*n := by omega
  have hz : h-2*r≤2*n := by omega
  have hr : r≤c := by omega
  unfold costQuery ticks address
  calc
    _ ≤ (18*c*n+24*c+5*(2*c+2*n)+2*(2*n)+38)+11*(c*(2*n)+2*n)+15 := by gcongr
    _ ≤ _ := by ring_nf; omega


end D5.S3.Geometry.AngularReadouts.KleinOctantQueryCellStack
