/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedEdgeTest
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedEdgeTest
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Check one endpoint pair from a saved face payload and restore all eleven registers on acceptance and rejection. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedEdgeCount

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedEdgeTest
open Complexity StackProgram KleinOctantSATSharedAxisFaces
open KleinOctantSATPairedEdgeCount (payload)
open KleinOctantSATPairedRowCheck (count)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (Registers set)
set_option autoImplicit false

private def slot (j : Fin 8) : Fin 11 := ⟨j.val,by omega⟩
private def scan := StackFrame.lift slot KleinOctantSATPairedEdgeCount.check
private def copyTo (src dst : Fin 11) := StackWords.copy (k:=10) src dst 10
private def frame (a b w : Word) (x y n m : ℕ) : Registers 10 :=
  fun j => if h : j.val<8 then KleinOctantSATPairedRowMachine.state a b x y n 0 ⟨j.val,h⟩
    else if j=8 then w else if j=9 then unary m else []

def state (w : Word) (x y m : ℕ) := frame [] [] w x y 0 m

private def prepare := seq (copyTo 8 0) (seq (copyTo 8 3) (copyTo 9 6))

private theorem prepare_run (w : Word) (x y m : ℕ) :
    Exec prepare prepare.start (state w x y m) (10*w.length+5*m+18) (true,frame w w w x y m m) := by
  let a := state w x y m
  let b := frame w [] w x y 0 m
  let c := frame w w w x y 0 m
  let d := frame w w w x y m m
  have one := StackWords.exec_copy (k:=10) 8 0 10 (by decide) (by decide) (by decide) a rfl
  have two := StackWords.exec_copy (k:=10) 8 3 10 (by decide) (by decide) (by decide) b rfl
  have three := StackWords.exec_copy (k:=10) 9 6 10 (by decide) (by decide) (by decide) c rfl
  have ab : set a 0 (a 8)=b := by funext j; fin_cases j <;> rfl
  have bc : set b 3 (b 8)=c := by funext j; fin_cases j <;> rfl
  have cd : set c 6 (c 9)=d := by funext j; fin_cases j <;> rfl
  rw [ab] at one
  rw [bc] at two
  rw [cd] at three
  have run := exec_seq _ _ one (exec_seq _ _ two three)
  change Exec prepare prepare.start a (0+5*w.length+6+(0+5*w.length+6+(0+5*(unary m).length+6))) (true,d) at run
  rw [show (unary m).length=m from List.length_replicate] at run
  convert run using 1; omega

private theorem slot_inj : Function.Injective slot := fun _ _ h => Fin.ext (congrArg (fun j : Fin 11 => j.val) h)

private theorem frame_pull (a b w : Word) (x y n m : ℕ) :
    StackFrame.pull slot (frame a b w x y n m)=KleinOctantSATPairedRowMachine.state a b x y n 0 := by
  funext j
  simp [StackFrame.pull,frame,slot,j.isLt]

private theorem frame_out (w : Word) (x y m : ℕ) (out : Registers 10)
    (hp : StackFrame.pull slot out=KleinOctantSATPairedRowMachine.state [] [] x y 0 0)
    (hf : ∀ j, (∀ i,j≠slot i) → out j=frame w w w x y m m j) :
    out=state w x y m := by
  funext j
  by_cases h : j.val<8
  · exact congrFun hp ⟨j.val,h⟩ |>.trans (congrFun (frame_pull [] [] w x y 0 m).symm ⟨j.val,h⟩)
  · have hk := hf j (fun i eq => h (by rw [eq]; exact i.isLt))
    simpa only [frame,state,dite_eq_right h] using hk

private theorem scan_run (rs : List (Face ℕ)) (x y : ℕ) :
    let w := payload rs
    let m := rs.length
    ∃ t≤12*w.length+7*m+5, Exec scan scan.start (frame w w w x y m m) t (decide (count rs x y=2),state w x y m) := by
  let w := payload rs
  let m := rs.length
  let a := state w x y m
  let d := frame w w w x y m m
  obtain ⟨t,ht,inner⟩ := KleinOctantSATPairedEdgeCount.edge_run rs [] [] x y
  have input : KleinOctantSATPairedRowMachine.state (w++[]) (w++[]) x y m 0=StackFrame.pull slot d := by
    rw [List.append_nil,frame_pull]
  have lifted := StackFrame.exec_lift slot slot_inj KleinOctantSATPairedEdgeCount.check inner d input.symm
  obtain ⟨out,run,hp,hf⟩ := lifted
  exact ⟨t,ht,frame_out w x y m out hp hf ▸ run⟩

def test := seq prepare scan
def encoding := (StackWords.copyMapEncoding.sum (StackWords.copyMapEncoding.sum StackWords.copyMapEncoding)).sum
  KleinOctantSATPairedEdgeCount.encoding

theorem test_run (rs : List (Face ℕ)) (x y : ℕ) :
    let r := state (payload rs) x y rs.length
    ∃ t≤22*(payload rs).length+12*rs.length+23, Exec test test.start r t (decide (count rs x y=2),r) := by
  obtain ⟨t,ht,run⟩ := scan_run rs x y
  exact ⟨_,by omega,exec_seq prepare scan (prepare_run _ x y _) run⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedEdgeTest
