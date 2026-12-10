/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMixedCellAction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMixedCellAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Update the one-bit prefix flag and append an ordered conflict edge exactly when indicated. Preserve the name and both syntax counters while advancing the occurrence endpoint. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerCells

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedCellAction
open Complexity StackProgram StackControl
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATFirstTrueMarkerCells (emit emitEncoding emit_run)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (set)
set_option autoImplicit false

private def gate (same opposite : Bool) : Program 8 (Fin 4) where
  start := 0
  code q := if q=0 then .peek 8 (if same then 1 else if opposite then 2 else 3) 2 2
    else if q=1 then .push 8 true (if opposite then 2 else 3) else .halt (decide (q=2))

private def put (b : Bool) := if b then emit else {emit with code := fun _ => .halt true}
private def selectEdge (same opposite : Bool) := choose (gate same opposite) (put true) (put false)
def act (same opposite : Bool) := seq (selectEdge same opposite) (push (k:=8) 4 true)
def encoding := (chooseEncoding (Encoding.fin 3) emitEncoding).sum Encoding.bool

def appendEdge (w : Word) (x j : ℕ) (take : Bool) := if take then (edgeBits (x,j)).reverse++w else w
def ticks (x j : ℕ) (seen same opposite : Bool) :=
  (2+(!seen && same).toNat)+(if seen || opposite then 5*x+5*j+13 else 1)+2

private theorem gate_run (w out : Word) (x j v n c : ℕ) (seen same opposite : Bool) :
    Exec (gate same opposite) 0 (state w out x j v n c seen.toNat) (2+(!seen && same).toNat)
      (seen || opposite,state w out x j v n c (seen || same).toNat) := by
  have putbit : set (state w out x j v n c 0) 8 [true]=state w out x j v n c 1 := by
    funext i; fin_cases i <;> rfl
  cases seen <;> cases same <;> cases opposite <;>
    first
    | exact .next rfl (.halt rfl)
    | exact .next rfl (.next (congrArg (fun r => Sum.inr ((3 : Fin 4),r)) putbit) (.halt rfl))
    | exact .next rfl (.next (congrArg (fun r => Sum.inr ((2 : Fin 4),r)) putbit) (.halt rfl))

private theorem put_run (w out : Word) (x j v n c z : ℕ) (b : Bool) :
    Exec (put b) (put b).start (state w out x j v n c z) (if b then 5*x+5*j+13 else 1)
      (true,state w (appendEdge out x j b) x j v n c z) := by
  cases b with
  | false => exact .halt rfl
  | true => exact emit_run ..

/-- A branch tests the previous flag before adding the first matching literal. -/
theorem run (w out : Word) (x j v n c : ℕ) (seen same opposite : Bool) :
    Exec (act same opposite) (act same opposite).start (state w out x j v n c seen.toNat)
      (ticks x j seen same opposite)
      (true,state w (appendEdge out x j (seen || opposite)) x (j+1) v n c (seen || same).toNat) := by
  let take := seen || opposite
  let fresh := (seen || same).toNat
  have select' : (if take then put true else put false)=put take := by cases take <;> rfl
  have branch := exec_choose _ (put true) (put false) (gate_run w out x j v n c seen same opposite)
    (by change Exec (if take then _ else _) (if take then put true else put false).start _ _ _; rw [select']; exact put_run w out x j v n c fresh take)
  let mid := state w (appendEdge out x j take) x j v n c fresh
  have inc := exec_push (k:=8) 4 true mid
  have end' : set mid 4 (true::mid 4)=state w (appendEdge out x j take) x (j+1) v n c fresh := by
    funext i; fin_cases i <;> rfl
  rw [end'] at inc
  exact exec_seq _ _ branch inc

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedCellAction
