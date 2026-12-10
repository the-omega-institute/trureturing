/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationClauseWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationClauseWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Serialize the complete variable-width balancing clause, including its list header and the two selector literals. Restore the scratch counters so the ordinary guarded-row machine can follow. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationPrefixReader

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationClauseWriter
open Complexity StackProgram StackTableauProgram
open SAT (Clause encodeClause encodeLiteral writeValues writeNat)
open KleinOctantSATMajorityCalibration (suffix)
open KleinOctantSATAxisCycleWriter (field fieldEncoding)
open KleinOctantSATMajoritySelectorFields (bank fixed)
open StackMachine (set)
set_option autoImplicit false

def row (k h : ℕ) : Clause := ⟨0,false⟩::⟨1,false⟩::suffix k h
private def negBits := encodeLiteral ⟨0,false⟩++encodeLiteral ⟨1,false⟩
private def put (bits : Word) := StackControl.write (k:=8) 1 bits.reverse
private def extra : Word := [true,true]
private def head := seq (put extra) (seq (field 6) (put negBits))
def writer := seq head (seq KleinOctantSATCalibrationSuffixWriter.loop (StackWords.clear (k:=8) 3))
def encoding := ((StackControl.writeEncoding extra.reverse).sum
  (fieldEncoding.sum (StackControl.writeEncoding negBits.reverse))).sum
  (KleinOctantSATCalibrationSuffixWriter.encoding.sum Encoding.bool)
def ticks (k h : ℕ) := 5*h+22+KleinOctantSATCalibrationSuffixWriter.ticks k h+(k+h+2)

private theorem header (w out : Word) (k h r : ℕ) : Exec head head.start (bank w out k h r) (5*h+22)
    (true,bank w ((writeNat (h+2)++negBits).reverse++out) k h r) := by
  let o := extra.reverse++out
  let a := bank w o k h r
  let q := (writeNat h).reverse++o
  have fld := KleinOctantSATAxisCycleWriter.field_run 6 a h (by decide) (by decide) rfl rfl
  have eq : set a 1 ((writeNat h).reverse++a 1)=bank w q k h r := by funext i; fin_cases i <;> rfl
  rw [eq] at fld
  have all := exec_seq _ _ (fixed extra w out k h r) (exec_seq _ _ fld (fixed negBits w q k h r))
  have dst : (writeNat (h+2)++negBits).reverse++out=negBits.reverse++q := by
    change ((extra++writeNat h)++negBits).reverse++out=_
    simp [q,o,List.append_assoc]
  rw [dst,show 5*h+22=(2*extra.length+1)+(5*h+6+(2*negBits.length+1)) by change _=5+(_+11); omega]
  exact all

theorem run (w out : Word) (k h r : ℕ) : Exec writer writer.start (bank w out k h r) (ticks k h)
    (true,bank w ((encodeClause (row k h)).reverse++out) 0 0 r) := by
  let startBits := writeNat (h+2)++negBits
  let o := startBits.reverse++out
  let last := (writeValues encodeLiteral (suffix k h)).reverse++o
  let a := bank w last (k+h) 0 r
  have clr := StackWords.exec_clear (k:=8) 3 a
  have eq : set a 3 []=bank w last 0 0 r := by funext i; fin_cases i <;> rfl
  rw [eq,show (a 3).length=k+h from List.length_replicate] at clr
  have loop := KleinOctantSATCalibrationSuffixWriter.run w o k h r
  have all := exec_seq _ _ (header w out k h r) (exec_seq _ _ loop clr)
  have bits : encodeClause (row k h)=startBits++writeValues encodeLiteral (suffix k h) := by
    simp [row,encodeClause,SAT.writeList,writeValues,suffix,startBits,negBits,List.append_assoc]
  rw [bits,List.reverse_append,List.append_assoc,show ticks k h=5*h+22+(KleinOctantSATCalibrationSuffixWriter.ticks k h+(k+h+2)) by unfold ticks; omega]
  exact all

end D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationClauseWriter
