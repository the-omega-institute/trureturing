/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationSuffixWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationSuffixWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Write the positive suffix literals of the majority calibration clause on one fixed nine-stack machine, with arbitrary unary start index and length and a counted execution. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityCalibration
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorFields

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationSuffixWriter
open Complexity StackProgram StackTableauProgram
open SAT (Literal writeNat encodeLiteral writeValues)
open KleinOctantSATMajorityCalibration (suffix)
open KleinOctantSATAxisCycleWriter (field fieldEncoding unary)
open KleinOctantSATMajoritySelectorFields (bank fixed)
open StackMachine (set)
set_option autoImplicit false

private def prefixBits : Word := [true,true,true]
def literal := seq (StackControl.write (k:=8) 1 prefixBits.reverse) (seq (field 3) (push 3 true))
def loop := whileCounter 6 literal
def encoding := Encoding.bool.sum ((StackControl.writeEncoding prefixBits.reverse).sum (fieldEncoding.sum Encoding.bool))

private theorem literal_run (w out : Word) (k h r : ℕ) : Exec literal literal.start (bank w out k h r)
    (5*k+15) (true,bank w ((encodeLiteral ⟨k+2,true⟩).reverse++out) (k+1) h r) := by
  let o := prefixBits.reverse++out
  let a := bank w o k h r
  let b := (writeNat k).reverse++o
  have put := fixed prefixBits w out k h r
  have emit := KleinOctantSATAxisCycleWriter.field_run 3 a k (by decide) (by decide) rfl rfl
  have next : set a 1 ((writeNat k).reverse++a 1)=bank w b k h r := by funext i; fin_cases i <;> rfl
  rw [next] at emit
  have bump := exec_push (k:=8) 3 true (bank w b k h r)
  have last : set (bank w b k h r) 3 (true::bank w b k h r 3)=bank w b (k+1) h r := by
    funext i; fin_cases i <;> rfl
  rw [last] at bump
  have bits : (encodeLiteral ⟨k+2,true⟩).reverse++out=b := by
    change (prefixBits++writeNat k).reverse++out=b
    simp [b,o,List.append_assoc]
  rw [bits,show 5*k+15=(2*prefixBits.length+1)+(5*k+6+2) by change _=7+_; omega]
  exact exec_seq _ _ put (exec_seq _ _ emit bump)

def ticks (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | h+1 => 5*k+16+ticks (k+1) h
termination_by h => h

theorem run (w out : Word) (k h r : ℕ) : Exec loop loop.start (bank w out k h r) (ticks k h)
    (true,bank w ((writeValues encodeLiteral (suffix k h)).reverse++out) (k+h) 0 r) := by
  induction h generalizing k out with
  | zero => simpa [loop,whileCounter,ticks,suffix,writeValues] using exec_whileCounter_done 6 literal (bank w out k 0 r) rfl
  | succ h ih =>
    let o := (encodeLiteral ⟨k+2,true⟩).reverse++out
    let s := bank w out k (h+1) r
    have dec : set s 6 (unary h)=bank w out k h r := by funext i; fin_cases i <;> rfl
    have body := literal_run w out k h r
    rw [←dec] at body
    have all := exec_whileCounter_next 6 literal (show s 6=true::unary h from rfl) body (ih o (k+1))
    have row : suffix k (h+1)=⟨k+2,true⟩::suffix (k+1) h := by
      simp [suffix,List.range_succ_eq_map,List.map_map,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    simpa only [loop,whileCounter,ticks,row,writeValues,List.reverse_append,List.append_assoc,o,s,
      show k+1+h=k+(h+1) by omega,show 5*k+15+ticks (k+1) h+1=5*k+16+ticks (k+1) h by omega] using all

theorem time_bound (k h : ℕ) : ticks k h≤h*(5*(k+h)+16)+2 := by
  induction h generalizing k with
  | zero => simp [ticks]
  | succ h ih =>
    have le := ih (k+1)
    rw [ticks]
    rw [show k+1+h=k+(h+1) by omega] at le
    nlinarith

end D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationSuffixWriter
