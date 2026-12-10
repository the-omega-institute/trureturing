/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySelectorFields
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySelectorFields
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Emit the selector formula primitive fields on the existing nine-stack layout. Preserve the sign and shift each unary source name by two, while leaving clause counters and the unconsumed suffix intact. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelector
import D5.S3.Geometry.AngularReadouts.KleinOctantSATLiteralGraphWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorFields
open Complexity StackProgram StackTableauProgram
open SAT (Literal encodeLiteral writeNat)
open KleinOctantSATMajoritySelector (shift)
open KleinOctantSATLiteralGraphWriter (state sign sign_run)
open KleinOctantSATAxisCycleWriter (field fieldEncoding unary)
open StackMachine (Registers set)
set_option autoImplicit false

abbrev bank (w out : Word) (name lits rows : ℕ) := state w out name 0 0 lits rows 0
def readField (j : Fin 9) := seq (StackParse.readUnary (k:=8) 0 j) (field j)
def fieldCode := StackParse.readUnaryEncoding.sum fieldEncoding

theorem read_field (j : Fin 9) (hj : j≠0) (ho : j≠1) (hc : j≠2) (n : ℕ) (w : Word) (r s : Registers 8)
    (src : r 0=writeNat n++w) (reset : set (set r 0 w) j (unary n)=s) (clean : s 2=[]) :
    Exec (readField j) (readField j).start r ((r j).length+7*n+10) (true,set s 1 ((writeNat n).reverse++s 1)) := by
  have read := StackParse.exec_readUnary_encoded (k:=8) 0 j hj.symm n w r src
  change Exec _ _ _ _ (true,set (set r 0 w) j (unary n)) at read
  rw [reset] at read
  have atJ : s j=unary n := by rw [←reset]; simp
  have emit := KleinOctantSATAxisCycleWriter.field_run j s n hc ho atJ clean
  rw [show (r j).length+7*n+10=(r j).length+2*n+4+(5*n+6) by omega]
  exact exec_seq _ _ read emit

theorem fixed (bits w out : Word) (n l r : ℕ) : Exec (StackControl.write (k:=8) 1 bits.reverse)
    (StackControl.write (k:=8) 1 bits.reverse).start (bank w out n l r) (2*bits.length+1)
    (true,bank w (bits.reverse++out) n l r) := by
  have h := StackControl.exec_write (k:=8) 1 bits.reverse (bank w out n l r)
  have eq : set (bank w out n l r) 1 (bits.reverse++bank w out n l r 1)=bank w (bits.reverse++out) n l r := by
    funext i; fin_cases i <;> rfl
  rwa [eq,List.length_reverse] at h

private def signBits (b : Bool) : Word := [b,true,true]
private def put (b : Bool) := StackControl.write (k:=8) 1 (signBits b).reverse
private def copySign := select sign (put true) (put false)
private def copyName := seq (readField 3) (StackWords.clear (k:=8) 3)
def literal := seq copySign copyName
def encoding := ((Encoding.fin 2).sum ((StackControl.writeEncoding (signBits true).reverse).sum
  (StackControl.writeEncoding (signBits false).reverse))).sum (fieldCode.sum Encoding.bool)

private theorem copy_sign (b : Bool) (w out : Word) (l r : ℕ) : Exec copySign copySign.start
    (bank (b::w) out 0 l r) 9 (true,bank w ((signBits b).reverse++out) 0 l r) := by
  have h := sign_run b w out 0 0 0 l r 0
  cases b with
  | false => exact exec_select_no _ _ _ h (fixed (signBits false) w out 0 l r)
  | true => exact exec_select_yes _ _ _ h (fixed (signBits true) w out 0 l r)

theorem literal_run (x : Literal) (w out : Word) (l r : ℕ) : Exec literal literal.start
    (bank (encodeLiteral x++w) out 0 l r) (8*x.var+21)
    (true,bank w ((encodeLiteral (shift x)).reverse++out) 0 l r) := by
  let n := x.var
  let bits := (signBits x.positive).reverse++out
  let a := bank (writeNat n++w) bits 0 l r
  let s := bank w bits n l r
  let o := (writeNat n).reverse++bits
  have rd := read_field 3 (by decide) (by decide) (by decide) n w a s rfl (by funext i; fin_cases i <;> rfl) rfl
  have sr : set s 1 ((writeNat n).reverse++s 1)=bank w o n l r := by funext i; fin_cases i <;> rfl
  rw [sr,show (a 3).length=0 from rfl,Nat.zero_add] at rd
  have clr := StackWords.exec_clear (k:=8) 3 (bank w o n l r)
  have done' : set (bank w o n l r) 3 []=bank w o 0 l r := by funext i; fin_cases i <;> rfl
  rw [done',show (bank w o n l r 3).length=n from List.length_replicate] at clr
  have all := exec_seq _ _ (copy_sign x.positive (writeNat n++w) out l r) (exec_seq _ _ rd clr)
  have output : (encodeLiteral (shift x)).reverse++out=o := by
    change ((signBits x.positive)++writeNat n).reverse++out=o
    simp [o,bits,List.append_assoc]
  rw [output,show 8*x.var+21=9+(7*n+10+(n+2)) by dsimp [n]; omega]
  exact all

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorFields
