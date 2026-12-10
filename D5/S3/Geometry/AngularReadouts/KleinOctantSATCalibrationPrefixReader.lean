/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationPrefixReader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationPrefixReader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read two unary calibration parameters from a leading metadata clause and copy the outer CNF length. The remaining clauses and their count stay available to the guarded-row writer. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationSuffixWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationPrefixReader
open Complexity StackProgram StackTableauProgram
open SAT (Clause encodeClause encodeLiteral writeNat)
open KleinOctantSATMajoritySelectorFields (bank readField fieldCode read_field)
open StackMachine (set)
set_option autoImplicit false

def metadata (k h : ℕ) : Clause := [⟨k,false⟩,⟨h,false⟩]
private def skipPair := seq (pop (k:=8) 0) (pop 0)
private def skipFour := seq skipPair skipPair
private def params := seq skipFour (seq (StackParse.readUnary (k:=8) 0 3)
  (seq (pop 0) (StackParse.readUnary 0 6)))
def reader := seq (readField 7) (seq (pop 7) params)
private def pairCode := Encoding.bool.sum Encoding.bool
def encoding := fieldCode.sum (Encoding.bool.sum ((pairCode.sum pairCode).sum
  (StackParse.readUnaryEncoding.sum (Encoding.bool.sum StackParse.readUnaryEncoding))))

private theorem pop_run (b : Bool) (w out : Word) (k h r : ℕ) : Exec (pop (k:=8) 0) false
    (bank (b::w) out k h r) 2 (true,bank w out k h r) := by
  have run := exec_pop (k:=8) 0 (bank (b::w) out k h r)
  have eq : set (bank (b::w) out k h r) 0 ((bank (b::w) out k h r 0).tail)=bank w out k h r := by
    funext i; fin_cases i <;> rfl
  rwa [eq] at run

private theorem skip_run (a b : Bool) (w out : Word) (r : ℕ) : Exec skipPair skipPair.start
    (bank (a::b::w) out 0 0 r) 4 (true,bank w out 0 0 r) :=
  exec_seq _ _ (pop_run a (b::w) out 0 0 r) (pop_run b w out 0 0 r)

private theorem params_run (w out : Word) (k h r : ℕ) : Exec params params.start
    (bank (encodeClause (metadata k h)++w) out 0 0 r) (2*k+2*h+18) (true,bank w out k h r) := by
  let tail := false::(writeNat h++w)
  let rest := writeNat k++tail
  have front := exec_seq _ _ (skip_run true true (false::false::rest) out r)
    (skip_run false false rest out r)
  let a := bank rest out 0 0 r
  have first := StackParse.exec_readUnary_encoded (k:=8) 0 3 (by decide) k tail a rfl
  have eq : set (set a 0 tail) 3 (List.replicate k true)=bank tail out k 0 r := by
    funext i; fin_cases i <;> rfl
  rw [eq,show (a 3).length=0 from rfl,Nat.zero_add] at first
  let b := bank (writeNat h++w) out k 0 r
  have second := StackParse.exec_readUnary_encoded (k:=8) 0 6 (by decide) h w b rfl
  have eq' : set (set b 0 w) 6 (List.replicate h true)=bank w out k h r := by
    funext i; fin_cases i <;> rfl
  rw [eq',show (b 6).length=0 from rfl,Nat.zero_add] at second
  have input : encodeClause (metadata k h)++w=true::true::false::false::rest := by
    simp [metadata,encodeClause,SAT.writeList,SAT.writeValues,encodeLiteral,rest,tail,List.append_assoc]
    rfl
  rw [input,show 2*k+2*h+18=(4+4)+(2*k+4+(2+(2*h+4))) by omega]
  exact exec_seq _ _ front (exec_seq _ _ first (exec_seq _ _ (pop_run false (writeNat h++w) out k 0 r) second))

theorem run (w : Word) (k h r : ℕ) : Exec reader reader.start
    (bank (writeNat (r+1)++(encodeClause (metadata k h)++w)) [] 0 0 0)
    (7*r+2*k+2*h+37) (true,bank w (writeNat (r+1)).reverse k h r) := by
  let tail := encodeClause (metadata k h)++w
  let out := (writeNat (r+1)).reverse
  let a := bank (writeNat (r+1)++tail) [] 0 0 0
  let b := bank tail [] 0 0 (r+1)
  have first := read_field 7 (by decide) (by decide) (by decide) (r+1) tail a b rfl
    (by funext i; fin_cases i <;> rfl) rfl
  have eq : set b 1 ((writeNat (r+1)).reverse++b 1)=bank tail out 0 0 (r+1) := by
    change set b 1 (out++[])=_; rw [List.append_nil]; funext i; fin_cases i <;> rfl
  rw [eq,show (a 7).length=0 from rfl,Nat.zero_add] at first
  let s := bank tail out 0 0 (r+1)
  have dec := exec_pop (k:=8) 7 s
  have sub : set s 7 (s 7).tail=bank tail out 0 0 r := by funext i; fin_cases i <;> rfl
  rw [sub] at dec
  rw [show 7*r+2*k+2*h+37=7*(r+1)+10+(2+(2*k+2*h+18)) by omega]
  exact exec_seq _ _ first (exec_seq _ _ dec (params_run w out k h r))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationPrefixReader
