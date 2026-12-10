/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySelectorLists
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySelectorLists
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile both list headers and the literal loop of the selector formula. The original list length controls consumption while the copied output count is increased by one. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorFields

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorLists
open Complexity StackProgram
open SAT (CNF Clause Literal writeValues writeNat encodeLiteral encodeClause encode)
open KleinOctantSATMajoritySelector (shift guardClause formula)
open KleinOctantSATMajoritySelectorFields (bank fixed readField fieldCode read_field literal literal_run)
open StackMachine (set)
set_option autoImplicit false

def counter (outer : Bool) : Fin 9 := if outer then 7 else 6
def layout (outer : Bool) (w out : Word) (n other : ℕ) :=
  if outer then bank w out 0 other n else bank w out 0 n other
def header (outer : Bool) (bits : Word) := seq (push (k:=8) 1 true)
  (seq (readField (counter outer)) (StackControl.write (k:=8) 1 bits.reverse))
def headerCode (bits : Word) := Encoding.bool.sum (fieldCode.sum (StackControl.writeEncoding bits.reverse))

theorem header_run (outer : Bool) (n other : ℕ) (bits w out : Word) :
    Exec (header outer bits) (header outer bits).start (layout outer (writeNat n++w) out 0 other)
      (7*n+2*bits.length+13) (true,layout outer w ((writeNat (n+1)++bits).reverse++out) n other) := by
  let r := layout outer (writeNat n++w) out 0 other
  let u := layout outer (writeNat n++w) (true::out) 0 other
  let v := layout outer w (true::out) n other
  let o := (writeNat n).reverse++true::out
  have p := exec_push (k:=8) 1 true r
  have pu : set r 1 (true::r 1)=u := by funext i; cases outer <;> fin_cases i <;> rfl
  rw [pu] at p
  have rd := read_field (counter outer) (by cases outer <;> decide) (by cases outer <;> decide)
    (by cases outer <;> decide) n w u v (by cases outer <;> rfl)
    (by funext i; cases outer <;> fin_cases i <;> rfl) (by cases outer <;> rfl)
  have emits : set v 1 ((writeNat n).reverse++v 1)=layout outer w o n other := by
    funext i; cases outer <;> fin_cases i <;> rfl
  rw [emits,show (u (counter outer)).length=0 by cases outer <;> rfl,Nat.zero_add] at rd
  have put : Exec (StackControl.write (k:=8) 1 bits.reverse) (StackControl.write (k:=8) 1 bits.reverse).start (layout outer w o n other)
      (2*bits.length+1) (true,layout outer w (bits.reverse++o) n other) := by
    cases outer
    · exact fixed bits w o 0 n other
    · exact fixed bits w o 0 other n
  have output : (writeNat (n+1)++bits).reverse++out=bits.reverse++o := by simp [o,writeNat,List.append_assoc]
  rw [output,show 7*n+2*bits.length+13=2+(7*n+10+(2*bits.length+1)) by omega]
  exact exec_seq _ _ p (exec_seq _ _ rd put)

def litLoop := whileCounter 6 literal
def litTicks : Clause → ℕ
  | [] => 2
  | l::c => 8*l.var+21+litTicks c+1

theorem literals (c : Clause) (w out : Word) (r : ℕ) : Exec litLoop litLoop.start
    (bank (writeValues encodeLiteral c++w) out 0 c.length r) (litTicks c)
    (true,bank w ((writeValues encodeLiteral (c.map shift)).reverse++out) 0 0 r) := by
  induction c generalizing out with
  | nil => exact exec_whileCounter_done 6 literal _ rfl
  | cons l c ih =>
    let tail := writeValues encodeLiteral c++w
    let src := encodeLiteral l++tail
    let s := bank src out 0 (c.length+1) r
    let o := (encodeLiteral (shift l)).reverse++out
    have dec : set s 6 (List.replicate c.length true)=bank src out 0 c.length r := by funext i; fin_cases i <;> rfl
    have body := literal_run l tail out c.length r
    change Exec _ _ (bank src out 0 c.length r) _ _ at body
    rw [←dec] at body
    have all := exec_whileCounter_next 6 literal (show s 6=true::List.replicate c.length true from rfl) body (ih o)
    simpa only [litLoop,whileCounter,litTicks,List.map_cons,writeValues,List.append_assoc,List.reverse_append,
      List.length_cons,s,src,tail,o] using all

def guardBits := encodeLiteral (⟨0,true⟩:Literal)
def clause := seq (header false guardBits) litLoop
def clauseCode := (headerCode guardBits).sum (Encoding.bool.sum KleinOctantSATMajoritySelectorFields.encoding)

theorem clause_run (c : Clause) (w out : Word) (r : ℕ) : Exec clause clause.start
    (bank (encodeClause c++w) out 0 0 r) (7*c.length+17+litTicks c)
    (true,bank w ((encodeClause (guardClause c)).reverse++out) 0 0 r) := by
  let headBits := writeNat (c.length+1)++guardBits
  have head := header_run false c.length r guardBits (writeValues encodeLiteral c++w) out
  have body := literals c w (headBits.reverse++out) r
  have exec := exec_seq _ _ head body
  change Exec clause clause.start (bank _ out 0 0 r) _ _ at exec
  have output : encodeClause (guardClause c)=headBits++writeValues encodeLiteral (c.map shift) := by
    simp only [encodeClause,SAT.writeList,guardClause,List.length_cons,List.length_map,writeValues,headBits,
      guardBits,List.append_assoc]
  rw [output,List.reverse_append,List.append_assoc]
  simpa only [encodeClause,SAT.writeList,List.append_assoc,show guardBits.length=2 from rfl,
    show 2*2+13=17 by decide,Nat.add_assoc,headBits] using exec

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorLists
