/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATLiteralGraphFields
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATLiteralGraphFields
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Serialize a literal's five graph edges on nine finite stacks using the previous output, raw variable index and next private vertex. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATVariableGraphWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATLiteralGraphFields
open Complexity StackProgram KleinOctantSATFormulaGraphWords KleinOctantSATFormulaColorGraph
open KleinOctantSATClauseColorChain (gate)
open KleinOctantSATAxisCycleWriter (Nums bank reg unary field fieldEncoding field_run)
open StackMachine (Registers set)
set_option autoImplicit false

private inductive Piece where
  | number (j : Fin 3)
  | extra (j : Fin 3)
  | ticks (n : ℕ)

private def word (c : Nums) : Piece → Word
  | .number j => SAT.writeNat (c j)
  | .extra j => unary (c j)
  | .ticks n => unary n

private def time (c : Nums) : Piece → ℕ
  | .number j => 5*c j+6
  | .extra j => 5*c j+4
  | .ticks n => 2*n+1

private def Label : Piece → Type
  | .number _ => Fin 4 ⊕ Fin 6 ⊕ Bool
  | .extra _ => StackTableauArithmetic.AddLabel
  | .ticks n => StackControl.WriteLabel (unary n)

private def inst : (a : Piece) → Program 8 (Label a)
  | .number j => field (reg j)
  | .extra j => StackTableauArithmetic.addLength (reg j) 1 2
  | .ticks n => StackControl.write 1 (unary n)

private theorem out_set (c : Nums) (n : ℕ) (old new : Word) (r : Registers 8) :
    set (bank c n old r) 1 new=bank c n new r := by funext j; fin_cases j <;> rfl

private theorem inst_run (a : Piece) (c : Nums) (n : ℕ) (out : Word) (r : Registers 8) :
    Exec (inst a) (inst a).start (bank c n out r) (time c a) (true,bank c n ((word c a).reverse++out) r) := by
  cases a with
  | number j =>
    have h := field_run (reg j) (bank c n out r) (c j) (by fin_cases j <;> decide)
      (by fin_cases j <;> decide) (by fin_cases j <;> rfl) rfl
    rw [out_set] at h
    exact h
  | extra j =>
    have h := StackTableauArithmetic.exec_addLength (reg j) 1 2 (by fin_cases j <;> decide)
      (by fin_cases j <;> decide) (by decide) (bank c n out r) rfl
    rw [show ((bank c n out r) (reg j)).length=c j by fin_cases j <;> exact List.length_replicate,out_set] at h
    change Exec (StackTableauArithmetic.addLength (reg j) 1 2) _ _ _ (true,bank c n ((List.replicate (c j) true).reverse++out) r)
    rw [List.reverse_replicate]
    exact h
  | ticks m =>
    have h := StackControl.exec_write (k:=8) 1 (unary m) (bank c n out r)
    rw [show (unary m).length=m from List.length_replicate,out_set] at h
    change Exec (StackControl.write 1 (unary m)) _ _ _ (true,bank c n ((List.replicate m true).reverse++out) r)
    rw [List.reverse_replicate]
    exact h

private def Labels : List Piece → Type
  | [] => Unit
  | a::xs => Label a ⊕ Labels xs
private def program : (xs : List Piece) → Program 8 (Labels xs)
  | [] => stop 8 true
  | a::xs => seq (inst a) (program xs)
private def labelsEncoding : (xs : List Piece) → Encoding (Labels xs)
  | [] => Encoding.unit
  | .number _::xs => fieldEncoding.sum (labelsEncoding xs)
  | .extra _::xs => StackTableauArithmetic.addEncoding.sum (labelsEncoding xs)
  | .ticks n::xs => (StackControl.writeEncoding (unary n)).sum (labelsEncoding xs)

private theorem program_run (xs : List Piece) (c : Nums) (n : ℕ) (out : Word) (r : Registers 8) :
    Exec (program xs) (program xs).start (bank c n out r) ((xs.map (time c)).sum+1)
      (true,bank c n ((xs.flatMap (word c)).reverse++out) r) := by
  induction xs generalizing out with
  | nil => exact exec_stop 8 true _
  | cons a xs ih =>
    have e := exec_seq _ _ (inst_run a c n out r) (ih ((word c a).reverse++out))
    change Exec (seq (inst a) (program xs)) (Sum.inl (inst a).start) _ _ _
    simpa only [List.map_cons,List.sum_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,Nat.add_assoc] using e

private def pieces (sign : Bool) : List Piece :=
  [.number 0,.ticks 1,.number 2,
   .ticks (if sign then 3 else 4),.extra 1,.number 1,.ticks 2,.number 2,
   .ticks 1,.number 2,.ticks 2,.number 2,
   .ticks 1,.number 2,.number 2,
   .ticks 2,.number 2,.number 2]

def writer (sign : Bool) := program (pieces sign)
def encoding (sign : Bool) := labelsEncoding (pieces sign)
def nums (p i k : ℕ) : Nums := ![p,i,k]

private theorem add_word (a b : ℕ) : unary a++SAT.writeNat b=SAT.writeNat (a+b) := by
  simp only [unary,StackParse.writeNat_eq,List.replicate_add,List.append_assoc]

theorem fields_run (p i k n : ℕ) (sign : Bool) (out : Word) (r : Registers 8) :
    Exec (writer sign) (writer sign).start (bank (nums p i k) n out r)
      (5*p+10*i+40*k+(if sign then 96 else 98))
      (true,bank (nums p i k) n (((gate p (site ⟨i,sign⟩) k).flatMap edgeBits).reverse++out) r) := by
  have h := program_run (pieces sign) (nums p i k) n out r
  have cost : (((pieces sign).map (time (nums p i k))).sum+1) = 5*p+10*i+40*k+(if sign then 96 else 98) := by
    cases sign <;> simp [pieces,time,nums] <;> omega
  have layout : (pieces sign).flatMap (word (nums p i k))=(gate p (site ⟨i,sign⟩) k).flatMap edgeBits := by
    have join (a b : ℕ) (w : Word) : unary a++(SAT.writeNat b++w)=SAT.writeNat (a+b)++w := by
      rw [← List.append_assoc,add_word]
    cases sign <;> simp [pieces,gate,site,pos,neg,edgeBits,word,nums,List.append_assoc,join,
      Nat.add_comm 1 k,Nat.add_comm 2 k,show i+i=2*i by omega,show 4+2*i=3+2*i+1 by omega]
  rwa [cost,layout] at h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATLiteralGraphFields
