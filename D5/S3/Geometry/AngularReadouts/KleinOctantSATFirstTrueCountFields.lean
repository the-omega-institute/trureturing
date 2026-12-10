/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueCountFields
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueCountFields
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the five projection run lengths from unary variable, occurrence, clause, and row counts. The program forms the path count once and reuses it while writing the exact counted fields. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionWriter
import D5.S0.Computability.BinaryMachine.StackTableauArithmetic

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCountFields
open Complexity StackProgram StackControl StackTableauArithmetic
open StackMachine (Registers set)
open KleinOctantSATFirstTrueConstantWriter (unary counts)
set_option autoImplicit false

private abbrev Reg := Fin 7
private def Labels : List Reg → Type
  | [] => Unit
  | _::js => Sum AddLabel (Labels js)

private def addFields (dst : Reg) : (js : List Reg) → Program 6 (Labels js)
  | [] => stop 6 true
  | j::js => seq (addLength j dst 6) (addFields dst js)
private def labels : (js : List Reg) → Encoding (Labels js)
  | [] => Encoding.unit
  | _::js => addEncoding.sum (labels js)

private def amount (r : Registers 6) (js : List Reg) := (js.map (fun j => (r j).length)).sum
private def addCost (r : Registers 6) (js : List Reg) := 5*amount r js+4*js.length+1
private theorem unchanged (r : Registers 6) (dst : Reg) (w : Word) (js : List Reg) (h : ∀ j∈js, j≠dst) :
    amount (set r dst w) js=amount r js := by
  unfold amount
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  simp [StackMachine.set,h j hj]

private theorem add_run (r : Registers 6) (dst : Reg) (js : List Reg) (hd : dst≠6) (blank : r 6=[])
    (ok : ∀ j∈js, j≠dst ∧ j≠6) :
    Exec (addFields dst js) (addFields dst js).start r (addCost r js)
      (true,set r dst (unary (amount r js)++r dst)) := by
  induction js generalizing r with
  | nil =>
    simp [addFields,addCost,amount,unary]; exact exec_stop 6 true r
  | cons j js ih =>
    obtain ⟨a,b⟩ := ok j (by simp)
    let tmp := unary (r j).length++r dst
    let mid := set r dst tmp
    have head := exec_addLength j dst 6 a b hd r blank
    have ok' := fun z (hz : z∈js) => ok z (List.mem_cons_of_mem _ hz)
    have keep : mid 6=[] := by simpa [mid,StackMachine.set,Ne.symm hd] using blank
    have rest := ih mid keep ok'
    have val := unchanged r dst tmp js (fun z hz => (ok' z hz).1)
    have cost : addCost mid js=addCost r js := by simp only [addCost,mid,val]
    have dstEq : mid dst=tmp := by simp [mid]
    change amount mid js=amount r js at val
    rw [cost,val,dstEq] at rest
    have ex := exec_seq _ _ head rest
    have merge : set mid dst (unary (amount r js)++tmp)=set r dst (unary (amount r (j::js))++r dst) := by
      rw [show amount r (j::js)=(amount r js)+(r j).length by simp [amount,Nat.add_comm]]
      simp only [mid,tmp,unary,List.replicate_add,List.append_assoc,StackWords.set_overwrite]
    rw [merge] at ex
    have time : addCost r (j::js)=5*(r j).length+4+addCost r js := by simp [addCost,amount]; omega
    rw [time]
    exact ex

private def field (constant : ℕ) (js : List Reg) := seq (write (k:=6) 0 (SAT.writeNat constant)) (addFields 0 js)
private def fieldEnc (constant : ℕ) (js : List Reg) := (writeEncoding (SAT.writeNat constant)).sum (labels js)
private def fieldCost (r : Registers 6) (n : ℕ) (js : List Reg) := 2*(n+1)+1+addCost r js
private theorem field_run (r : Registers 6) (n : ℕ) (js : List Reg) (blank : r 6=[])
    (ok : ∀ j∈js, j≠0 ∧ j≠6) : Exec (field n js) (field n js).start r (fieldCost r n js)
      (true,set r 0 (SAT.writeNat (n+amount r js)++r 0)) := by
  let w := SAT.writeNat n++r 0
  let mid := set r 0 w
  have h := exec_write (k:=6) 0 (SAT.writeNat n) r
  rw [SATBounds.writeNat_length] at h
  have val := unchanged r 0 w js (fun z hz => (ok z hz).1)
  have cost : addCost mid js=addCost r js := by simp only [addCost,mid,val]
  have done' := add_run mid 0 js (by decide) (by simpa [mid,StackMachine.set] using blank) ok
  change amount mid js=amount r js at val
  rw [cost,val] at done'
  have ex := exec_seq _ _ h done'
  have same : set mid 0 (unary (amount r js)++mid 0)=set r 0 (SAT.writeNat (n+amount r js)++r 0) := by
    rw [Nat.add_comm n (amount r js)]
    have dst : mid 0=w := by simp [mid]
    rw [dst]
    simp only [mid,w,StackWords.set_overwrite,StackParse.writeNat_eq,List.replicate_add,unary,List.append_assoc]
  rw [same] at ex
  exact ex

/-- Input registers 1 through 4 hold distinct variables, occurrences, clauses, and the sum of row counts. -/
def bank (d m c b p : ℕ) (out : Word) : Registers 6 := ![out,unary d,unary m,unary c,unary b,unary p,[]]
private def pathTerms : List Reg := List.replicate 9 1 ++ List.replicate 3 2 ++ [3,3,4]
private def tailTerms : List Reg := List.replicate 30 5
private def writeFields := seq (field 18 tailTerms) (seq (field 0 [5,5]) (seq (field 0 [1,1,1,2,3])
  (seq (field 0 [1,3]) (field 0 [2]))))
def program := seq (addFields 5 pathTerms) writeFields
def encoding := (labels pathTerms).sum ((fieldEnc 18 tailTerms).sum ((fieldEnc 0 [5,5]).sum
  ((fieldEnc 0 [1,1,1,2,3]).sum ((fieldEnc 0 [1,3]).sum (fieldEnc 0 [2])))))

private theorem field_bank (d m c b p n : ℕ) (out : Word) (js : List Reg) (ok : ∀ j∈js, j≠0 ∧ j≠6) :
    let r := bank d m c b p out
    Exec (field n js) (field n js).start r (fieldCost r n js)
      (true,bank d m c b p (SAT.writeNat (n+amount r js)++out)) := by
  let r := bank d m c b p out
  have h := field_run r n js rfl ok
  have eq (w : Word) : set r 0 w=bank d m c b p w := by funext i; fin_cases i <;> rfl
  rw [eq] at h
  exact h

def cost (d m c b : ℕ) := 5*(9*d+3*m+2*c+b)+61+
  (5*(32*(9*d+3*m+2*c+b)+4*d+2*m+2*c)+4*(30+2+5+2+1)+5*4+36)

/-- The additive output prefix is the same five fields consumed by the rational projection writer. -/
theorem program_run (d m c b : ℕ) (out : Word) : let v := 3*d+m+c; let p := 9*d+3*m+2*c+b
    Exec program program.start (bank d m c b 0 out) (cost d m c b)
      (true,bank d m c b p (counts m (d+c) v p++out)) := by
  let p := 9*d+3*m+2*c+b
  let orig := bank d m c b 0 out
  have path := add_run orig 5 pathTerms (by decide) rfl (by decide +revert)
  have value : amount orig pathTerms=p := by
    simp [amount,pathTerms,orig,bank,unary,p]; omega
  have put : set orig 5 (unary p++orig 5)=bank d m c b p out := by
    funext i; fin_cases i <;> simp [orig,StackMachine.set,bank,unary]
  simp only [addCost,value] at path
  rw [put] at path
  let a := SAT.writeNat (30*p+18)++out
  let b1 := SAT.writeNat (2*p)++a
  let b2 := SAT.writeNat (3*d+m+c)++b1
  let b3 := SAT.writeNat (d+c)++b2
  have t1 := field_bank d m c b p 18 out tailTerms (by decide +revert)
  have t2 := field_bank d m c b p 0 a [5,5] (by decide +revert)
  have t3 := field_bank d m c b p 0 b1 [1,1,1,2,3] (by decide +revert)
  have t4 := field_bank d m c b p 0 b2 [1,3] (by decide +revert)
  have t5 := field_bank d m c b p 0 b3 [2] (by decide +revert)
  have v1 (w : Word) : amount (bank d m c b p w) tailTerms=30*p := by
    simp only [amount,tailTerms,List.map_replicate,List.sum_replicate]
    change 30 • (unary p).length=30*p
    rw [List.length_replicate]; rfl
  have v2 (w : Word) : amount (bank d m c b p w) [5,5]=2*p := by simp [amount,bank,unary]; omega
  have v3 (w : Word) : amount (bank d m c b p w) [1,1,1,2,3]=3*d+m+c := by simp [amount,bank,unary]; omega
  have v4 (w : Word) : amount (bank d m c b p w) [1,3]=d+c := by simp [amount,bank,unary]
  have v5 (w : Word) : amount (bank d m c b p w) [2]=m := by simp [amount,bank,unary]
  simp only [fieldCost,addCost,v1,v2,v3,v4,v5,Nat.zero_add,show 18+30*p=30*p+18 by omega] at t1 t2 t3 t4 t5
  have ex := exec_seq _ _ path (exec_seq _ _ t1 (exec_seq _ _ t2 (exec_seq _ _ t3 (exec_seq _ _ t4 t5))))
  have final : counts m (d+c) (3*d+m+c) p++out=SAT.writeNat m++b3 := by
    simp [counts,KleinOctantSATFirstTrueProjectionLength.bits,SAT.writeValues,b3,b2,b1,a,List.append_assoc]
  change Exec program program.start _ _ (true,bank d m c b p (counts m (d+c) (3*d+m+c) p++out))
  rw [final]
  convert ex using 1 <;> try rfl
  simp only [cost,p,show pathTerms.length=15 from rfl,show tailTerms.length=30 from rfl,List.length_cons,List.length_nil]
  ring

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCountFields
