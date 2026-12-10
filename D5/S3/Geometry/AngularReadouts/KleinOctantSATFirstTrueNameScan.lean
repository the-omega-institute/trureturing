/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNameScan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNameScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count occurrences of a raw source name in one scan of the unary CNF fields. The target register is restored after every unsigned literal comparison, including misses and repetitions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueVertexNumbers
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedFieldMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameScan
open Complexity StackProgram StackControl
open StackMachine (Registers set)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFirstTrueVertexNumbers (occursName)
set_option autoImplicit false

def bank (w : Word) (v left rows hits : ℕ) : Registers 5 :=
  ![w,unary v,[],unary left,unary rows,unary hits]
private def slot (i : Fin 3) : Fin 6 := ⟨i.val,by omega⟩
private def compareField := StackFrame.lift slot KleinOctantSATPairedFieldMachine.field
private def mark (hit : Bool) : Program 5 Bool where
  start := false
  code q := if q then .halt true else if hit then .push 5 true true else .goto true
private def literal := seq (pop (k:=5) 0) (choose compareField (mark true) (mark false))
private def literals := whileCounter (k:=5) 3 literal
private def clause := seq (StackParse.readUnary (k:=5) 0 3) literals
private def clauses := whileCounter (k:=5) 4 clause
def scan := seq (StackParse.readUnary (k:=5) 0 4) clauses
private def literalEncoding := Encoding.bool.sum (chooseEncoding KleinOctantSATPairedFieldMachine.encoding Encoding.bool)
def encoding := StackParse.readUnaryEncoding.sum (Encoding.bool.sum
  (StackParse.readUnaryEncoding.sum (Encoding.bool.sum literalEncoding)))

private theorem compare_run (n v j r k : ℕ) (w : Word) : Exec compareField compareField.start
    (bank (SAT.writeNat n++w) v j r k) (n+4*min n v+6) (decide (n=v),bank w v j r k) := by
  let s := bank (SAT.writeNat n++w) v j r k
  have view : StackFrame.pull slot s=KleinOctantSATPairedFieldMachine.state (SAT.writeNat n++w) v 0 := by
    funext i; fin_cases i <;> rfl
  obtain ⟨last,ex,post,frame⟩ := StackFrame.exec_lift slot (by decide +revert) _
    (KleinOctantSATPairedFieldMachine.field_run n v w) s view
  have eq : last=bank w v j r k := by
    funext i; fin_cases i
    · exact congrFun post 0
    · exact congrFun post 1
    · exact congrFun post 2
    all_goals exact frame _ (by decide)
  exact eq ▸ ex

private theorem mark_run (h : Bool) (w : Word) (v j r k : ℕ) :
    Exec (mark h) false (bank w v j r k) 2 (true,bank w v j r (k+h.toNat)) := by
  cases h with
  | false => exact .next rfl (.halt rfl)
  | true =>
    have put : set (bank w v j r k) 5 (true::unary k)=bank w v j r (k+1) := by
      funext i; fin_cases i <;> rfl
    exact .next (congrArg (fun s => Sum.inr (true,s)) put) (.halt rfl)

private theorem literal_run (l : SAT.Literal) (w : Word) (v j r k : ℕ) :
    Exec literal literal.start (bank (SAT.encodeLiteral l++w) v j r k)
      (2+(l.var+4*min l.var v+6+2)) (true,bank w v j r (k+(l.var==v).toNat)) := by
  let tail := SAT.writeNat l.var++w
  let s := bank (SAT.encodeLiteral l++w) v j r k
  have sign := exec_pop (k:=5) 0 s
  have mid : set s 0 (s 0).tail = bank tail v j r k := by funext i; fin_cases i <;> rfl
  rw [mid] at sign
  let h := decide (l.var=v)
  have branch : (if h then mark true else mark false)=mark h := by cases h <;> rfl
  have tr := exec_choose compareField (mark true) (mark false) (compare_run l.var v j r k w)
    (by change Exec (if h then _ else _) (if h then mark true else mark false).start _ 2 (true,bank w v j r (k+h.toNat)); rw [branch]; exact mark_run ..)
  have hit : h=(l.var==v) := by apply Bool.eq_iff_iff.mpr; simp [h]
  rw [hit] at tr
  exact exec_seq _ _ sign tr

abbrev body := SAT.writeValues SAT.encodeLiteral
abbrev rows := SAT.writeValues SAT.encodeClause
def frequency (f : SAT.CNF) (v : ℕ) := (f.map (fun c => c.countP (fun l => l.var==v))).sum

private theorem literals_run (c : SAT.Clause) (w : Word) (v r k : ℕ) :
    ∃ t ≤ 6*(body c).length+2, Exec literals literals.start (bank (body c++w) v c.length r k) t
      (true,bank w v 0 r (k+c.countP (fun l => l.var==v))) := by
  induction c generalizing k with
  | nil => exact ⟨2,by simp [body,SAT.writeValues],exec_whileCounter_done 3 literal _ rfl⟩
  | cons l c ih =>
    let tail := body c++w
    let s := bank (SAT.encodeLiteral l++tail) v (c.length+1) r k
    have count : s 3=true::unary c.length := rfl
    have dec : set s 3 (unary c.length)=bank (SAT.encodeLiteral l++tail) v c.length r k := by
      funext i; fin_cases i <;> rfl
    obtain ⟨t,ht,rest⟩ := ih (k+(l.var==v).toNat)
    have ex := exec_whileCounter_next 3 literal count (by rw [dec]; exact literal_run l tail v c.length r k) rest
    refine ⟨2+(l.var+4*min l.var v+6+2)+t+1,?_,?_⟩
    ·
      simp only [body,SAT.writeValues,List.length_append,SATBounds.encodeLiteral_length] at ht ⊢
      omega
    · change Exec (whileCounter 3 literal) (.inl false) _ _ _
      have inc : (l.var==v).toNat = (if l.var==v then 1 else 0) := by cases (l.var==v) <;> rfl
      simpa only [s,tail,body,SAT.writeValues,List.append_assoc,List.length_cons,List.countP_cons,inc,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ex

private theorem clause_run (c : SAT.Clause) (w : Word) (v r k : ℕ) :
    ∃ t ≤ 6*(SAT.encodeClause c).length+2, Exec clause clause.start (bank (SAT.encodeClause c++w) v 0 r k) t
      (true,bank w v 0 r (k+c.countP (fun l => l.var==v))) := by
  let xs := body c++w
  let s := bank (SAT.writeNat c.length++xs) v 0 r k
  have read := StackParse.exec_readUnary_encoded (k:=5) 0 3 (by decide) c.length xs s rfl
  have put : set (set s 0 xs) 3 (unary c.length)=bank xs v c.length r k := by funext i; fin_cases i <;> rfl
  change Exec _ _ _ (0+2*c.length+4) (true,set (set s 0 xs) 3 (unary c.length)) at read
  rw [put] at read
  obtain ⟨t,ht,ex⟩ := literals_run c w v r k
  refine ⟨0+2*c.length+4+t,?_,?_⟩
  ·
    simp only [SAT.encodeClause,SAT.writeList,List.length_append,SATBounds.writeNat_length]
    change t ≤ 6*(SAT.writeValues SAT.encodeLiteral c).length+2 at ht
    omega
  · change Exec (seq (StackParse.readUnary 0 3) literals) (.inl (.inl false)) _ _ _
    simpa only [s,xs,SAT.encodeClause,SAT.writeList,body,List.append_assoc] using exec_seq _ _ read ex

private theorem clauses_run (f : SAT.CNF) (w : Word) (v k : ℕ) :
    ∃ t ≤ 10*(rows f).length+2, Exec clauses clauses.start (bank (rows f++w) v 0 f.length k) t
      (true,bank w v 0 0 (k+frequency f v)) := by
  induction f generalizing k with
  | nil => exact ⟨2,by simp [rows,SAT.writeValues],exec_whileCounter_done 4 clause _ rfl⟩
  | cons c f ih =>
    let tail := rows f++w
    let s := bank (SAT.encodeClause c++tail) v 0 (f.length+1) k
    let h := c.countP (fun l => l.var==v)
    have count : s 4=true::unary f.length := rfl
    have dec : set s 4 (unary f.length)=bank (SAT.encodeClause c++tail) v 0 f.length k := by
      funext i; fin_cases i <;> rfl
    obtain ⟨t,ht,bodyRun⟩ := clause_run c tail v f.length k
    obtain ⟨u,hu,rest⟩ := ih (k+h)
    have ex := exec_whileCounter_next 4 clause count (by rw [dec]; exact bodyRun) rest
    refine ⟨t+u+1,?_,?_⟩
    ·
      have pos : 0<(SAT.encodeClause c).length := by simp [SAT.encodeClause,SAT.writeList]
      simp only [rows,SAT.writeValues,List.length_append] at hu ⊢
      omega
    · change Exec (whileCounter 4 clause) (.inl false) _ _ _
      simpa only [s,tail,h,rows,SAT.writeValues,List.append_assoc,List.length_cons,frequency,
        List.map_cons,List.sum_cons,Nat.add_assoc] using ex

theorem scan_run (f : SAT.CNF) (v : ℕ) (w : Word) (k : ℕ) :
    ∃ t ≤ 10*(SAT.encode f).length+2, Exec scan scan.start (bank (SAT.encode f++w) v 0 0 k) t
      (true,bank w v 0 0 (k+frequency f v)) := by
  let xs := rows f++w
  let s := bank (SAT.writeNat f.length++xs) v 0 0 k
  have read := StackParse.exec_readUnary_encoded (k:=5) 0 4 (by decide) f.length xs s rfl
  have put : set (set s 0 xs) 4 (unary f.length)=bank xs v 0 f.length k := by funext i; fin_cases i <;> rfl
  change Exec _ _ _ (0+2*f.length+4) (true,set (set s 0 xs) 4 (unary f.length)) at read
  rw [put] at read
  obtain ⟨t,ht,ex⟩ := clauses_run f w v k
  refine ⟨0+2*f.length+4+t,?_,?_⟩
  ·
    simp only [SAT.encode,SAT.writeList,List.length_append,SATBounds.writeNat_length]
    change t ≤ 10*(SAT.writeValues SAT.encodeClause f).length+2 at ht
    omega
  · change Exec (seq (StackParse.readUnary 0 4) clauses) (.inl (.inl false)) _ _ _
    simpa only [s,xs,SAT.encode,SAT.writeList,List.append_assoc,rows] using exec_seq _ _ read ex

theorem positive_iff (f : SAT.CNF) (v : ℕ) : 0<frequency f v ↔ occursName f v=true := by
  induction f with
  | nil => simp [frequency,occursName]
  | cons c f ih =>
    have localTest : 0<c.countP (fun l => l.var==v) ↔ c.any (fun l => l.var==v)=true := by
      rw [List.countP_pos_iff,List.any_eq_true]
    simpa only [frequency,List.map_cons,List.sum_cons,Nat.add_pos_iff_pos_or_pos,occursName,
      List.any_cons,Bool.or_eq_true] using or_congr localTest ih

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameScan
