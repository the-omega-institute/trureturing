/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueCNFCounter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueCNFCounter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parse a canonical CNF in one execution and leave its occurrence count, clause count and first-true edge contribution in unary registers. Bound the total stack time by the square of the original input length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueClauseCounter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCNFCounter
open Complexity StackProgram
open SAT (CNF Clause encodeClause encode writeValues)
open StackMachine (Registers set)
open KleinOctantSATFirstTrueLiteralProbe (unary)
open KleinOctantSATFirstTrueLiteralCounter (idle)
open KleinOctantSATFirstTrueRowCounter (countRow)
set_option autoImplicit false

abbrev rows := writeValues encodeClause
def edgeSum (f : CNF) := (f.map (fun c => (countRow c).1)).sum
def bank (src : Word) (j e m left total : ℕ) : Registers 13 :=
  ![src,[],[],[],[],[],[],[],unary j,unary e,[],unary m,unary left,unary total]

private def slot (j : Fin 11) : Fin 14 := ⟨j.val,by omega⟩
private def clause := StackFrame.lift slot KleinOctantSATFirstTrueClauseCounter.program
private def body := seq clause (StackWords.transfer (k:=13) 8 11)
private def sweep := whileCounter (k:=13) 12 body
private def header := seq (StackParse.readUnary (k:=13) 0 12) (StackWords.copy 12 13 1)
def program := seq header sweep

private theorem inj : Function.Injective slot := fun _ _ h => Fin.ext (congrArg (fun a : Fin 14 => a.val) h)

private theorem result (out old : Registers 13) (w : Word) (j e : ℕ)
    (post : StackFrame.pull slot out=idle w [] j e 0)
    (frame : ∀ i, (∀ k, i≠slot k) → out i=old i) :
    out=![w,[],[],[],[],[],[],[],unary j,unary e,[],old 11,old 12,old 13] := by
  funext ⟨i,hi⟩
  match i with
  | 0 => exact congrFun post 0
  | 1 => exact congrFun post 1
  | 2 => exact congrFun post 2
  | 3 => exact congrFun post 3
  | 4 => exact congrFun post 4
  | 5 => exact congrFun post 5
  | 6 => exact congrFun post 6
  | 7 => exact congrFun post 7
  | 8 => exact congrFun post 8
  | 9 => exact congrFun post 9
  | 10 => exact congrFun post 10
  | 11 => exact frame 11 (by intro k h; have eq := congrArg (fun a : Fin 14 => a.val) h; change 11=k.val at eq; omega)
  | 12 => exact frame 12 (by intro k h; have eq := congrArg (fun a : Fin 14 => a.val) h; change 12=k.val at eq; omega)
  | 13 => exact frame 13 (by intro k h; have eq := congrArg (fun a : Fin 14 => a.val) h; change 13=k.val at eq; omega)
  | n+14 => omega

private theorem body_run (c : Clause) (tail : Word) (e m left total : ℕ) :
    let B := (encodeClause c).length
    ∃ t ≤ c.length*(27*B+42)+7*B+2*c.length+14, Exec body body.start
      (bank (encodeClause c++tail) 0 e m left total) t
      (true,bank tail 0 (e+(countRow c).1) (m+c.length) left total) := by
  let r := bank (encodeClause c++tail) 0 e m left total
  have view : StackFrame.pull slot r=idle (encodeClause c++tail) [] 0 e 0 := by
    funext i; fin_cases i <;> rfl
  obtain ⟨t,ht,h⟩ := KleinOctantSATFirstTrueClauseCounter.clause_run c e tail
  obtain ⟨out,run,post,frame⟩ := StackFrame.exec_lift slot inj _ h r view
  rw [result out r _ _ _ post frame] at run
  let mid := bank tail c.length (e+(countRow c).1) m left total
  have move := StackWords.exec_transfer (k:=13) 8 11 (by decide) mid
  change Exec _ _ mid (2*(unary c.length).length+2)
    (true,set (set mid 8 []) 11 ((unary c.length).reverse++unary m)) at move
  have rev : (unary c.length).reverse++unary m=unary (m+c.length) := by
    rw [List.reverse_replicate,←List.replicate_add,Nat.add_comm]
  have eq : set (set mid 8 []) 11 (unary (m+c.length))=
      bank tail 0 (e+(countRow c).1) (m+c.length) left total := by funext i; fin_cases i <;> rfl
  rw [List.length_replicate,rev,eq] at move
  exact ⟨_,by omega,exec_seq _ _ run move⟩

private theorem sweep_run (f : CNF) (tail : Word) (e m total L : ℕ) (fit : (rows f).length≤L) :
    ∃ t ≤ (f.flatten.length+f.length)*(34*L+60)+2, Exec sweep sweep.start
      (bank (rows f++tail) 0 e m f.length total) t
      (true,bank tail 0 (e+edgeSum f) (m+f.flatten.length) 0 total) := by
  induction f generalizing e m with
  | nil => exact ⟨2,by simp,exec_whileCounter_done _ _ _ rfl⟩
  | cons c f ih =>
    let tail' := rows f++tail
    let a := (countRow c).1
    have sz : (rows (c::f)).length=(encodeClause c).length+(rows f).length := List.length_append ..
    rw [sz] at fit
    obtain ⟨t,ht,h⟩ := body_run c tail' e m f.length total
    obtain ⟨u,hu,k⟩ := ih (e+a) (m+c.length) (by omega)
    let src := encodeClause c++tail'
    have dec : set (bank src 0 e m (f.length+1) total) 12 (unary f.length)=bank src 0 e m f.length total := by
      funext i; fin_cases i <;> rfl
    have run := exec_whileCounter_next 12 body (r:=bank src 0 e m (f.length+1) total) (b:=true)
      (tail:=unary f.length) rfl (by rw [dec]; exact h) k
    have major : c.length*(27*(encodeClause c).length+42)≤c.length*(27*L+42) := by
      apply Nat.mul_le_mul_left; omega
    have cost : t+1≤(c.length+1)*(34*L+60) := by
      rw [Nat.succ_mul,show 34*L+60=(27*L+42)+(7*L+18) by omega,Nat.mul_add]
      have pad : 2*c.length≤c.length*(7*L+18) := by
        rw [Nat.mul_comm 2]; apply Nat.mul_le_mul_left; omega
      omega
    refine ⟨t+u+1,?_,?_⟩
    · simp only [List.flatten_cons,List.length_append,List.length_cons]
      rw [show c.length+f.flatten.length+(f.length+1)=(c.length+1)+(f.flatten.length+f.length) by omega,Nat.add_mul]
      omega
    · rw [show rows (c::f)++tail=src from List.append_assoc ..]
      simpa only [sweep,whileCounter,edgeSum,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.add_assoc,a] using run

/-- Leave all three summary integers on independent stacks and preserve the input suffix. -/
theorem cnf_run (f : CNF) (tail : Word) : let L := (encode f).length
    ∃ t ≤ 110*(L+1)^2, Exec program program.start (bank (encode f++tail) 0 0 0 0 0) t
      (true,bank tail 0 (edgeSum f) f.flatten.length 0 f.length) := by
  let r := bank (encode f++tail) 0 0 0 0 0
  let w := rows f++tail
  let mid := bank w 0 0 0 f.length 0
  have read := StackParse.exec_readUnary_encoded (k:=13) 0 12 (by decide) f.length w r (List.append_assoc ..)
  have eq : set (set r 0 w) 12 (unary f.length)=mid := by funext i; fin_cases i <;> rfl
  change Exec _ _ r (0+2*f.length+4) (true,set (set r 0 w) 12 (unary f.length)) at read
  rw [Nat.zero_add,eq] at read
  have copy := StackWords.exec_copy (k:=13) 12 13 1 (by decide) (by decide) (by decide) mid rfl
  have cop : set mid 13 (mid 12)=bank w 0 0 0 f.length f.length := by funext i; fin_cases i <;> rfl
  change Exec _ _ mid (0+5*(unary f.length).length+6) _ at copy
  rw [Nat.zero_add,List.length_replicate,cop] at copy
  let L := (encode f).length
  have sz : L=f.length+1+(rows f).length := by
    simp only [L,encode,SAT.writeList,List.length_append,SATBounds.writeNat_length,rows]
  obtain ⟨u,hu,h⟩ := sweep_run f tail 0 0 f.length L (by omega)
  simp only [Nat.zero_add] at h
  have n := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at n
  change f.length+f.flatten.length≤L at n
  have cost : (f.flatten.length+f.length)*(34*L+60)≤L*(34*L+60) := by
    apply Nat.mul_le_mul_right; omega
  refine ⟨_,?_,exec_seq _ _ (exec_seq _ _ read copy) h⟩
  change _≤110*(L+1)^2
  nlinarith only [hu,cost,n,show f.length≤L by omega,Nat.zero_le (L^2)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCNFCounter
