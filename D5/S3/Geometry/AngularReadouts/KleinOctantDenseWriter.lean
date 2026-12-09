/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantDenseWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantDenseWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite eight-stack writer materializes the exact dense SAT word on every well-formed sparse input. Its quadratic bound includes row initialization, all literal updates, both unary headers and final output reversal. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantDenseWriter
set_option autoImplicit false
open Complexity StackProgram KleinOctantClauseWriter KleinOctantLiteralRows KleinOctantLiteralListReduction

private def visit := whileCounter (k:=7) 5 clause
private theorem scan (f : SAT.CNF) (n : ℕ) (out : Word)
    (ok : ∀ c∈f, ∀ l∈c, l.var<n) :
    ∃ t, t≤20*(SAT.writeValues SAT.encodeClause f).length+(14*n+17)*f.length+2 ∧
      Exec visit visit.start (state (SAT.writeValues SAT.encodeClause f) [] 0 f.length n out) t
        (true,state [] [] 0 0 n ((rows n f).reverse++out)) := by
  induction f generalizing out with
  | nil => exact ⟨2,by simp [SAT.writeValues],exec_whileCounter_done 5 clause _ rfl⟩
  | cons c f ih =>
    let tail := SAT.writeValues SAT.encodeClause f
    obtain ⟨t,ht,row⟩ := exec_clause c tail f.length n out (ok c (by simp))
    obtain ⟨s,hs,rest⟩ := ih ((cells c n 0).reverse++out) (fun d mem => ok d (by simp [mem]))
    have e := exec_whileCounter_next (k:=7) 5 clause
      (r:=state (SAT.encodeClause c++tail) [] 0 (f.length+1) n out) (b:=true) (tail:=unary f.length)
      (by apply List.replicate_succ) (by rw [set5]; exact row) rest
    refine ⟨t+s+1,?_,?_⟩
    · simp only [SAT.writeValues,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · simp only [rows,List.flatMap_cons,List.reverse_append,List.append_assoc]
      exact e

private def countInput := StackWords.length (k:=7) 0 6 2
private def header := seq (StackWords.copy (k:=7) 5 7 2) (seq (push 7 false)
  (seq (StackWords.copy 6 4 2) (seq (StackWords.transfer 4 7) (push 7 false))))
private def dimensionBits (c n : ℕ) := SAT.writeNat c++SAT.writeNat n

private theorem header_run (xs : Word) (c n : ℕ) :
    Exec header header.start (state xs [] 0 c n []) (5*c+7*n+18) (true,state xs [] 0 c n (dimensionBits c n).reverse) := by
  have a := StackWords.exec_copy (k:=7) 5 7 2 (by decide) (by decide) (by decide) (state xs [] 0 c n []) rfl
  change Exec _ _ _ (0+5*(unary c).length+6) (true,StackMachine.set _ 7 (unary c)) at a
  rw [set7,List.length_replicate] at a
  have pushEnd (out : Word) : Exec (push (k:=7) 7 false) false (state xs [] 0 c n out) 2
      (true,state xs [] 0 c n (false::out)) := by rw [←set7 xs [] 0 c n out (false::out)]; exact exec_push ..
  let first := false::unary c
  have b := pushEnd (unary c)
  have d := StackWords.exec_copy (k:=7) 6 4 2 (by decide) (by decide) (by decide) (state xs [] 0 c n first) rfl
  change Exec _ _ _ (0+5*(unary n).length+6) (true,StackMachine.set _ 4 (unary n)) at d
  rw [set4,List.length_replicate] at d
  have e := StackWords.exec_transfer (k:=7) 4 7 (by decide) (state xs [] n c n first)
  change Exec _ _ _ (2*(unary n).length+2) (true,StackMachine.set (StackMachine.set _ 4 (unary 0)) 7 ((unary n).reverse++first)) at e
  rw [set4,set7,List.length_replicate,List.reverse_replicate] at e
  have run := exec_seq _ _ a (exec_seq _ _ b (exec_seq _ _ d (exec_seq _ _ e (pushEnd _))))
  have eq : (dimensionBits c n).reverse=false::(unary n++first) := by simp [dimensionBits,StackParse.writeNat_eq,first]
  rw [eq,show 5*c+7*n+18=(0+5*c+6)+(2+((0+5*n+6)+(2*n+2+2))) by omega]
  exact run

def writer := seq countInput (seq (StackParse.readUnary (k:=7) 0 5)
  (seq header (seq visit (StackWords.transfer 7 0))))
private def headerEnc := StackWords.copyMapEncoding.sum (Encoding.bool.sum
  (StackWords.copyMapEncoding.sum ((Encoding.fin 3).sum Encoding.bool)))
def encoding := StackWords.copyMapEncoding.sum (StackParse.readUnaryEncoding.sum (headerEnc.sum
  ((Encoding.bool.sum KleinOctantClauseWriter.encoding).sum (Encoding.fin 3))))

theorem exec_encoded (f : SAT.CNF) :
    let xs := SAT.encode f
    ∃ t regs, t≤200*(xs.length+1)^2 ∧ Exec writer writer.start (state xs [] 0 0 0 []) t (true,regs) ∧ regs 0=table f := by
  let xs := SAT.encode f
  let tail := SAT.writeValues SAT.encodeClause f
  let n := xs.length
  let c := f.length
  have count := StackWords.exec_length (k:=7) 0 6 2 (by decide) (by decide) (by decide) (state xs [] 0 0 0 []) rfl
  change Exec _ _ _ (0+5*n+6) (true,StackMachine.set _ 6 (unary n)) at count
  rw [set6] at count
  have read := StackParse.exec_readUnary_encoded (k:=7) 0 5 (by decide) c tail (state xs [] 0 0 n []) rfl
  rw [set0,set5] at read
  have name := header_run tail c n
  obtain ⟨s,hs,all⟩ := scan f n (dimensionBits c n).reverse (fun _ hc _ hl => index_lt hc hl)
  have output : (rows n f).reverse++(dimensionBits c n).reverse=(table f).reverse := by
    rw [←List.reverse_append,table_eq]
    simp [dimensionBits,c,n,xs]
  rw [output] at all
  have endRow := StackWords.exec_transfer (k:=7) 7 0 (by decide) (state [] [] 0 0 n (table f).reverse)
  change Exec _ _ _ (2*(table f).reverse.length+2)
    (true,StackMachine.set (StackMachine.set _ 7 []) 0 ((table f).reverse.reverse++[])) at endRow
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at endRow
  have run := exec_seq _ _ count (exec_seq _ _ read (exec_seq _ _ name (exec_seq _ _ all endRow)))
  refine ⟨_,_,?_,run,StackMachine.set_same ..⟩
  change 0+5*n+6+(0+2*c+4+(5*c+7*n+18+(s+(2*(table f).length+2))))≤200*(n+1)^2
  have sz : n=c+1+tail.length := by simp [n,c,xs,tail,SAT.encode,SAT.writeList]
  have hc : c≤n := by omega
  have len := table_length f
  change (table f).length≤2*n^2+2*n+2 at len
  change s≤20*tail.length+(14*n+17)*c+2 at hs
  have le := Nat.mul_le_mul_left (14*n+17) hc
  ring_nf at hs le len ⊢
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantDenseWriter
