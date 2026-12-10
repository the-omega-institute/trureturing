/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueClauseCounter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueClauseCounter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Execute the literal counter for all fields of a counted clause with no external initialization between calls. Account for prefix updates and cleanup, and add the exact clause graph contribution to the incoming counter. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueLiteralCounter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueClauseCounter
open Complexity StackProgram
open SAT (Clause Literal encodeLiteral encodeClause writeValues)
open StackMachine (set)
open KleinOctantSATFirstTrueLiteralCounter (idle nextSeen nextEdges literal_run)
open KleinOctantSATFirstTruePrefixMachine (fields)
open KleinOctantSATFirstTrueRowCounter (countRow scan probe_spec scan_correct)
open KleinOctantSATFirstTrueLiteralProbe (unary)
set_option autoImplicit false

private def finish (seen : Clause) (c : Clause) := c.foldl (fun s l => nextSeen l s) seen
private def walk := whileCounter (k:=10) 10 KleinOctantSATFirstTrueLiteralCounter.program
private def cleanup := StackWords.clear (k:=10) 7
def program := seq (StackParse.readUnary (k:=10) 0 10) (seq walk cleanup)

private theorem field_len (l : Literal) (s : Clause) : (fields (l::s)).length=l.var+2+(fields s).length := by
  simp only [fields,writeValues,List.length_append,SATBounds.encodeLiteral_length]
private theorem records (s : Clause) : s.length≤(fields s).length := by
  induction s with
  | nil => rfl
  | cons l s ih => rw [field_len,List.length_cons]; omega

private theorem fits_next (l : Literal) (seen c : Clause) (B : ℕ) (h : (fields seen).length+(fields (l::c)).length≤B) :
    (fields (nextSeen l seen)).length+(fields c).length≤B := by
  rw [field_len] at h
  unfold nextSeen
  split_ifs
  · omega
  · rw [field_len]; omega

private theorem walk_run (c seen : Clause) (j e visits B : ℕ) (tail : Word)
    (hf : (fields seen).length+(fields c).length≤B) (hj : j+c.length≤B) :
    ∃ t ≤ c.length*(27*B+42)+2, (fields (finish seen c)).length≤B ∧
      Exec walk walk.start (idle (fields c++tail) seen j e c.length) t
        (true,idle tail (finish seen c) (j+c.length) (scan c seen j e visits).1 0) := by
  induction c generalizing seen j e visits with
  | nil => exact ⟨2,by simp,by simpa [finish,fields,writeValues] using hf,exec_whileCounter_done _ _ (idle tail seen j e 0) rfl⟩
  | cons l c ih =>
    let s := nextSeen l seen
    let e' := nextEdges l seen j e
    let rest := fields c++tail
    obtain ⟨t,ht,h⟩ := literal_run l seen j e c.length rest
    have fc := fits_next l seen c B hf
    have jBound : j+1+c.length≤B := by simp only [List.length_cons] at hj; omega
    obtain ⟨u,hu,endBound,last⟩ := ih s (j+1) e' (visits+seen.length) fc jBound
    have dec : set (idle (encodeLiteral l++rest) seen j e (c.length+1)) 10 (unary c.length)=
        idle (encodeLiteral l++rest) seen j e c.length := by funext i; fin_cases i <;> rfl
    have run := exec_whileCounter_next 10 KleinOctantSATFirstTrueLiteralCounter.program
      (r:=idle (encodeLiteral l++rest) seen j e (c.length+1)) (b:=true) (tail:=unary c.length)
      rfl (by rw [dec]; exact h) last
    have len := records seen
    rw [field_len] at hf
    have hb : t+1≤27*B+42 := by omega
    refine ⟨t+u+1,?_,endBound,?_⟩
    · rw [List.length_cons,Nat.succ_mul]; omega
    · rw [show fields (l::c)++tail=encodeLiteral l++rest from List.append_assoc ..]
      simp only [scan,probe_spec,decide_eq_true_eq,List.length_cons]
      rw [show j+(c.length+1)=j+1+c.length by omega]
      exact run

private theorem shift (c : Clause) (e : ℕ) : (scan c [] 0 e 0).1=e+(countRow c).1 := by
  have s := scan_correct c [] [] (by simp) rfl e 0
  have z := scan_correct c [] [] (by simp) rfl 0 0
  simp only [List.length_nil,Nat.zero_add] at s z
  exact s.trans (congrArg (fun n => e+n) z.symm)

theorem clause_run (c : Clause) (e : ℕ) (tail : Word) : let B := (encodeClause c).length
    ∃ t ≤ c.length*(27*B+42)+7*B+12, Exec program program.start
      (idle (encodeClause c++tail) [] 0 e 0) t (true,idle tail [] c.length (e+(countRow c).1) 0) := by
  let B := (encodeClause c).length
  let w := fields c++tail
  let r := idle (encodeClause c++tail) [] 0 e 0
  have header := StackParse.exec_readUnary_encoded (k:=10) 0 10 (by decide) c.length w r (List.append_assoc ..)
  have mid : set (set r 0 w) 10 (unary c.length)=idle w [] 0 e c.length := by funext i; fin_cases i <;> rfl
  change Exec _ _ r (0+2*c.length+4) (true,set (set r 0 w) 10 (unary c.length)) at header
  rw [mid,Nat.zero_add] at header
  have sz : B=c.length+1+(fields c).length := by simp [B,SAT.encodeClause,SAT.writeList,fields]
  have fits : (fields []).length+(fields c).length≤B := by change 0+_≤B; omega
  have cols : 0+c.length≤B := by omega
  obtain ⟨u,hu,bound,h⟩ := walk_run c [] 0 e 0 B tail fits cols
  rw [shift,Nat.zero_add] at h
  let s := finish [] c
  let edges := e+(countRow c).1
  let cur := idle tail s c.length edges 0
  have clearS := StackWords.exec_clear (k:=10) 7 cur
  have eq1 : set cur 7 []=idle tail [] c.length edges 0 := by funext i; fin_cases i <;> rfl
  change Exec _ _ cur ((fields s).length+2) (true,set cur 7 []) at clearS
  rw [eq1] at clearS
  have run := exec_seq _ _ header (exec_seq _ _ h clearS)
  change (fields s).length≤B at bound
  exact ⟨_,by change _≤c.length*(27*B+42)+7*B+12; omega,run⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueClauseCounter
