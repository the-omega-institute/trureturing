/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueAddressSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueAddressSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The physical scan emits one ordered pair of unary fields per literal and advances across empty clauses as well. All offset, loop and reverse-buffer operations are included in its polynomial time bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueAddressFields

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueAddressSweep
open Complexity StackProgram KleinOctantSATFirstTrueAddressFields
open KleinOctantSATFirstTrueClauseScan (fields)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (set)
set_option autoImplicit false

def rowRecords (base col n : ℕ) := (List.range' col n).map fun j => (j,base)
def addresses : ℕ → SAT.CNF → List (ℕ × ℕ)
  | _, [] => []
  | b, c::cs => rowRecords (b+c.length+1) 0 c.length ++ addresses (b+(SAT.encodeClause c).length) cs
def pack (xs : List (ℕ × ℕ)) := xs.flatMap fun (j,b) => record j b
def directory (f : SAT.CNF) := pack (addresses (f.length+1) f)

private def literalLoop := whileCounter (k:=8) 6 emit
private def closeClause := seq (StackWords.transfer (k:=8) 5 3) (StackWords.clear 4)
private def rowWriter := seq (header 6) (seq literalLoop closeClause)
private def rowLoop := whileCounter (k:=8) 7 rowWriter
def writer := seq (header 7) rowLoop

private theorem literals (c : SAT.Clause) (w out : Word) (b j u m B : ℕ)
    (hb : b ≤ B) (hj : j+c.length ≤ B) (hv : ∀ l∈c, l.var ≤ B) :
    ∃ t ≤ c.length*(12*B+20)+2,
    Exec literalLoop literalLoop.start (state (fields c ++ w) out b j u c.length m) t
      (true,state w ((pack (rowRecords b j c.length)).reverse ++ out) b (j+c.length)
        (u+(fields c).length) 0 m) := by
  induction c generalizing out j u with
  | nil => exact ⟨2,by simp,exec_whileCounter_done 6 emit _ rfl⟩
  | cons l c ih =>
    let rest := fields c ++ w
    let out' := (record j b).reverse ++ out
    have body := emit_run l rest out b j u c.length m
    obtain ⟨t,ht,tail⟩ := ih out' (j+1) (u+(SAT.encodeLiteral l).length) (by simp only [List.length_cons] at hj; omega)
      (fun k mem => hv k (by simp [mem]))
    let start := state (SAT.encodeLiteral l ++ rest) out b j u (c.length+1) m
    have ctr : start 6 = true::unary c.length := rfl
    have pop : set start 6 (unary c.length) = state (SAT.encodeLiteral l ++ rest) out b j u c.length m := by
      funext a; fin_cases a <;> rfl
    have e := exec_whileCounter_next 6 emit ctr (by rw [pop]; exact body) tail
    refine ⟨5*j+5*b+2*l.var+19+t+1,?_,?_⟩
    · have bound := hv l (by simp)
      simp only [List.length_cons,Nat.add_mul,one_mul] at hj ⊢
      omega
    · change Exec (whileCounter 6 emit) (.inl false) _ _ _
      simpa only [start,rest,out',fields,SAT.writeValues,List.length_cons,rowRecords,List.range'_succ,
        List.map_cons,pack,List.flatMap_cons,List.append_assoc,List.reverse_append,List.length_append,
        Nat.succ_add,Nat.add_succ,Nat.add_assoc] using e

private theorem close_run (w out : Word) (b j u m : ℕ) : Exec closeClause closeClause.start
    (state w out b j u 0 m) (2*u+2+(j+2)) (true,state w out (b+u) 0 0 0 m) := by
  let s := state w out b j u 0 m
  have transfer := StackWords.exec_transfer (k:=8) 5 3 (by decide) s
  have mid : set (set s 5 []) 3 ((s 5).reverse ++ s 3) = state w out (b+u) j 0 0 m := by
    change set (set s 5 []) 3 ((unary u).reverse ++ unary b) = _
    unfold unary
    rw [List.reverse_replicate,←List.replicate_add,Nat.add_comm u b]
    funext a; fin_cases a <;> rfl
  rw [mid,show (s 5).length=u from List.length_replicate] at transfer
  let midState := state w out (b+u) j 0 0 m
  have clear := StackWords.exec_clear (k:=8) 4 midState
  have last : set midState 4 [] = state w out (b+u) 0 0 0 m := by funext a; fin_cases a <;> rfl
  rw [last,show (midState 4).length=j from List.length_replicate] at clear
  exact exec_seq _ _ transfer clear

private theorem row_run (c : SAT.Clause) (w out : Word) (b m B : ℕ)
    (hb : b+(SAT.encodeClause c).length ≤ B) (hv : ∀ l∈c, l.var ≤ B) :
    ∃ t ≤ c.length*(12*B+20)+7*B+9, Exec rowWriter rowWriter.start
      (state (SAT.encodeClause c ++ w) out b 0 0 0 m) t
      (true,state w ((pack (rowRecords (b+c.length+1) 0 c.length)).reverse++out)
        (b+(SAT.encodeClause c).length) 0 0 0 m) := by
  have len : (SAT.encodeClause c).length = c.length+1+(fields c).length := by
    simp [SAT.encodeClause,SAT.writeList,fields]
  obtain ⟨t,ht,body⟩ := literals c w out (b+c.length+1) 0 0 m B (by omega) (by omega) hv
  simp only [Nat.zero_add] at body
  let z := (pack (rowRecords (b+c.length+1) 0 c.length)).reverse++out
  have endRow := close_run w z (b+c.length+1) c.length (fields c).length m
  have e := exec_seq _ _ (clause_header c.length b m (fields c++w) out) (exec_seq _ _ body endRow)
  refine ⟨3*c.length+3+(t+(2*(fields c).length+2+(c.length+2))),by omega,?_⟩
  change Exec (seq _ _) (.inl 0) _ _ _
  simpa only [SAT.encodeClause,SAT.writeList,fields,List.append_assoc,z,Nat.add_assoc,SATBounds.writeNat_length,List.length_append] using e

abbrev contents := SAT.writeValues SAT.encodeClause
def count (f : SAT.CNF) := f.flatten.length
private theorem rows_run (f : SAT.CNF) (w out : Word) (b B : ℕ)
    (hb : b+(contents f).length ≤ B) (hv : ∀ c∈f, ∀ l∈c, l.var≤B) :
    ∃ t ≤ count f*(12*B+20)+f.length*(7*B+10)+2, Exec rowLoop rowLoop.start
      (state (contents f ++ w) out b 0 0 0 f.length) t
      (true,state w ((pack (addresses b f)).reverse ++ out) (b+(contents f).length) 0 0 0 0) := by
  induction f generalizing b out with
  | nil => exact ⟨2,by simp [count],exec_whileCounter_done 7 rowWriter _ rfl⟩
  | cons c f ih =>
    let rest := contents f ++ w
    let out' := (pack (rowRecords (b+c.length+1) 0 c.length)).reverse ++ out
    have len : (contents (c::f)).length = (SAT.encodeClause c).length+(contents f).length := List.length_append ..
    obtain ⟨u,hu,row⟩ := row_run c rest out b f.length B (by omega) (hv c (by simp))
    obtain ⟨t,ht,tail⟩ := ih out' (b+(SAT.encodeClause c).length) (by omega) (fun k hk => hv k (by simp [hk]))
    let s := state (SAT.encodeClause c ++ rest) out b 0 0 0 (f.length+1)
    have pop : set s 7 (unary f.length) = state (SAT.encodeClause c ++ rest) out b 0 0 0 f.length := by
      funext a; fin_cases a <;> rfl
    have ctr : s 7=true::unary f.length := rfl
    have e := exec_whileCounter_next 7 rowWriter ctr (by rw [pop]; exact row) tail
    refine ⟨u+t+1,?_,?_⟩
    · simp only [count,List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul] at ht ⊢
      omega
    · change Exec (whileCounter 7 rowWriter) (.inl false) _ _ _
      simpa only [s,rest,out',addresses,pack,List.flatMap_append,List.reverse_append,List.length_cons,
        contents,SAT.writeValues,List.length_append,List.append_assoc,Nat.add_assoc] using e

theorem writer_run (f : SAT.CNF) :
    let L := (SAT.encode f).length
    ∃ t ≤ 60*(L+1)^2, Exec writer writer.start (state (SAT.encode f) [] 0 0 0 0 0) t
      (true,state [] (directory f).reverse L 0 0 0 0) := by
  let L := (SAT.encode f).length
  have len : L = f.length+1+(contents f).length := by
    change (SAT.writeNat f.length ++ contents f).length = _
    rw [List.length_append,SATBounds.writeNat_length]
  have item (c : SAT.Clause) : c.length ≤ (SAT.encodeClause c).length := by
    simp [SAT.encodeClause,SAT.writeList]; omega
  have allCounts (g : SAT.CNF) : count g ≤ (contents g).length := by
    induction g with
    | nil => rfl
    | cons c f ih =>
      simp only [count,List.flatten_cons,List.length_append,contents,SAT.writeValues] at ih ⊢
      have := item c
      omega
  obtain ⟨t,ht,rows⟩ := rows_run f [] [] (f.length+1) L (by omega)
    (fun c hc l hl => (KleinOctantLiteralListReduction.index_lt hc hl).le)
  simp only [List.append_nil] at rows
  have e := exec_seq _ _ (formula_header f.length (contents f)) rows
  refine ⟨3*f.length+3+t,?_,?_⟩
  · have p := Nat.mul_le_mul_right (12*L+20) (show count f ≤ L by have := allCounts f; omega)
    have q := Nat.mul_le_mul_right (7*L+10) (show f.length ≤ L by omega)
    change _ ≤ 60*(L+1)^2
    nlinarith only [p,q,ht,len,Nat.zero_le L,Nat.zero_le ((contents f).length),Nat.zero_le (L^2)]
  · change Exec (seq _ _) (.inl 0) _ _ _
    rw [←len] at e
    exact e

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueAddressSweep
