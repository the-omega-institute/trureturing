/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictCosts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictCosts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Give the complete instruction count of the occurrence-clique transducer in terms of source bits, output bits, occurrences, clauses and edges. Bound it cubically for a raw CNF. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueConflictSuffix

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictCosts
open Complexity
open SAT (CNF Clause encode encodeClause encodeLiteral writeValues)
open KleinOctantSATClauseConflictFan (edges)
open KleinOctantSATClauseConflictSweep (clique rows ticks localTime bodyTime)
open KleinOctantSATFormulaGraphWords (edgeBits)
open KleinOctantSATFirstTrueConflictSuffix (cut)
set_option autoImplicit false

def pairs : ℕ → ℕ
  | 0 => 0
  | n+1 => n+pairs n

theorem twice_pairs (n : ℕ) : 2*pairs n+n=n^2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pairs]; nlinarith only [ih]

private theorem pairs_add (n m : ℕ) : pairs (n+m)=pairs n+pairs m+n*m := by
  nlinarith only [twice_pairs (n+m),twice_pairs n,twice_pairs m]

private theorem fan_length (x y n : ℕ) : (edges x y n).length=n := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => simp [edges,ih]

private theorem clique_length (x n : ℕ) : (clique x n).length=pairs n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [clique,fan_length,ih,pairs]

private theorem local_cost (x : ℕ) (c : Clause) : let n := c.length
    localTime x c=3*(writeValues encodeLiteral c).length+24*n+6*x*n+
      18*pairs n+5*((clique x n).flatMap edgeBits).length+2 := by
  induction c generalizing x with
  | nil => rfl
  | cons l c ih =>
    simp only [localTime,ih,KleinOctantSATClauseConflictFan.ticks,List.length_cons,clique,pairs,
      List.flatMap_append,List.length_append,writeValues,encodeLiteral,List.cons_append,List.length_cons,SATBounds.writeNat_length]
    ring

private theorem body_cost (x : ℕ) (f : CNF) : let m := f.flatten.length; let es := rows x f
    bodyTime x f=3*(writeValues encodeClause f).length+23*m+6*x*m+6*pairs m+
      12*es.length+5*(es.flatMap edgeBits).length+4*f.length+2 := by
  induction f generalizing x with
  | nil => rfl
  | cons c f ih =>
    simp only [bodyTime,ih,local_cost,writeValues,encodeClause,SAT.writeList,rows,List.flatMap_append,
      List.length_append,List.length_cons,List.flatten_cons,clique_length,pairs_add,SATBounds.writeNat_length]
    ring

theorem exact_time (x : ℕ) (f : CNF) : let m := f.flatten.length; let es := rows x f
    ticks x f=3*(encode f).length+23*m+3*f.length+6*x*m+6*pairs m+
      12*es.length+5*(es.flatMap edgeBits).length+3 := by
  simp only [ticks,body_cost,encode,SAT.writeList,List.length_append,SATBounds.writeNat_length]
  ring

private theorem number_edges (x : ℕ) (f : CNF) : (rows x f).length≤pairs f.flatten.length := by
  induction f generalizing x with
  | nil => rfl
  | cons c f ih =>
    simp only [rows,List.flatten_cons,List.length_append,clique_length,pairs_add]
    have h := ih (x+c.length)
    omega

private theorem fit_clique (x n : ℕ) (e : ℕ × ℕ) (he : e∈clique x n) : e.1<x+n ∧ e.2<x+n := by
  have fan (a y n : ℕ) (h : e∈edges a y n) : e.1=a ∧ e.2<y+n := by
    induction n generalizing y with
    | zero => contradiction
    | succ n ih =>
      rcases List.mem_cons.mp h with rfl|h
      · simp
      · have := ih (y+1) h; omega
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_append.mp he with h|h
    · have := fan x (x+1) n h; omega
    · have := ih (x+1) h; omega

private theorem fit (x : ℕ) (f : CNF) (e : ℕ × ℕ) (he : e∈rows x f) :
    e.1<x+f.flatten.length ∧ e.2<x+f.flatten.length := by
  induction f generalizing x with
  | nil => contradiction
  | cons c f ih =>
    simp only [List.flatten_cons,List.length_append]
    rcases List.mem_append.mp he with h|h
    · have := fit_clique x c.length e h; omega
    · have := ih (x+c.length) h; omega

theorem source_bound (f : CNF) : let L := (encode f).length
    ticks (cut f) f≤30*(L+1)^3 := by
  let L := (encode f).length
  let m := f.flatten.length
  let x := cut f
  let es := rows x f
  have c := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at c
  change f.length+m≤L at c
  have dn : (KleinOctantSATFirstTrueVertexNumbers.nameList f).length≤L :=
    (List.length_filter_le ..).trans_eq List.length_range
  have hx : x≤2*L := by dsimp only [x,cut]; omega
  have sq := Nat.pow_le_pow_left (show m≤L by omega) 2
  have eN := number_edges x f
  change es.length≤pairs m at eN
  have tb := twice_pairs m
  have eb : es.length≤L^2 := by omega
  have size (rs : List (ℕ × ℕ)) (hr : ∀ e∈rs, e.1<x+m ∧ e.2<x+m) :
      (rs.flatMap edgeBits).length≤rs.length*(6*L+2) := by
    induction rs with
    | nil => simp
    | cons a rs ih =>
      have one := hr a (List.mem_cons_self ..)
      have rest := ih (fun b hb => hr b (List.mem_cons_of_mem _ hb))
      simp [edgeBits,Nat.add_mul] at *
      omega
  have bits := (size es (fit x f)).trans (Nat.mul_le_mul_right _ eb)
  have prod := Nat.mul_le_mul hx (show m≤L by omega)
  rw [exact_time]
  change 3*L+23*m+3*f.length+6*x*m+6*pairs m+12*es.length+5*(es.flatMap edgeBits).length+3≤30*(L+1)^3
  nlinarith only [bits,prod,eb,sq,tb,c,Nat.zero_le L,Nat.zero_le m,Nat.zero_le f.length,Nat.zero_le (L^2)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictCosts
