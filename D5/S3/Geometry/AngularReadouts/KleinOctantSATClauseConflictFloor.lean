/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictFloor
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictFloor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single repeated literal clause forces cubic unary output even with one variable. Transfer the byte lower bound to any single-tape source table emitter. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictCosts

import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictFloor
open Complexity
open SAT (CNF encode)
open KleinOctantSATClauseConflictSweep (clique rows)
open KleinOctantSATClauseConflictCosts (pairs)
open KleinOctantSATFirstTrueConflictSuffix (cut)
open KleinOctantSATFirstTrueSourceReduction (sourceFile)
open KleinOctantSATFormulaGraphWords (edgeBits serialize)
set_option autoImplicit false

private theorem fan_bytes (x y n : ℕ) : ((KleinOctantSATClauseConflictFan.edges x y n).flatMap edgeBits).length=
    n*(x+y+2)+pairs n := by
  induction n generalizing y with
  | zero => simp [KleinOctantSATClauseConflictFan.edges,pairs]
  | succ n ih =>
    simp only [KleinOctantSATClauseConflictFan.edges,List.flatMap_cons,List.length_append,edgeBits,SATBounds.writeNat_length,ih,pairs]
    ring

theorem clique_bytes (x n : ℕ) : ((clique x n).flatMap edgeBits).length=(2*x+n+1)*pairs n := by
  induction n generalizing x with
  | zero => simp [clique,pairs]
  | succ n ih =>
    rw [clique,List.flatMap_append,List.length_append,fan_bytes,ih,pairs]
    nlinarith only [KleinOctantSATClauseConflictCosts.twice_pairs n]

def family (k : ℕ) : CNF := [List.replicate (k+1) ⟨0,true⟩]

theorem source_length (k : ℕ) : (encode (family k)).length=3*(k+1)+3 := by
  have len (n : ℕ) : (SAT.writeValues SAT.encodeLiteral (List.replicate n ⟨0,true⟩)).length=2*n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,SAT.writeValues,SAT.encodeLiteral,ih]; omega
  simp [family,encode,SAT.encodeClause,SAT.writeList,SAT.writeValues,len]
  omega

private theorem offset (k : ℕ) : cut (family k)=2 := by
  have names : KleinOctantSATFirstTrueVertexNumbers.nameList (family k)=[0] := by
    rw [KleinOctantSATFirstTrueVertexNumbers.nameList,source_length]
    have occurs (i : ℕ) : KleinOctantSATFirstTrueVertexNumbers.occursName (family k) i=(0==i) := by
      simp [KleinOctantSATFirstTrueVertexNumbers.occursName,family,List.replicate_succ]
    have split : 3*(k+1)+3=1+(3*k+5) := by omega
    rw [split,List.range_add,List.filter_append]
    simp only [show List.range 1=[0] by decide,List.filter_cons,occurs,beq_self_eq_true,ite_true,List.filter_nil]
    have none : ((List.range (3*k+5)).map (1+·)).filter (KleinOctantSATFirstTrueVertexNumbers.occursName (family k))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      simp [occurs,Nat.one_add]
    rw [none]; rfl
  simp [cut,names]

theorem exact_bytes (k : ℕ) :
    2*((rows (cut (family k)) (family k)).flatMap edgeBits).length=(k+6)*k*(k+1) := by
  rw [offset]
  simp only [family,rows,List.length_replicate,List.append_nil,clique_bytes]
  have h := KleinOctantSATClauseConflictCosts.twice_pairs (k+1)
  have eq : 2*pairs (k+1)=k*(k+1) := by nlinarith only [h]
  calc
    _ = (k+6)*(2*pairs (k+1)) := by ring
    _ = _ := by rw [eq]; ring

theorem any_writer (k : ℕ) (M : Machine) (t : ℕ) (b : Bool) (tape : Tape)
    (run : runInput M t (encode (family k))=some (b,tape)) (out : tape.output=sourceFile (family k)) :
    (k+6)*k*(k+1)≤2*(3*(k+1)+3+2*t) := by
  let f := family k
  have bytes := runInput_output_length_le M t _ (b,tape) run
  change tape.output.length≤(encode (family k)).length+2*t at bytes
  rw [out,source_length] at bytes
  simp only [sourceFile,serialize,KleinOctantSATFirstTrueNumberedGraph.rows,KleinOctantSATFirstTrueConflictSuffix.layout,
    List.flatMap_append,List.length_append] at bytes
  have exact' := exact_bytes k
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictFloor
