/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseQuotaReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseQuotaReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every CNF word maps to a paired face quota instance that accepts exactly the satisfiable source words. The number of literal occurrences bounds the conflict graph, and the final word length is quartic in the source bit length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseTransversals
import D5.S0.Computability.BinaryMachine.SATBounds

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseQuotaReduction
open Complexity.SAT Complexity.SATBounds KleinOctantSATAxisTableWords
open KleinOctantSATClauseConflictGraph (positions Occ row lit table)
open KleinOctantSATClauseTransversals (Top)
open KleinOctantSATIndependentQuotaWords (Accepts)
set_option autoImplicit false

def output (f : CNF) := KleinOctantSATQuotaWordVerifier.instanceWord (table f) f.length
def reduce (w : Word) := ((Complexity.SAT.decode w).map output).getD []

theorem output_iff (f : CNF) : Accepts (output f) ↔ Satisfiable f := by
  rw [Accepts,output,KleinOctantSATQuotaWordVerifier.reduction,KleinOctantSATClauseTransversals.satisfiable]
  constructor
  · rintro ⟨s,h,k⟩
    exact ⟨⟨s,(KleinOctantSATClauseConflictGraph.independent_iff f s).mp h,k⟩⟩
  · rintro ⟨s⟩
    exact ⟨s.val,(KleinOctantSATClauseConflictGraph.independent_iff f s.val).mpr s.property.1,s.property.2⟩

theorem correct (w : Word) : Complexity.SAT.SAT w ↔ Accepts (reduce w) := by
  cases h : Complexity.SAT.decode w with
  | none =>
    have no : ¬Complexity.SAT.SAT w := by rintro ⟨f,rfl,_⟩; simp at h
    simp [no,reduce,h,Accepts,KleinOctantSATQuotaWordVerifier.verify,KleinOctantSATAxisFileVerifier.header,readNat]
  | some f =>
    obtain rfl := KleinOctantListCodec.decode_iff.mp h
    simp [reduce,output_iff]

private theorem count_lits (f : CNF) : (positions f).length=(f.map List.length).sum := by
  rw [positions,List.length_flatMap]
  simp only [List.length_map]
  exact congrArg List.sum (by simpa only [List.map_map,Function.comp_def] using congrArg (List.map List.length) (List.map_get_finRange f))

private theorem clause_bound (c : Clause) : c.length≤(encodeClause c).length := by
  induction c with
  | nil => simp
  | cons l c ih => rw [List.length_cons,encodeClause_cons_length]; omega

theorem counts (f : CNF) : f.length+(positions f).length≤(Complexity.SAT.encode f).length := by
  rw [count_lits]
  induction f with
  | nil => decide
  | cons c f ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,encode_cons_length]
    have := clause_bound c; omega

theorem length_bound (w : Word) : (reduce w).length ≤ 6500*(w.length+1)^4 := by
  cases h : Complexity.SAT.decode w with
  | none => simp [reduce,h]
  | some f =>
    obtain rfl := KleinOctantListCodec.decode_iff.mp h
    rw [reduce,Complexity.SAT.decode_encode,Option.map_some,Option.getD_some]
    let T := table f
    let S := KleinOctantSATPathGraphFiles.target T
    let L := (Complexity.SAT.encode f).length
    have small := counts f
    change f.length+T.vertices≤L at small
    have ed := KleinOctantSATClauseConflictGraph.rows_bound f
    change T.rows≤T.vertices^2 at ed
    have er := ed.trans (Nat.pow_le_pow_left (show T.vertices≤L by omega) 2)
    obtain ⟨nv,nr⟩ := KleinOctantSATPathGraphFiles.sizes T
    change S.vertices=_ at nv
    change S.rows=_ at nr
    unfold KleinOctantSATPathGraphFiles.pathCount at nv nr
    have v : S.vertices ≤ 34*(L+1)^2 := by nlinarith only [nv,er,small,Nat.zero_le f.length,Nat.zero_le L,Nat.zero_le (L^2)]
    have r : S.rows ≤ 60*(L+1)^2 := by nlinarith only [nr,er,small,Nat.zero_le f.length]
    have prod := Nat.mul_le_mul r (Nat.mul_le_mul_left 3 v)
    have word := (file_bounds S).2
    change (KleinOctantSATQuotaWordVerifier.instanceWord T f.length).length≤6500*(L+1)^4
    simp only [KleinOctantSATQuotaWordVerifier.instanceWord,KleinOctantSATQuotaWordVerifier.pack,
      KleinOctantSATQuotaFileBoundary.offset,KleinOctantSATPathGraphFiles.pathCount,List.length_append,writeNat_length]
    change T.vertices+1+(T.vertices+T.vertices+(T.rows+T.vertices*2)*2+1+(f.length+1+(file S).length))≤_
    nlinarith only [v,r,prod,word,small,er,Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3),Nat.zero_le (L^4),Nat.zero_le f.length]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseQuotaReduction
