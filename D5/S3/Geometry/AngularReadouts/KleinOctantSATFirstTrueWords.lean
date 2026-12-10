/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueWords
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The binary first-true reduction rejects malformed input and produces a paired face quota word of length at most a quartic polynomial in the source length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTable

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueWords
open Complexity.SAT Complexity.SATBounds KleinOctantSATAxisTableWords
open KleinOctantSATClauseConflictGraph (positions lit)
open KleinOctantSATClauseFreeVariables KleinOctantSATFirstTrueTable
open KleinOctantSATIndependentQuotaWords (Accepts)
set_option autoImplicit false

def output (f : CNF) := KleinOctantSATQuotaWordVerifier.instanceWord (table f) (quota f)
def reduce (w : Word) := ((Complexity.SAT.decode w).map output).getD []

theorem output_iff (f : CNF) : Accepts (output f) ↔ Satisfiable f := by
  rw [output,accepts_iff]
  constructor
  · rintro ⟨b⟩
    exact ⟨assign f b.val,b.property⟩
  · rintro ⟨a,h⟩
    let b : Var f → Bool := fun v => a v.val
    obtain ⟨p⟩ := (KleinOctantSATClauseTransversals.eval_iff f a).mp h
    refine ⟨⟨b,(KleinOctantSATClauseTransversals.eval_iff f _).mpr ⟨fun r =>
      ⟨(p r).val,(p r).property.1,?_⟩⟩⟩⟩
    rw [KleinOctantSATClauseTransversals.truth,at_name]
    exact (KleinOctantSATClauseTransversals.truth _ _).mp (p r).property.2

theorem correct (w : Word) : Complexity.SAT.SAT w ↔ Accepts (reduce w) := by
  cases h : Complexity.SAT.decode w with
  | none =>
    have no : ¬Complexity.SAT.SAT w := by rintro ⟨f,rfl,_⟩; simp at h
    simp [no,reduce,h,Accepts,KleinOctantSATQuotaWordVerifier.verify,KleinOctantSATAxisFileVerifier.header,readNat]
  | some f =>
    obtain rfl := KleinOctantListCodec.decode_iff.mp h
    simp [reduce,output_iff]

theorem length_bound (w : Word) : (reduce w).length ≤ 1500000*(w.length+1)^4 := by
  cases h : Complexity.SAT.decode w with
  | none => simp [reduce,h]
  | some f =>
    obtain rfl := KleinOctantListCodec.decode_iff.mp h
    rw [reduce,Complexity.SAT.decode_encode,Option.map_some,Option.getD_some]
    let T := table f
    let S := KleinOctantSATPathGraphFiles.target T
    let L := (Complexity.SAT.encode f).length
    have occ := KleinOctantSATClauseQuotaReduction.counts f
    change f.length + (positions f).length ≤ L at occ
    obtain ⟨tv,te,k⟩ := graph_bounds f
    change T.vertices ≤ 3 * (positions f).length at tv
    change T.rows ≤ T.vertices^2 at te
    change quota f ≤ L at k
    have v : T.vertices ≤ 3*L := by omega
    have e := te.trans (Nat.pow_le_pow_left v 2)
    obtain ⟨nv,nr⟩ := KleinOctantSATPathGraphFiles.sizes T
    change S.vertices = _ at nv
    change S.rows = _ at nr
    unfold KleinOctantSATPathGraphFiles.pathCount at nv nr
    have sv : S.vertices ≤ 300*(L+1)^2 := by nlinarith only [nv,v,e,Nat.zero_le L,Nat.zero_le (L^2)]
    have sr : S.rows ≤ 550*(L+1)^2 := by nlinarith only [nr,v,e,Nat.zero_le L,Nat.zero_le (L^2)]
    have prod := Nat.mul_le_mul sr (Nat.mul_le_mul_left 3 sv)
    have word := (file_bounds S).2
    change (KleinOctantSATQuotaWordVerifier.instanceWord T (quota f)).length ≤ 1500000*(L+1)^4
    simp only [KleinOctantSATQuotaWordVerifier.instanceWord,KleinOctantSATQuotaWordVerifier.pack,
      KleinOctantSATQuotaFileBoundary.offset,KleinOctantSATPathGraphFiles.pathCount,List.length_append,writeNat_length]
    change T.vertices+1+(T.vertices+T.vertices+(T.rows+T.vertices*2)*2+1+(quota f+1+(file S).length)) ≤ _
    nlinarith only [sv,sr,prod,word,v,e,k,Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3),Nat.zero_le (L^4)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueWords
