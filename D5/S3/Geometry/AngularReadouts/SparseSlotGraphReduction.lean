/- GID: D5/S3/Geometry/AngularReadouts/SparseSlotGraphReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SparseSlotGraphReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sparse input representation contains the fixed-slot three-colouring reduction with linearly many listed positions and windows; composing the two reductions bounds the size of the resulting 3-CNF. -/
import D5.S3.Geometry.AngularReadouts.SparseSlotThreeSAT
import D5.S3.Geometry.AngularReadouts.FixedSlotThreeColor

namespace D5.S3.Geometry.AngularReadouts.SparseSlotGraphReduction
open FixedSlotThreeColor SparseSlotOrientations FreeSlotPolynomial PartialSlotFeasibility
set_option autoImplicit false

def full (n : ℕ) (s : Name) : Pins n where
  entries := (List.finRange n).map fun i => ⟨i,s⟩
  nodupKeys := by simp [List.NodupKeys,List.keys,List.map_map,Function.comp_def,List.nodup_finRange]

theorem full_lookup (n : ℕ) (s : Name) (i : Fin n) : (full n s).lookup i=some s := by
  apply AList.mem_lookup_iff.mpr
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

variable {V : Type*} [DecidableEq V]

theorem hard (s : Name) (off : delta s≠0) (es : List (V×V)) :
    let out := tape s es
    feasible (full out.1 s).lookup out.2 ↔ Colorable 3 es := by
  simpa only [show (full (tape s es).1 s).lookup=(fun _ => some s) from funext (full_lookup _ _)]
    using reduction s off es

theorem graph_cnf (s : Name) (off : delta s≠0) (es : List (V×V)) :
    let out := tape s es
    let f := SparseSlotThreeSAT.formula (full out.1 s) out.2
    (Colorable 3 es ↔ ∃ v, f.Sat v) ∧ f.clauses.size≤103*(221*es.length+255) := by
  refine ⟨(hard s off es).symm.trans (SparseSlotThreeSAT.reduction ..),?_⟩
  obtain ⟨frames,windows,_⟩ := resources s es
  have bound := SparseSlotThreeSAT.clause_bound (full (tape s es).1 s) (tape s es).2
  simp only [full,List.length_map,List.length_finRange] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (by omega))

end D5.S3.Geometry.AngularReadouts.SparseSlotGraphReduction
