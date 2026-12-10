/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallTernaryMajority
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallTernaryMajority
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For CNFs with at least one variable, non-strict majority reduces to strict positivity of the full Hall polynomial at a single matrix with entries in {0,1,2}. The comparison formula fixes one bit and leaves all remaining bits free. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedDifference

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallTernaryMajority
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATHallSignedDifference KleinOctantSATHallThreshold
open KleinOctantSATHallCNF (dim)
variable {b : ℕ}

def half (b : ℕ) : Formula (b+1) :=
  (Std.Sat.CNF.empty).add ((Std.Sat.CNF.Clause.empty).add 0 true)

theorem half_count (b : ℕ) : models (half b)=2^b := by
  classical
  let tail := Fin.consEquiv (fun _ : Fin (b+1) => Bool)
  let pick : (Fin b → Bool) ↪ (Fin (b+1) → Bool) :=
    ⟨fun a => tail (true,a),fun _ _ e => (Prod.mk.inj (tail.injective e)).2⟩
  have eq : univ.filter (fun a => (half b).eval a=true)=univ.map pick := by
    ext a
    obtain ⟨⟨flag,t⟩,rfl⟩ := tail.surjective a
    rw [mem_filter,mem_map]
    simp only [mem_univ,true_and]
    cases flag
    · simp [half,tail]
      intro x e
      exact Bool.noConfusion (Prod.mk.inj (tail.injective e)).1
    · exact ⟨fun _ => ⟨t,rfl⟩,fun _ => by simp [half,tail]⟩
  simp [models,eq]

theorem majority (F : Formula (b+1)) :
    0 < aeval (reduced F (half b)) (polynomial (bank (dim (switch F (half b))) (dim (switch F (half b))))) ↔
      2^b ≤ models F := by rw [compare_counts,half_count]

theorem matrix_order (F : Formula (b+1)) : dim (switch F (half b))=4*(b+1)+F.clauses.size+6 := by
  rw [order]
  have h : (half b).clauses.size=1 := rfl
  rw [h]
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallTernaryMajority
