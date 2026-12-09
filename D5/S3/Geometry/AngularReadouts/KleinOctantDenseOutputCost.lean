/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantDenseOutputCost
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantDenseOutputCost
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One tautological clause mentioning every variable already forces quadratic output for this dense compiler. Any binary tape machine writing these exact files has superlinear worst-case running time. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBinaryCNF

namespace D5.S3.Geometry.AngularReadouts.KleinOctantDenseOutputCost
set_option autoImplicit false

open KleinOctantBinaryCNF KleinOctantBinaryFrame KleinOctantMixedClausePairs
open KleinOctantUniformVerifier KleinOctantClauseLayout
def taut (n : ℕ) : Matrix 1 (n+1) := fun _ _ _ => true
def sample (n : ℕ) := pack (source (taut n))

theorem lengths (n : ℕ) : (sample n).length=3*n+6 ∧
    (compile (sample n)).length=2568*n^2+11998*n+13733 := by
  have ok : models (taut n) (fun _ => true) := fun _ => ⟨0,rfl⟩
  constructor
  · rw [sample,length_pack]
    change 1+(n+1)+2+1*(n+1)*2=_
    omega
  · simp only [sample,compile,parse_pack,matrix_source]
    change (compileMatrix (taut n)).length=_
    rw [compileMatrix,ite_eq_left (inhabited_rows ok)]
    rw [target_length]
    unfold width denseInputBits
    ring

theorem write_lower (M : Complexity.Machine) (n fuel : ℕ) (t : Complexity.Tape)
    (run : Complexity.runInput M fuel (sample n)=some (true,t))
    (out : t.output=compile (sample n)) : 1284*n^2≤fuel := by
  have size := Complexity.runInput_output_length_le M _ _ _ run
  change t.output.length≤(sample n).length+2*fuel at size
  rw [out,(lengths n).1,(lengths n).2] at size
  omega

theorem no_linear_writer (M : Complexity.Machine) (C : ℕ) : ∃ xs : List Bool, ∀ fuel t,
    Complexity.runInput M fuel xs=some (true,t) → t.output=compile xs →
    C*(xs.length+1)<fuel := by
  refine ⟨sample (C+1),fun fuel t hr ho => ?_⟩
  have lower := write_lower M (C+1) fuel t hr ho
  rw [(lengths _).1]
  ring_nf at lower ⊢
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantDenseOutputCost
