/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPropagationExamples
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPropagationExamples
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four unrestricted positive clauses need two strict rounds and then no winner branching. Every singleton winner on every Fano line extends to a parity solution, although the seven exact-one constraints are jointly inconsistent. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantWinnerTests

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPropagationExamples
open KleinOctantParityClosure KleinOctantWinnerTests ExactOneRookBlocks
set_option autoImplicit false
set_option maxRecDepth 5000
def four : Formula 6 4 := ![![1,2,3],![0,1,4],![0,4,5],![0,3,4]]
def fano : Formula 7 7 := fun i => ![i,i+1,i+3]
def full {v : ℕ} (_ : Fin v) (_ : Bool) := true

theorem four_rounds : scan four full ∅={1,3} ∧ scan four full {1,3}={1,3,5} ∧
    scan four full {1,3,5}={1,3,5} := by decide +kernel

theorem four_covered (c : Fin 4) : ∃ j, four c j ∈ ({1,3,5} : Finset (Fin 6)) := by
  revert c; decide +kernel

theorem four_solutions (a : Fin 6 → Bool) : Satisfies four a ↔
    a=![false,false,true,false,true,false] ∨ a=![true,false,true,false,false,false] := by
  revert a; unfold Satisfies ExistsUnique; decide +kernel

theorem fano_supports (c : Fin 7) (j : Fin 3) : testWinner fano full ∅ c j=true := by
  revert c j; decide +kernel

theorem fano_closed : closed fano (fun _ _ => True)=∅ := by
  have fix : step fano (fun _ _ => True) ∅=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases (mem_step ..).mp hx with old|⟨c,j,_,no⟩
    · exact Finset.notMem_empty _ old
    · apply no
      simpa [full] using (test_iff fano full ∅ c j).mp (fano_supports c j)
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => Finset.notMem_empty x (least _ _ fix 7 hx))

theorem fano_unsat : ¬∃ a, Satisfies fano a := by
  unfold Satisfies ExistsUnique
  decide +kernel

end D5.S3.Geometry.AngularReadouts.KleinOctantPropagationExamples
