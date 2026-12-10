/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCountingTableau
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCountingTableau
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count deterministic finite tableaux via their first row. Every accepted initial row extends to exactly one satisfying assignment of the complete one-hot CNF. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATOneHotModelCount

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCountingTableau
open Complexity CSPSAT Tableau
open KleinOctantSATFirstTrueBijection (Sat)
set_option autoImplicit false
variable {w d : ℕ} (s : System w d) (T : ℕ) (first last : Instance (w+1) d)

abbrev Good := {r : Row w d // Satisfied r first ∧ Satisfied (iterate s T r) last}

private def record (r : Good s T first last) :
    {h : Valuation ((T+1)*(w+1)) d // Satisfied h (problem s T first last)} := by
  refine ⟨historyOf s T r.val,(problem_correct ..).mpr ⟨?_,?_,?_⟩⟩
  · simpa only [historyOf_row,Fin.val_zero,iterate] using r.property.1
  · intro t; simp only [historyOf_row,Fin.val_succ,Fin.val_castSucc,iterate]
  · simpa only [historyOf_row,Fin.val_last] using r.property.2

private theorem cell_surj (j : Fin ((T+1)*(w+1))) : ∃ t i, cell t i=j := by
  let a := finProdFinEquiv.symm j
  refine ⟨a.1,a.2,Fin.ext ?_⟩
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
  change a.2.val+(w+1)*a.1.val=j.val at h
  simpa [cell,Nat.mul_comm,Nat.add_comm] using h

noncomputable def rowsToCNF : Good s T first last ≃ Sat (CSPSAT.encode (problem s T first last)) := by
  apply Equiv.trans _ (KleinOctantSATOneHotModelCount.models _)
  apply Equiv.ofBijective (record s T first last)
  constructor
  · intro a b eq
    have rows := congrArg (fun h => rowAt h.val 0) eq
    apply Subtype.ext
    change rowAt (historyOf s T a.val) 0=rowAt (historyOf s T b.val) 0 at rows
    simpa [historyOf_row,iterate] using rows
  · intro h
    obtain ⟨hi,ht,hf⟩ := (problem_correct s T first last h.val).mp h.property
    have rowEq := rowAt_iterate_of_transitions s T h.val ht
    rw [rowEq] at hf
    refine ⟨⟨rowAt h.val 0,hi,hf⟩,?_⟩
    apply Subtype.ext; funext j
    obtain ⟨t,i,rfl⟩ := cell_surj T j
    change rowAt (historyOf s T (rowAt h.val 0)) t i=rowAt h.val t i
    rw [historyOf_row]
    exact congrFun (rowEq t).symm i

end D5.S3.Geometry.AngularReadouts.KleinOctantSATCountingTableau
