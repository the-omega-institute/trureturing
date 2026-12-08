/- GID: D5/S3/Geometry/AngularReadouts/PhaseCostLookup
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PhaseCostLookup
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single gate pass and a checked array lookup compute the exact cost of each shifted six-frame repeated-slot witness. -/
import D5.S3.Geometry.AngularReadouts.ShiftedPrefixWitness

namespace D5.S3.Geometry.AngularReadouts.PhaseCostLookup
open IntervalSlotReader TernaryWindowWitness ShiftedPrefixWitness
set_option autoImplicit false

private def phaseKey (t : Phase) (q : Fin 9) : List Gate → ℕ
  | [] => 0
  | g::gs =>
    let v := accumulate q g
    (shifted t v).val+3*phaseKey t v gs

def lookup (t : Phase) (gs : List Gate) := costAtKey (phaseKey t 1 gs)

theorem exact_cost (t : Phase) (gs : List Gate) (len : gs.length=6) :
    upper t gs=lookup t gs := by
  rw [upper,recorded_cost]
  obtain _|⟨a,gs⟩ := gs <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  obtain _|⟨b,gs⟩ := gs <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  obtain _|⟨c,gs⟩ := gs <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  obtain _|⟨d,gs⟩ := gs <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  obtain _|⟨e,gs⟩ := gs <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  obtain _|⟨f,gs⟩ := gs <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  obtain rfl : gs=[] := List.length_eq_zero_iff.mp (by omega)
  rfl

end D5.S3.Geometry.AngularReadouts.PhaseCostLookup
