/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantGridHardness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantGridHardness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cook–Levin hardness and the binary geometric compiler give a many-one reduction from every language with a polynomial-time machine verifier to the fixed-coordinate grid language. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATReduction
import D5.S0.Computability.BinaryMachine.SATHardness
import D5.S0.Computability.BinaryMachine.Reductions
import D5.S0.Computability.BinaryMachine.DecisionComposition

namespace D5.S3.Geometry.AngularReadouts.KleinOctantGridHardness
set_option autoImplicit false
open Complexity

/-- All reductions use finite binary words and polynomial-time single-tape transducers. -/
theorem np_hard : NPHard KleinOctantBinaryGrid.language :=
  sat_np_hard.of_reduction KleinOctantSATReduction.reduction

/-- A polynomial-time decision procedure for this grid yields one for each NP language. -/
theorem np_subset_p_of_grid_in_p (grid : InP KleinOctantBinaryGrid.language)
    {A : Language} (hA : InNP A) : InP A := by
  obtain ⟨f,time,correct⟩ := np_hard A hA
  obtain ⟨M,bound,decides⟩ := grid
  obtain ⟨N,runtime,accepts⟩ := DecisionComposition.preprocess time M bound
  exact ⟨N,runtime,fun x => (correct x).trans ((decides (f x)).trans (accepts x).symm)⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantGridHardness
