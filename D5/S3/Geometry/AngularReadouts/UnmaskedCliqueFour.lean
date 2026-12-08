/- GID: D5/S3/Geometry/AngularReadouts/UnmaskedCliqueFour
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnmaskedCliqueFour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual K4 compiler output admits an unpinned, unmasked unit-slab witness first arriving at its final raw letter although K4 has no proper three-coloring. -/
import D5.S3.Geometry.AngularReadouts.ExactArrivalProjection

namespace D5.S3.Geometry.AngularReadouts.UnmaskedCliqueFour
open BlueprintRayAddress IntervalGraphCompiler ExactArrivalProjection UnitSlabRecords
open SparseSlotOrientations SparsePinnedRay
set_option autoImplicit false

def edges : List (Edge 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def point : Ray := (48581933096769680884387619265,5333391066872569912754911859,1)

theorem windows_and_depth :
    length edges=66 ∧ (compile edges).length=32 ∧ point≤box (length edges) ∧
    verify (∅ : Pins (length edges)) (compile edges) 0 point=true ∧
    firstDepth point=some (3*length edges) := by decide +kernel

theorem uncolorable : ¬ ∃ c : Coloring 4, Proper c edges := by decide

/-- Removing the two-slot support test fails even on simple graphs and with exact final arrival. -/
theorem false_positive :
    (∃ p ≤ box (length edges), verify (∅ : Pins (length edges)) (compile edges) 0 p=true ∧
      firstDepth p=some (3*length edges)) ∧ ¬∃ c : Coloring 4, Proper c edges :=
  ⟨⟨point,windows_and_depth.2.2⟩,uncolorable⟩

end D5.S3.Geometry.AngularReadouts.UnmaskedCliqueFour
