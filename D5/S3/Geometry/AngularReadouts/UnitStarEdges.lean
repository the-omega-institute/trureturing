/- GID: D5/S3/Geometry/AngularReadouts/UnitStarEdges
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitStarEdges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six physical frames per edge realize the cycle on nine residues, preserving each normalized vertex assignment under arbitrary vertex weights. -/
import D5.S3.Geometry.AngularReadouts.GapStarEdges

namespace D5.S3.Geometry.AngularReadouts.UnitStarEdges
open MixedStarGaps StarQuotientWeights StarCutWords EdgeBlockPaths
set_option autoImplicit false
variable {V : Type}

abbrev Adj (x y : Fin 9) := y=x+1 ∨ y=x-1

def spokes (es : List (V × V)) : List (Spoke V) := GapStarEdges.spokes es
def mask (j : ℕ) := if j%3=2 then none else if j%6=3 then some unit else some zero

theorem exact (es : List (V × V)) (c : V → Fin 9) :
    (∀ q ∈ checks mask (spokes es) 0 none, passes c q) ↔ ∀ e ∈ es, Adj (c e.1) (c e.2) := by
  let pair : GapStarEdges.Names := (some unit,some zero)
  have hm : mask = GapStarEdges.tape (fun _ => pair) := by
    funext j
    simp [mask,GapStarEdges.tape,pair]
  have named : ∀ z w : Fin 9, GapStarEdges.permits pair z w ↔ Adj z w := by decide
  rw [hm]
  exact (GapStarEdges.exact es _ (fun _ => pair) c (fun _ => rfl)).trans (by simp only [named])

end D5.S3.Geometry.AngularReadouts.UnitStarEdges
