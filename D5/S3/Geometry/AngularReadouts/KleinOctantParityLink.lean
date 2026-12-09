/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantParityLink
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantParityLink
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five positive exact-one clauses have a unique extension for each equal terminal pair. Their odd parity relaxation extends all four terminal pairs and supports every local singleton. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantParityClosure

namespace D5.S3.Geometry.AngularReadouts.KleinOctantParityLink
open ExactOneRookBlocks KleinOctantParityClosure
set_option autoImplicit false

def link : Formula 7 5 := ![![0,1,6],![1,2,4],![2,3,6],![1,3,5],![0,2,5]]
def encode (b : Bool) : Fin 7 → Bool := ![b,false,false,b,true,!b,!b]
theorem endpoints (b : Bool) : encode b 0=b ∧ encode b 3=b := ⟨rfl,rfl⟩
theorem exact (a : Fin 7 → Bool) : Satisfies link a ↔ a=encode (a 0) := by
  revert a; unfold Satisfies ExistsUnique; decide +kernel

def Parity (a : Fin 7 → Bool) := ∀ c, odd (a ∘ link c)
theorem extend_pair (u v : Bool) : ∃ a, Parity a ∧ a 0=u ∧ a 3=v := by
  revert u v; unfold Parity odd; decide +kernel
theorem extend_winner (c : Fin 5) (j : Fin 3) :
    ∃ a, Parity a ∧ ∀ i, a (link c i)=decide (i=j) := by
  revert c j; unfold Parity odd; decide +kernel

end D5.S3.Geometry.AngularReadouts.KleinOctantParityLink
