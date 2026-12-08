/- GID: D5/S3/Geometry/AngularReadouts/SelectorPathMultiplicity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SelectorPathMultiplicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two accepted oriented witnesses of the same three-literal board have distinct numbers of physical six-frame paths at a fixed center. -/
import D5.S3.Geometry.AngularReadouts.SixFrameResidueLifts
import D5.S3.Geometry.AngularReadouts.BicliqueSingleExclusion

namespace D5.S3.Geometry.AngularReadouts.SelectorPathMultiplicity
open ThreeLiteralWireContraction BicliqueReferenceWindows BicliqueUnlistedSAT BicliqueRootedSAT
open UnitBicliqueWindows BicliqueSupportWindows StarQuotientWeights MixedStarGaps GapStarEdges
open SixFrameResidueLifts TwoStepLiftMultiplicity PartialSlotFeasibility
set_option autoImplicit false

def exampleFormula : Formula 2 1 := fun (_,t) => (if t=0 then 0 else 1,true)

def witness (first : Bool) : Vertex 12 15 → Fin 9 :=
  let xs : Fin 3 → Fin 9 := if first then ![2,0,0] else ![0,2,1]
  let ys : Fin 6 → Fin 9 := if first then ![6,1,1,7,7,4] else ![4,4,7,7,7,6]
  lift (0,true) (Sum.elim xs ys)

private theorem admitted : ∀ b, (witness b (left (.inr 0))=0 ∧ witness b (left (.inr 1)) ≠ 8) ∧
    ∀ i j, permits (instanceLabels exampleFormula i j) (witness b (.inl i)) (witness b (.inr j)) := by
  decide +kernel

theorem valid (b : Bool) :
    (∀ q ∈ rowsFor exampleFormula, passes (witness b) q) ∧ witness b (left (.inr 1)) ≠ 8 := by
  obtain ⟨⟨root,orientation⟩,edges⟩ := admitted b
  exact ⟨(StarRootPin.fixed ..).mpr ⟨root,(BicliqueSupportWindows.valid ..).mpr edges⟩,orientation⟩

abbrev PathFamily (b : Bool) (h : Fin 9) := (ij : Fin 12 × Fin 15) →
  Chunk (instanceLabels exampleFormula ij.1 ij.2) h (witness b (.inl ij.1)) (witness b (.inr ij.2))

theorem multiplicity (h : Fin 9) (b : Bool) :
    Nat.card (PathFamily b h) = if b then 9^141 else 2*9^141 := by
  change Nat.card ((ij : Fin 12 × Fin 15) → Chunk _ _ _ _) = _
  rw [board_count]
  cases b <;> decide +kernel

theorem different (h : Fin 9) : Nat.card (PathFamily true h) < Nat.card (PathFamily false h) := by
  rw [multiplicity,multiplicity]
  decide

end D5.S3.Geometry.AngularReadouts.SelectorPathMultiplicity
