/- GID: D5/S3/Geometry/AngularReadouts/StarRootPin
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarRootPin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prepending one incoming spoke with a zero terminal step fixes a chosen leaf at the center and preserves all previous bipartite gap checks. -/
import D5.S3.Geometry.AngularReadouts.BicliqueSupportWindows

namespace D5.S3.Geometry.AngularReadouts.StarRootPin
open MixedStarGaps GapStarEdges EdgeBlockPaths StarCutWords StarQuotientWeights UnitBicliqueWindows BicliqueSupportWindows
set_option autoImplicit false
variable {V : Type} {m n : ℕ}

def prefixMask (g : Mask) (k : ℕ) := if k<3 then (if k=2 then some zero else none) else g (k-3)

private theorem shifted (g : Mask) (ss : List (Spoke V)) (t : ℕ) (prev : Option (Option V)) :
    checks (prefixMask g) ss (t+3) prev = checks g ss t prev := by
  have shift (k : ℕ) : prefixMask g (k+3)=g k := by simp [prefixMask]
  induction ss generalizing t prev with
  | nil => rfl
  | cons e es ih =>
    cases prev <;> simp only [checks,shift,show t+3+2=t+2+3 by omega,show t+3+1=t+1+3 by omega,ih]

def checksAt (es : List (V × V)) (names : V × V → Names) (u : V) :=
  checks (prefixMask (GapStarEdges.mask es names)) ((true,u)::GapStarEdges.spokes es) 0 none

theorem fixed (es : List (V × V)) (names : V × V → Names) (u : V) (c : V → Fin 9) :
    (∀ q ∈ checksAt es names u, passes c q) ↔ c u=0 ∧ ∀ q ∈ GapStarEdges.rows es names, passes c q := by
  have zeroTest : ∀ x : Fin 9, allows (.one (some zero)) x ↔ x=0 := by unfold allows PartialSlotFeasibility.step; decide
  have returnOK : allows (.two (some zero) (some zero)) 0 := by decide
  simp only [checksAt,checks,List.forall_mem_cons,show (ends (true,u)).2=none from rfl,shifted _ _ 0]
  apply and_congr
  · simpa [passes,value,prefixMask] using zeroTest (c u)
  · cases es with
    | nil => simp [GapStarEdges.rows,GapStarEdges.spokes,checks]
    | cons e es =>
      simp only [GapStarEdges.rows,GapStarEdges.spokes,List.flatMap_cons,List.cons_append,List.nil_append,checks,List.forall_mem_cons]
      simp [passes,value,ends,GapStarEdges.mask,tape,returnOK]

theorem native (g : Labels m n) (u : Vertex m n) :
    let es := edges m n
    let ss := (true,u)::GapStarEdges.spokes es
    PartialSlotFeasibility.feasible (n:=3*(ss.map ends).length)
      (fun i => prefixMask (GapStarEdges.mask es (nameAt g)) i.val)
      (FixedSlotColoring.compile FixedSlotColoring.threeSlot (ss.map ends)) ↔
      ∃ c : Original (windows g), c.val u=0 := by
  dsimp only
  rw [MixedStarGaps.native]
  change (∃ c, ∀ q ∈ checksAt _ _ _ , passes c q) ↔ _
  simp only [fixed]
  exact ⟨fun ⟨c,z,h⟩ => ⟨⟨c,h⟩,z⟩,fun ⟨c,z⟩ => ⟨c.val,z,c.property⟩⟩

end D5.S3.Geometry.AngularReadouts.StarRootPin
