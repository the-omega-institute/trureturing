/- GID: D5/S3/Geometry/AngularReadouts/BicliqueRootedSAT
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueRootedSAT
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One extra spoke pins the reference origin, leaving exactly the two reflected normalized witnesses per satisfying assignment of the encoded three-literal formula. -/
import D5.S3.Geometry.AngularReadouts.StarRootPin
import D5.S3.Geometry.AngularReadouts.BicliqueUnlistedSAT

namespace D5.S3.Geometry.AngularReadouts.BicliqueRootedSAT
open BicliqueReferenceWindows UnitBicliqueWindows BicliqueSupportWindows BicliqueUnlistedSAT
open NineResidueReference StarQuotientWeights MixedStarGaps ThreeLiteralWireContraction
set_option autoImplicit false
variable {n m : ℕ}

def rooted (g : Labels n m) (p : Vertex n m → Palette) :=
  StarRootPin.checksAt (edges (n+9) (m+9)) (nameAt (augmented g p)) (left (.inr 0))

def reflect (g : Labels n m) (p : Vertex n m → Palette) (x : Bool × Listed g p) :
    Original (rooted g p) :=
  let w := equivalence g p ((0,x.1),x.2)
  ⟨w.val,(StarRootPin.fixed ..).mpr ⟨by change lift (0,x.1) _ (left (.inr 0))=0; cases x.1 <;> simp [act],w.property⟩⟩

noncomputable def orientations (g : Labels n m) (p : Vertex n m → Palette) :
    Bool × Listed g p ≃ Original (rooted g p) :=
  Equiv.ofBijective (reflect g p) (by
    constructor
    · rintro ⟨a,c⟩ ⟨b,d⟩ eq
      have same := congrArg (fun w : Original (rooted g p) => w.val) eq
      have lifted : equivalence g p ((0,a),c) = equivalence g p ((0,b),d) :=
        Subtype.ext same
      simpa using (equivalence g p).injective lifted
    · intro w
      obtain ⟨origin,h⟩ := (StarRootPin.fixed ..).mp w.property
      let raw : Original (windows (augmented g p)) := ⟨w.val,h⟩
      obtain ⟨⟨⟨t,b⟩,c⟩,eq⟩ := (equivalence g p).surjective raw
      have at0 := congrFun (congrArg Subtype.val eq) (left (.inr 0))
      change lift (t,b) _ (left (.inr 0)) = w.val (left (.inr 0)) at at0
      rw [origin] at at0
      have z : t=0 := by cases b <;> simpa [act] using at0
      subst t
      exact ⟨(b,c),Subtype.ext (congrArg (fun z : Original (windows (augmented g p)) => z.val) eq)⟩)

def rowsFor (F : Formula n m) := rooted (BicliquePairPorts.labels (BicliqueClauseSelectors.columns F)) (palette F)

open scoped Classical in
theorem count (F : Formula n m) : Fintype.card (Original (rowsFor F)) =
    2 * Fintype.card {a : Assignment n // (toCNF F).eval a=true} := by
  let g := BicliquePairPorts.labels (BicliqueClauseSelectors.columns F)
  have same : Listed g (palette F) ≃ BicliquePositivePermanent.Supported F :=
    Equiv.subtypeEquivRight (fun _ => forall_congr' (fun _ => palette_exact ..))
  change Fintype.card (Original (rooted g (palette F))) = _
  rw [← Fintype.card_congr (orientations ..),Fintype.card_prod,Fintype.card_congr same,BicliquePositivePermanent.count]
  rfl

theorem native (F : Formula n m) :
    let es := edges (n+m+9) (m*6+9)
    let ss := (true,left (.inr 0))::GapStarEdges.spokes es
    PartialSlotFeasibility.feasible (n:=3*(ss.map ends).length)
      (fun i => StarRootPin.prefixMask (GapStarEdges.mask es (nameAt (instanceLabels F))) i.val)
      (FixedSlotColoring.compile FixedSlotColoring.threeSlot (ss.map ends)) ↔ ∃ a : Assignment n, (toCNF F).eval a=true := by
  classical
  dsimp only
  rw [MixedStarGaps.native]
  change (∃ c, ∀ q ∈ rowsFor F, passes c q) ↔ _
  rw [← nonempty_subtype,← Fintype.card_pos_iff,count]
  simp [Fintype.card_pos_iff,nonempty_subtype]

end D5.S3.Geometry.AngularReadouts.BicliqueRootedSAT
