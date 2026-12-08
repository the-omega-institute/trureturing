/- GID: D5/S3/Geometry/AngularReadouts/BicliqueSingleExclusion
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueSingleExclusion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single asymmetric prohibition at reference leaf one selects the positive orientation and preserves the number of satisfying assignments exactly. -/
import D5.S3.Geometry.AngularReadouts.BicliqueRootedSAT

namespace D5.S3.Geometry.AngularReadouts.BicliqueSingleExclusion
open NineResidueReference BicliqueReferenceWindows UnitBicliqueWindows BicliqueSupportWindows
open BicliqueUnlistedSAT BicliqueRootedSAT ThreeLiteralWireContraction StarQuotientWeights
set_option autoImplicit false
variable {n m : ℕ}

abbrev oriented (g : Labels n m) (p : Vertex n m → Palette) (w : Original (rooted g p)) :=
  w.val (left (.inr 1)) ≠ 8

theorem selects (g : Labels n m) (p : Vertex n m → Palette) (b : Bool) (c : Listed g p) :
    oriented g p (orientations g p (b,c)) ↔ b=true := by
  change (lift (0,b) c.val.val (left (.inr 1)) ≠ 8) ↔ b=true
  rw [lift_left]
  change (act (0,b) 1 ≠ 8) ↔ b=true
  cases b <;> decide

noncomputable def positive (g : Labels n m) (p : Vertex n m → Palette) :
    Listed g p ≃ {w : Original (rooted g p) // oriented g p w} :=
  Equiv.ofBijective (fun c => ⟨orientations g p (true,c),(selects g p true c).mpr rfl⟩) (by
    constructor
    · intro c d eq
      exact congrArg Prod.snd ((orientations g p).injective (congrArg Subtype.val eq))
    · rintro ⟨w,h⟩
      obtain ⟨⟨b,c⟩,rfl⟩ := (orientations g p).surjective w
      obtain rfl := (selects g p b c).mp h
      exact ⟨c,rfl⟩)

open scoped Classical in
theorem count (F : Formula n m) :
    Fintype.card {w : Original (rowsFor F) // oriented _ _ w} =
    Fintype.card {a : Assignment n // (toCNF F).eval a=true} := by
  let g := BicliquePairPorts.labels (BicliqueClauseSelectors.columns F)
  have same : Listed g (palette F) ≃ BicliquePositivePermanent.Supported F :=
    Equiv.subtypeEquivRight (fun _ => forall_congr' (fun _ => palette_exact ..))
  change Fintype.card {w : Original (rooted g (palette F)) // oriented g (palette F) w} = _
  exact (Fintype.card_congr (positive g (palette F))).symm.trans
    ((Fintype.card_congr same).trans (BicliquePositivePermanent.count F))

end D5.S3.Geometry.AngularReadouts.BicliqueSingleExclusion
