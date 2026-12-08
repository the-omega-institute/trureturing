/- GID: D5/S3/Geometry/AngularReadouts/BicliqueUnlistedSAT
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueUnlistedSAT
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All selector residue lists are enforced by physical edges to a reference cycle. The resulting plain windows decide three-literal satisfiability and have eighteen normalized witnesses per model. -/
import D5.S3.Geometry.AngularReadouts.BicliqueReferenceWindows
import D5.S3.Geometry.AngularReadouts.BicliquePositivePermanent

namespace D5.S3.Geometry.AngularReadouts.BicliqueUnlistedSAT
open BicliqueReferenceWindows BicliqueSupportWindows UnitBicliqueWindows NineResidueReference
open ThreeLiteralWireContraction BicliqueClauseSelectors BicliqueSelectorPorts
open StarQuotientWeights EdgeBlockPaths PartialSlotFeasibility FixedSlotColoring MixedStarGaps
set_option autoImplicit false
variable {n m : ℕ}

private def name (d : Fin 5) : FreeSlotPolynomial.Name := ⟨(0,⟨d.val,by omega⟩),by decide +revert⟩

/-- The unordered pair is the translate of a symmetric two-point difference set. -/
def pair (a b : Z) : Palette :=
  let d := 5*(b-a)
  let magnitude : Fin 5 := ⟨min d.val (9-d.val),by have := d.isLt; omega⟩
  ⟨5*(a+b),(some (name magnitude),some StarCutWords.zero)⟩

theorem pair_exact : ∀ a b x : Z, (pair a b).admits x ↔ x=a ∨ x=b := by unfold Palette.admits; decide

def triple : Palette := ⟨1,(some (name 4),some (name 4))⟩
theorem triple_exact : ∀ x : Z, triple.admits x ↔ x.val<3 := by unfold Palette.admits; decide

def portPalette (keep : Z → Bool) :=
  let points := (List.finRange 9).filter keep
  pair (points.headD 0) (points.getLastD 0)

private theorem port_exact : ∀ b t x, (portPalette (exclude b t).keep).admits x ↔ (exclude b t).keep x=true := by unfold Palette.admits; decide

def palette (F : Formula n m) : Vertex (n+m) (m*6) → Palette
  | .inl i => Sum.elim (fun _ => pair 0 2) (fun _ => triple) (finSumFinEquiv.symm i)
  | .inr j => portPalette (columns F j).keep

theorem palette_exact (F : Formula n m) (i : Vertex (n+m) (m*6)) (x : Z) :
    (palette F i).admits x ↔ BicliquePositivePermanent.listed F i x=true := by
  cases i with
  | inl i =>
    obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
    cases s <;> simp [palette,BicliquePositivePermanent.listed,pair_exact,triple_exact]
  | inr j =>
    obtain ⟨⟨c,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    simp [palette,BicliquePositivePermanent.listed,columns,port,port_exact]

def instanceLabels (F : Formula n m) := augmented (BicliquePairPorts.labels (columns F)) (palette F)

def witnesses (F : Formula n m) :
    Frame × BicliquePositivePermanent.Supported F ≃ Original (windows (instanceLabels F)) :=
  (Equiv.prodCongr (Equiv.refl Frame) (Equiv.subtypeEquivRight (fun _ => forall_congr' (fun _ => (palette_exact ..).symm)))).trans
    (equivalence _ _)

open scoped Classical in
theorem count (F : Formula n m) : Fintype.card (Original (windows (instanceLabels F))) =
    18 * Fintype.card {a : Assignment n // (toCNF F).eval a=true} := by
  rw [← Fintype.card_congr (witnesses F),Fintype.card_prod,BicliquePositivePermanent.count]
  rfl

theorem native (F : Formula n m) :
    let es := edges (n+m+9) (m*6+9)
    feasible (n:=3*((GapStarEdges.spokes es).map ends).length)
      (fun i => GapStarEdges.mask es (nameAt (instanceLabels F)) i.val)
      (compile threeSlot ((GapStarEdges.spokes es).map ends)) ↔ ∃ a : Assignment n, (toCNF F).eval a=true := by
  dsimp only
  rw [MixedStarGaps.native]
  change (∃ c, ∀ q ∈ windows (instanceLabels F), passes c q) ↔ _
  rw [← nonempty_subtype,← (witnesses F).nonempty_congr]
  exact (show Nonempty (Frame × BicliquePositivePermanent.Supported F) ↔ Nonempty (BicliquePositivePermanent.Supported F) from
    ⟨fun ⟨_,c⟩ => ⟨c⟩,fun ⟨c⟩ => ⟨(0,true),c⟩⟩).trans (BicliquePositivePermanent.satisfiable F)

theorem frames (n m : ℕ) :
    3*((GapStarEdges.spokes (edges (n+m+9) (m*6+9))).map ends).length = 6*(n+m+9)*(6*m+9) := by
  simp [GapStarEdges.spokes,edges]
  ring

end D5.S3.Geometry.AngularReadouts.BicliqueUnlistedSAT
