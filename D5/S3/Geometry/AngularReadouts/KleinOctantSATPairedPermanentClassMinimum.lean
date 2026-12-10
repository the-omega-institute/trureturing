/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedPermanentClassMinimum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedPermanentClassMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The minimum number of computed vertex classes in a paired table realizing an order n permanent with rational monomial weights grows quadratically; the numbered bipyramid construction has exactly 57n²+92n+20 classes. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidNumbering
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisClassBudget
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidProjection
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisBranchMinimum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedPermanentClassMinimum
open Finset MvPolynomial KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
open KleinOctantSATAxisFacePropagation KleinOctantSATAxisSurfaceSupport
open KleinOctantSATAxisClosedEdges (Paired)
open KleinOctantSATAxisClassEnumeration (representatives)
open KleinOctantSATAxisExposedPrefix (Sites Edges graph)
open KleinOctantSATAxisPermanentRank (Cell)
open KleinOctantSATAxisBranchMinimum (exponent scalar)
open scoped Classical
set_option autoImplicit false

noncomputable def graphFile (n : ℕ) := KleinOctantSATBipyramidNumbering.input (graph n)
  (Fintype.equivFin (Sites n)) (Fintype.equivFin (Edges n))
noncomputable abbrev fileTable (n : ℕ) := KleinOctantSATBipyramidFiles.table (graphFile n)
private theorem simple (n : ℕ) : KleinOctantSATAxisColorReduction.SimpleRows (graphFile n) :=
  KleinOctantSATBipyramidNumbering.simple _ _ _ KleinOctantSATAxisExposedPrefix.loopless

theorem paired (n : ℕ) : Paired (fileTable n).atIndex := KleinOctantSATBipyramidFiles.paired_rows _ (simple n)

theorem class_count (n : ℕ) : (representatives (fileTable n)).card=57*n^2+92*n+20 := by
  rw [KleinOctantSATBipyramidClassCount.count _ (simple n)]
  change Fintype.card (Sites n)+Fintype.card (Edges n)=_
  obtain ⟨v,e⟩ := KleinOctantSATAxisExposedPrefix.resources n
  rw [v,e]
  ring

private noncomputable def numbering (n : ℕ) := KleinOctantSATBipyramidNumbering.vertex (graph n)
  (Fintype.equivFin (Sites n)) (Fintype.equivFin (Edges n))

noncomputable def leaf (n : ℕ) (i : Fin (fileTable n).vertices) (a : Axis) : Cell n ⊕ ℚ :=
  KleinOctantSATBipyramidProjection.replacement KleinOctantSATBipyramidProjection.Permanent.publicLeaf
    ((numbering n).symm i,a)

private theorem leaf_eq {n : ℕ} (z : Cell n ⊕ ℚ) : monomial (exponent z) (scalar z)=OmegaMatching.leaf z := by
  cases z with
  | inl x => rfl
  | inr q => rfl

private theorem projected {V E : Type} [Fintype V] [Fintype E] {v m n : ℕ}
    (d : E → V × V) (vn : V ≃ Fin v) (en : E ≃ Fin m)
    (g : KleinOctantSATBipyramidProjection.Name V E → Cell n ⊕ ℚ) :
    let T := KleinOctantSATBipyramidNumbering.mesh d vn en
    let idx := KleinOctantSATBipyramidNumbering.vertex d vn en
    weightSum T.atIndex (fun i a => exponent (g (idx.symm i,a))) (fun i a => scalar (g (idx.symm i,a))) =
      bind₁ (OmegaMatching.leaf ∘ g) (KleinOctantSATBipyramidProjection.polynomial d) := by
  let w := fun (x : KleinOctantSATBipyramidGluing.Vertex V E) (a : Axis) => OmegaMatching.leaf (g (x,a))
  have move := KleinOctantSATBipyramidNumbering.weighted d vn en w
  simp only [weightSum,leaf_eq,KleinOctantSATBipyramidProjection.polynomial,map_sum,map_prod,bind₁_X_right,Function.comp_apply]
  convert move using 2
  ext; simp

theorem realizes (n : ℕ) : weightSum (fileTable n).atIndex (fun i a => exponent (leaf n i a))
    (fun i a => scalar (leaf n i a))=Statement.perm ℚ n := by
  have p := projected (graph n) (Fintype.equivFin (Sites n)) (Fintype.equivFin (Edges n))
    (KleinOctantSATBipyramidProjection.replacement (KleinOctantSATBipyramidProjection.Permanent.publicLeaf (n:=n)))
  exact p.trans (KleinOctantSATBipyramidProjection.Permanent.project n)

def Admits (n k : ℕ) := ∃ T : Table 3, Paired T.atIndex ∧ (representatives T).card=k ∧
  ∃ (e : Fin T.vertices → Axis → Cell n →₀ ℕ) (q : Fin T.vertices → Axis → ℚ), weightSum T.atIndex e q=Statement.perm ℚ n

theorem upper (n : ℕ) : Admits n (57*n^2+92*n+20) :=
  ⟨_,paired n,class_count n,_,_,realizes n⟩

theorem lower {n k : ℕ} (h : Admits (n+1) k) : n^2≤2*k := by
  obtain ⟨T,_,rfl,e,q,eq⟩ := h
  exact KleinOctantSATAxisClassBudget.permanent_classes T e q eq

noncomputable def minimum (n : ℕ) := Nat.find (show ∃ k,Admits n k from ⟨_,upper n⟩)

theorem quadratic (n : ℕ) :
    n^2≤2*minimum (n+1) ∧ minimum (n+1)≤57*(n+1)^2+92*(n+1)+20 := by
  exact ⟨lower (Nat.find_spec _),Nat.find_min' _ (upper _)⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedPermanentClassMinimum
