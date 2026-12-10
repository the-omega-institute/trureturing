/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisWholeEdgeJoins
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisWholeEdgeJoins
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Matching both distinct axis readings of a whole edge determines the neighbouring cut square uniquely, even across a specified axis permutation. A connected component of such matches has at most six global labellings, with arbitrary additional unary seam restrictions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisChartTransport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWholeEdgeJoins
set_option autoImplicit false

open Equiv KleinOctantSATSharedAxisFaces KleinOctantSATAxisHalfSeams KleinOctantSATAxisSeamChart
variable {I J : Type}

structure BoundaryEdge where
  first : Vertex
  second : Vertex
  distinct : base first≠base second

structure Match (I : Type) where
  left : I
  right : I
  source : BoundaryEdge
  target : BoundaryEdge
  twist : Perm Axis

def Fits (m : Match I) (a : I → Cut) :=
  m.twist ((a m.left).val m.source.first)=(a m.right).val m.target.first ∧
  m.twist ((a m.left).val m.source.second)=(a m.right).val m.target.second

private theorem two_points (s : BoundaryEdge) (a b : Cut) (h : a.val s.first=b.val s.first)
    (k : a.val s.second=b.val s.second) : a=b := by
  obtain ⟨σ,rfl⟩ := cutSolutions.surjective a
  obtain ⟨τ,rfl⟩ := cutSolutions.surjective b
  simp only [cut_read] at h k
  have determine : ∀ f g : Axis → Axis,Function.Injective f → Function.Injective g →
      ∀ x y,x≠y → f x=g x → f y=g y → f=g := by unfold Function.Injective; decide
  exact congrArg cutSolutions (Equiv.ext (congrFun (determine σ τ σ.injective τ.injective _ _ s.distinct h k)))

theorem transfer (m : Match I) (a b : I → Cut) (fa : Fits m a) (fb : Fits m b) :
    a m.left=b m.left ↔ a m.right=b m.right := by
  constructor
  · intro eq
    apply two_points m.target
    · rw [←fa.1,←fb.1,eq]
    · rw [←fa.2,←fb.2,eq]
  · intro eq
    apply two_points m.source
    · apply m.twist.injective; rw [fa.1,fb.1,eq]
    · apply m.twist.injective; rw [fa.2,fb.2,eq]

def Neighbor (m : J → Match I) (i k : I) := ∃ j,
  ((m j).left=i ∧ (m j).right=k) ∨ ((m j).left=k ∧ (m j).right=i)

abbrev Assignments (m : J → Match I) (allow : I → Cut → Prop) :=
  {a : I → Cut // (∀ j,Fits (m j) a) ∧ ∀ i,allow i (a i)}

def rootMap (m : J → Match I) (allow : I → Cut → Prop) (root : I)
    (connected : ∀ i,Relation.ReflTransGen (Neighbor m) root i) : Assignments m allow ↪ Cut where
  toFun a := a.val root
  inj' := by
    intro a b eq
    apply Subtype.ext; funext i
    induction connected i with
    | refl => exact eq
    | tail _ edge ih =>
      obtain ⟨j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge
      · exact (transfer (m j) _ _ (a.property.1 j) (b.property.1 j)).mp ih
      · exact (transfer (m j) _ _ (a.property.1 j) (b.property.1 j)).mpr ih

open scoped Classical in
theorem at_most_six [Fintype I] (m : J → Match I) (allow : I → Cut → Prop) (root : I)
    (connected : ∀ i,Relation.ReflTransGen (Neighbor m) root i) : Fintype.card (Assignments m allow)≤6 := by
  exact (Fintype.card_le_of_injective _ (rootMap m allow root connected).injective).trans_eq cut_count


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWholeEdgeJoins
