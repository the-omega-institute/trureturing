/- GID: D5/S3/Algebra/Heap/AnchoredGroup
   generality: G
   mirror-B: D5/B/S3/Algebra/Heap/AnchoredGroup
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The heap laws hold exactly for x·y⁻¹·z in a group anchored at any chosen point, and changes of the point are group isomorphisms. -/

module
prelude
public import OmegaMath.Algebra.Heap.Basic

/-! Groups obtained from a ternary operation by choosing a point.

The theorems apply proofs from `Omega.Heap` of OmegaMath. A `Heap A relation` is a ternary
operation `[x, y, z]` on `A` whose points are compared by `relation`. Its `Laws` say that the
relation is an equivalence respected by the operation, and that `[x, x, z] = z`, `[x, z, z] = x`
and `[[x, y, z], u, v] = [x, y, [z, u, v]]` up to the relation. For equality only these three
equations remain. The operation need not be symmetric in its outer arguments.

`H.groupAt o` is the group anchored at `o`: the product is `[x, o, z]`, the unit is `o` and the
inverse is `[o, x, o]`. The laws of a group are stated up to the same relation.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.Heap.AnchoredGroup

/-- On a carrier with a chosen point `o`, the heap laws hold exactly when the operation is
`x · y⁻¹ · z` for some group with unit `o`. -/
theorem heap_laws_iff_group {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation)
    (o : A) :
    Omega.Iff H.Laws (Omega.Exists fun G : Omega.GroupOps A relation => Omega.And G.Laws
      (Omega.And (G.eqv G.one o) (∀ x y z, H.eqv (H.tri x y z) (G.heap.tri x y z)))) :=
  Omega.Heap.laws_iff_group H o

/-- Every point `o` of a heap is the unit of a group with product `[x, o, z]` and inverse
`[o, x, o]`, and in this group the ternary operation is `x · y⁻¹ · z`. -/
theorem anchored_group_laws {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation)
    (law : H.Laws) (o : A) :
    Omega.And (H.groupAt o).Laws
      (∀ x y z, H.eqv (H.tri x y z)
        ((H.groupAt o).mul ((H.groupAt o).mul x ((H.groupAt o).inv y)) z)) :=
  ⟨law.groupAt_laws o, law.tri_eq_mul_inv_mul o⟩

/-- The change of point `x ↦ [x, o, p]` is an isomorphism from the group at `o` to the group at
`p`, the change back `x ↦ [x, p, o]` is its inverse, and successive changes compose. -/
theorem right_change_isomorphism {A : Type u} {relation : A → A → Prop}
    (H : Omega.Heap A relation) (law : H.Laws) (o p : A) :
    Omega.And ((H.groupAt o).IsIso (H.groupAt p) (H.baseChange o p) (H.baseChange p o))
      (∀ q x, H.eqv (H.tri (H.tri x o p) p q) (H.tri x o q)) :=
  ⟨law.baseChange_isIso o p, law.baseChange_comp o p⟩

/-- The change of point `x ↦ [p, o, x]` is an isomorphism from the group at `o` to the group at
`p`, the change back `x ↦ [o, p, x]` is its inverse, and successive changes compose:
`[q, p, [p, o, x]] = [q, o, x]`. -/
theorem left_change_isomorphism {A : Type u} {relation : A → A → Prop}
    (H : Omega.Heap A relation) (law : H.Laws) (o p : A) :
    Omega.And ((H.groupAt o).IsIso (H.groupAt p) (H.leftBaseChange o p) (H.leftBaseChange p o))
      (∀ q x, H.eqv (H.tri q p (H.tri p o x)) (H.tri q o x)) :=
  ⟨law.leftBaseChange_isIso o p, law.leftBaseChange_comp o p⟩

/-- Exchanging the outer arguments changes the value at some three points exactly when the group
at the given point `o` is not commutative. -/
theorem outer_order_matters_iff {A : Type u} {relation : A → A → Prop}
    (H : Omega.Heap A relation) (law : H.Laws) (o : A) :
    Omega.Iff (Omega.Exists fun x => Omega.Exists fun y => Omega.Exists fun z =>
        Omega.Not (H.eqv (H.tri x y z) (H.tri z y x)))
      (Omega.Exists fun x => Omega.Exists fun z =>
        Omega.Not (H.eqv (H.tri x o z) (H.tri z o x))) :=
  law.noncommutative_iff o

end D5.S3.Algebra.Heap.AnchoredGroup
