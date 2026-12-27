/- GID: D5/S3/Algebra/Heap/OrderedCoarseGraining
   generality: G
   mirror-B: D5/B/S3/Algebra/Heap/OrderedCoarseGraining
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: In a group that need not commute, replacing a part of a boundary path multiplies its holonomy on the right by the anchored holonomy of the glued cell. -/

module
prelude
public import OmegaMath.Algebra.Heap.CoarseGraining

/-! Boundary products under the gluing of cells.

The theorems apply proofs from `Omega.GroupOps` and `Omega.SimplicialCoboundary` of OmegaMath. The
group laws hold up to a relation, and equality is the special case in which they are equations. The
group is not assumed commutative, and later edges of a path stand on the left.

`Gluings V first last source target` is a list of gluing steps from the path `source` to the path
`target`, both from `first` to `last`. Each step writes the current path as three consecutive
parts and replaces the middle part by another path with the same two ends. The list is given. The
theorems do not claim that a triangulated surface has one.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.Heap.OrderedCoarseGraining

/-- In any group, `D C P = (D B P) (P⁻¹ B⁻¹ C P)`: replacing the middle factor `B` by `C`
multiplies the product on the right by the factor `B⁻¹ C`, carried back along `P`. -/
theorem replace_middle_factor {A : Type u} {relation : A → A → Prop}
    (G : Omega.GroupOps A relation) (law : G.Laws) (P B C D : A) :
    G.eqv (G.mul (G.mul D C) P)
      (G.mul (G.mul (G.mul D B) P) (G.mul (G.mul (G.mul (G.inv P) (G.inv B)) C) P)) :=
  law.coarse_grain P B C D

/-- Along a list of gluing steps the holonomy of the final path is the holonomy of the first path
times the ordered product of the anchored cell holonomies `P⁻¹ B⁻¹ C P`, one for each step, where
`P` is the unchanged first part, `B` the replaced part and `C` its replacement. -/
theorem holonomy_after_gluing {V : Sort v} {A : Type u} {relation : A → A → Prop}
    (G : Omega.GroupOps A relation) (law : G.Laws) (U : V → V → A) {first last : V}
    {source target : Omega.SimplicialCoboundary.VertexChain V first last}
    (steps : Omega.SimplicialCoboundary.Gluings V first last source target) :
    G.eqv (target.holonomy G U) (G.mul (source.holonomy G U) (steps.cells G U)) :=
  steps.holonomy_eq U law

/-- If reversing an edge inverts its transport, the factor `P⁻¹ B⁻¹ C P` of a gluing step is the
holonomy of a closed path at the root: along the first part, along the replacement, back along the
replaced part and back to the root. -/
theorem anchored_cell_eq_loop {V : Sort v} {A : Type u} {relation : A → A → Prop}
    (G : Omega.GroupOps A relation) (law : G.Laws) (U : V → V → A)
    (inverse : ∀ x y, G.eqv (U y x) (G.inv (U x y))) {first a b : V}
    (before : Omega.SimplicialCoboundary.VertexChain V first a)
    (shared replacement : Omega.SimplicialCoboundary.VertexChain V a b) :
    G.eqv (G.anchoredCell (before.holonomy G U) (shared.holonomy G U)
        (replacement.holonomy G U))
      ((before.append (replacement.append (shared.reverse.append before.reverse))).holonomy
        G U) :=
  Omega.SimplicialCoboundary.Gluings.anchoredCell_eq_holonomy U law inverse before shared
    replacement

end D5.S3.Algebra.Heap.OrderedCoarseGraining
