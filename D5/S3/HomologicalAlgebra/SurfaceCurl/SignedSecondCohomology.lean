/- GID: D5/S3/HomologicalAlgebra/SurfaceCurl/SignedSecondCohomology
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/SurfaceCurl/SignedSecondCohomology
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Second cohomology of a signed surface with removed faces, by oriented sums and sums modulo doubles over the linked classes of faces. -/

module
prelude
public import OmegaMath.Topology.Surface.SecondCohomology

/-! Second cohomology of a signed surface with removed faces, for every commutative coefficient
group.

Each of finitely many edges has a left face, a right face and a sign. Equality of edges and equality
of faces can be tested. The signed curl of an edge function at a face is the sum of its values over
the edges with this left face minus the sum of the signed values over the edges with this right
face. The Boolean value `true` is the sign minus. A linked class of faces is named by its
representative. It is orientable when signs on the faces exist that agree across every edge of the
class up to the sign of the edge.

`secondCohomology` consists of the functions on all faces; two of them are equal when their
difference agrees with a signed curl at every face outside `S`. `classValues` has one copy of the
coefficient group for each orientable class without faces of `S` and one copy modulo doubles for
each non-orientable class without faces of `S`. `totals` sums a face function over the classes, with
the signs of the orientation in the first component and without signs in the second. The theorems
apply proofs from `Omega.Multigraph` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.HomologicalAlgebra.SurfaceCurl.SignedSecondCohomology

open Omega (Multigraph Enumeration GroupOps)

universe u v w

variable {E : Type u} {F : Type v} (M : Multigraph E F) (sign : E → Omega.Bool)
variable {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation} (law : G.CommLaws)

include law

/-- Let every linked class contain a removed face or contain none, and let `ε q` be an orientation
of `q` for every orientable class `q` without removed faces. Second cohomology and the values on
classes are commutative groups, and taking the sums over the classes is an isomorphism from the
first to the second; `spread` is its inverse. The condition on `S` holds for every set given by a
Boolean test, by the next theorem. -/
theorem class_sums_classify (faces : Enumeration F) (S : F → Prop) (cases : M.MeetsOrAvoids S)
    (ε : F → F → Omega.Bool)
    (orients : ∀ q, M.OrientableClass sign S q → M.Orients sign q (ε q)) :
    Omega.And (M.secondCohomology sign G S).CommLaws
      (Omega.And (M.classValues sign G S).CommLaws
        ((M.secondCohomology sign G S).IsIso (M.classValues sign G S) (M.totals G faces ε)
          (M.spread sign G ε))) :=
  Omega.And.intro (M.secondCohomology_laws sign law S)
    (Omega.And.intro (M.classValues_laws sign law S)
      (M.second_cohomology sign law faces S cases ε orients))

/-- Let a Boolean test `S` select the removed faces. Every linked class contains a removed face or
contains none. Restricting a function to the faces that are not removed is an isomorphism from
second cohomology onto the functions on these faces modulo the restrictions of all signed curls. -/
theorem restriction_to_remaining_faces (faces : Enumeration F) (S : F → Omega.Bool) :
    Omega.And (M.MeetsOrAvoids (fun f => Omega.Eq (S f) Omega.Bool.true))
      ((M.secondCohomology sign G (fun f => Omega.Eq (S f) Omega.Bool.true)).IsIso
        ((G.pointwise (Omega.Subtype
            (fun f => Omega.Eq (Omega.Bool.not (S f)) Omega.Bool.true))).quotient
          (fun v => Omega.Exists (fun c : E → A =>
            ∀ f, G.eqv (M.signedCurl G sign c f.val) (v f))))
        (fun v f => v f.val) (G.extend (fun f => Omega.Bool.not (S f)))) :=
  Omega.And.intro (M.meetsOrAvoids_of_test faces S)
    (M.secondCohomology_restrict_isIso sign law S)

end D5.S3.HomologicalAlgebra.SurfaceCurl.SignedSecondCohomology
