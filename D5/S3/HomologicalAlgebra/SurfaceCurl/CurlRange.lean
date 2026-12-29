/- GID: D5/S3/HomologicalAlgebra/SurfaceCurl/CurlRange
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/SurfaceCurl/CurlRange
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The range of the curl, all additive relations between the face equations, and the effect of removing any set of faces. -/

module
prelude
public import OmegaMath.Topology.Surface.FaceRemoval

/-! Curls of edge functions on a surface, for every commutative coefficient group.

The data are a finite type of edges and, for each edge, a left face (`source`) and a right face
(`target`). Equality of edges and equality of faces can be tested. The curl of an edge function at a
face is the sum of its values over the edges with this left face minus the sum over the edges with
this right face. Two faces are linked when a finite chain of shared edges joins them. A group is a
set with operations and a relation in the place of equality. The theorems apply proofs from
`Omega.Multigraph` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.HomologicalAlgebra.SurfaceCurl.CurlRange

open Omega (Multigraph Enumeration GroupOps)

universe u v w x

variable {E : Type u} {F : Type v} (M : Multigraph E F)
variable {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation}

/-- On finitely many faces, a face function `v` is the curl of some edge function exactly when it
sums to zero over the linked class of every face. -/
theorem curl_range_iff_class_sums_zero (law : G.CommLaws) (faces : Enumeration F) (v : F → A) :
    Omega.Iff (Omega.Exists (fun c : E → A => ∀ f, G.eqv (M.curl G c f) (v f)))
      (∀ f, G.eqv (M.classSum G faces f v) G.zero) :=
  M.mem_range_curl_iff law faces v

/-- All additive relations between the face equations. Choose a homomorphism `a f` into a
commutative group for every face `f`. The sum over all faces of `a f` applied to the curl at `f` is
zero for every edge function exactly when linked faces have the same homomorphism. -/
theorem annihilates_curls_iff_constant_on_classes (law : G.CommLaws) {B : Type x}
    {other : B → B → Prop} {H : GroupOps B other} (law' : H.CommLaws) (faces : Enumeration F)
    {a : F → A → B} (hom : ∀ f, G.IsHom H (a f)) :
    Omega.Iff
      (∀ c : E → A, H.eqv (H.sum faces.list (fun f => a f (M.curl G c f))) H.zero)
      (∀ f g, M.Linked f g → ∀ y, H.eqv (a f y) (a g y)) :=
  M.curl_relation_iff law law' faces hom

/-- Remove any set `S` of faces. Take the edge functions whose curl vanishes outside `S`, modulo
those whose curl vanishes everywhere, and the face functions that vanish outside `S` and sum to
zero over every linked class. Both are commutative groups, and the curl is an isomorphism from the
first to the second; `liftOfBalanced` is its inverse. The faces need not all be linked. -/
theorem curl_classifies_removed_faces (law : G.CommLaws) (faces : Enumeration F) (S : F → Prop) :
    Omega.And ((M.closedOffGroup law S).quotient (fun c => M.Closed G c.val)).CommLaws
      (Omega.And (M.balancedGroup law faces S).CommLaws
        (((M.closedOffGroup law S).quotient (fun c => M.Closed G c.val)).IsIso
          (M.balancedGroup law faces S) (M.curlOnClosedOff law faces S)
          (M.liftOfBalanced law faces S))) :=
  Omega.And.intro (M.closedOffModClosed_laws law S)
    (Omega.And.intro (M.balancedGroup_laws law faces S)
      (M.removed_faces_classification law faces S))

end D5.S3.HomologicalAlgebra.SurfaceCurl.CurlRange
