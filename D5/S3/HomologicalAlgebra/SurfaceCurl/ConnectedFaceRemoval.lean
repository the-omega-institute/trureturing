/- GID: D5/S3/HomologicalAlgebra/SurfaceCurl/ConnectedFaceRemoval
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/SurfaceCurl/ConnectedFaceRemoval
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: On a connected surface the curls at all removed faces but one are free coordinates of the edge functions closed at the other faces. -/

module
prelude
public import OmegaMath.Topology.Surface.FaceRemoval

/-! Removing faces from a connected surface, for every commutative coefficient group.

Each of finitely many edges has a left and a right face. Equality of edges and equality of faces can
be tested. The curl of an edge function at a face is the sum of its values over the edges with this
left face minus the sum over the edges with this right face. The surface is connected when chains of
shared edges link any two faces. The theorem applies proofs from `Omega.Multigraph` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.HomologicalAlgebra.SurfaceCurl.ConnectedFaceRemoval

open Omega (Multigraph GroupOps)

universe u v w

/-- Let any two faces be linked, let a Boolean test `S` select the removed faces, and let `f₀` be
one of them. The edge functions whose curl vanishes at all other faces, modulo those whose curl
vanishes everywhere, form a commutative group. Reading the curl at the removed faces different from
`f₀` is an isomorphism onto the functions on these faces with values in the coefficient group. The
finiteness of the set of faces follows from that of the set of edges. -/
theorem curl_coordinates_on_removed_faces {E : Type u} {F : Type v} (M : Multigraph E F)
    {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation} (law : G.CommLaws)
    (connected : ∀ f g, M.Linked f g) (S : F → Omega.Bool) (f₀ : F)
    (removed : Omega.Eq (S f₀) Omega.Bool.true) :
    Omega.And
      ((M.closedOffGroup law (fun f => Omega.Eq (S f) Omega.Bool.true)).quotient
        (fun c => M.Closed G c.val)).CommLaws
      (((M.closedOffGroup law (fun f => Omega.Eq (S f) Omega.Bool.true)).quotient
          (fun c => M.Closed G c.val)).IsIso
        (G.functionsOn (fun f => Omega.And (Omega.Eq (S f) Omega.Bool.true)
          (Omega.Not (Omega.Eq f f₀))))
        (fun c => M.curl G c.val)
        (M.removedLift law (M.enumerationOfConnected connected f₀) connected S f₀ removed)) :=
  Omega.And.intro (M.closedOffModClosed_laws law _)
    (M.removed_faces_equiv_of_connected law connected S f₀ removed)

end D5.S3.HomologicalAlgebra.SurfaceCurl.ConnectedFaceRemoval
