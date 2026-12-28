/- GID: D5/S3/HomologicalAlgebra/SurfaceCurl/BipyramidCohomology
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/SurfaceCurl/BipyramidCohomology
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: On a bipyramid with any finite rim, curl-free edge functions are gradients, and removed faces give free coordinates of cohomology. -/

module
prelude
public import OmegaMath.Topology.Surface.Bipyramid

/-! The bipyramid over a finite cycle, for every commutative coefficient group.

The rim is a cycle `C`: finitely many vertices with a successor map that visits all of them, where
equality of vertices can be tested. This gives a test for equality of faces. `Cycle.fin n` is the
cycle of the numbers below `n + 1`, so every positive length occurs. The two poles are named by a
Boolean value. Edge `inl i` runs from the rim vertex `i` to the next one, and edge `inr (b, i)` runs
from the pole `b` to the rim vertex `i`. Face `(b, i)` is spanned by the pole `b` and the rim edge
`i`. The gradient of a vertex function is its value at the head of an edge minus its value at the
tail. The theorems apply proofs from `Omega.Multigraph` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.HomologicalAlgebra.SurfaceCurl.BipyramidCohomology

open Omega (Cycle GroupOps)
open Omega.Multigraph

universe u w

variable {I : Type u} (C : Cycle I)
variable {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation} (law : G.CommLaws)

include law

/-- The curl at the face over the rim edge `i`. At the pole `false` it is the value on the rim edge
plus the value on the pole edge to `i` minus the value on the pole edge to the next vertex. At the
pole `true` it is the value on the pole edge to the next vertex minus the value on the rim edge
minus the value on the pole edge to `i`. -/
theorem curl_at_faces (c : Omega.Sum I (Omega.Prod Omega.Bool I) → A) (i : I) :
    Omega.And
      (G.eqv ((bipyramid C).curl G c ⟨.false, i⟩)
        (G.sub (G.add (c (.inl i)) (c (.inr ⟨.false, i⟩))) (c (.inr ⟨.false, C.next i⟩))))
      (G.eqv ((bipyramid C).curl G c ⟨.true, i⟩)
        (G.sub (G.sub (c (.inr ⟨.true, C.next i⟩)) (c (.inl i))) (c (.inr ⟨.true, i⟩)))) :=
  Omega.And.intro (bipyramid_curl_false C law c i) (bipyramid_curl_true C law c i)

/-- Exactness on the closed bipyramid. The gradient of a vertex function is zero exactly when the
function is constant. An edge function has zero curl exactly when it is a gradient. A face function
is a curl exactly when its sum over all faces is zero. -/
theorem kernels_and_ranges :
    Omega.And (∀ g : Omega.Sum Omega.Bool I → A,
        Omega.Iff (∀ e, G.eqv ((bipyramidEdges C).gradient G g e) G.zero)
          (Omega.Exists (fun a => ∀ v, G.eqv (g v) a)))
      (Omega.And (∀ c : Omega.Sum I (Omega.Prod Omega.Bool I) → A,
          Omega.Iff ((bipyramid C).Closed G c) ((bipyramidEdges C).IsGradient G c))
        (∀ v : Omega.Prod Omega.Bool I → A,
          Omega.Iff
            (Omega.Exists (fun c : Omega.Sum I (Omega.Prod Omega.Bool I) → A =>
              ∀ f, G.eqv ((bipyramid C).curl G c f) (v f)))
            (G.eqv (G.sum (bipyramidFaces C).list v) G.zero))) :=
  bipyramid_exact C law

/-- Let a Boolean test `S` select the removed faces of the bipyramid, and let `f₀` be one of them.
The edge functions whose curl vanishes at all other faces, modulo gradients, form a commutative
group. Reading the curl at the removed faces different from `f₀` is an isomorphism onto the
functions on these faces with values in the coefficient group. -/
theorem cohomology_with_removed_faces (S : Omega.Prod Omega.Bool I → Omega.Bool)
    (f₀ : Omega.Prod Omega.Bool I) (removed : Omega.Eq (S f₀) Omega.Bool.true) :
    Omega.And
      (((bipyramid C).closedOffGroup law (fun f => Omega.Eq (S f) Omega.Bool.true)).quotient
        (fun c => (bipyramidEdges C).IsGradient G c.val)).CommLaws
      ((((bipyramid C).closedOffGroup law (fun f => Omega.Eq (S f) Omega.Bool.true)).quotient
          (fun c => (bipyramidEdges C).IsGradient G c.val)).IsIso
        (G.functionsOn (fun f => Omega.And (Omega.Eq (S f) Omega.Bool.true)
          (Omega.Not (Omega.Eq f f₀))))
        (fun c => (bipyramid C).curl G c.val)
        ((bipyramid C).removedLift law (bipyramidFaces C) (bipyramid_linked C) S f₀ removed)) :=
  Omega.And.intro (bipyramid_closedOffModGradients_laws C law _)
    (bipyramid_removed_faces C law S f₀ removed)

end D5.S3.HomologicalAlgebra.SurfaceCurl.BipyramidCohomology
