/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidEdgeWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidEdgeWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eliminate all six private vertex weights on every bipyramid. On unequal endpoint axes the induced weight factors through the two endpoint colours and their third colour, and satisfies the six-cycle product identity. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidGluing

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidEdgeWeights
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
open KleinOctantSATAxisClosedEdges (label axisClass)
open KleinOctantSATBipyramidGluing (Vertex faces extendColors)
set_option autoImplicit false
variable {R : Type*} [CommSemiring R] {V E : Type}

def edgeWeight (w : Fin 6 → Axis → R) (x y : Axis) := ∏ j,w j (label x y (.inr j))

theorem factor (w : Fin 6 → Axis → R) (x y : Axis) : edgeWeight w x y=
    (w 1 x*w 2 x)*(w 0 y*w 3 y)*(w 4 (complete x y)*w 5 (complete x y)) := by
  simp only [edgeWeight,Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  change w 0 y*(w 1 x*(w 2 x*(w 3 y*(w 4 (complete x y)*w 5 (complete x y)))))=_
  ac_rfl

open scoped Classical in
theorem eliminate [Fintype V] [Fintype E] (d : E → V × V) (w : Vertex V E → Axis → R) :
    (∑ b : Solution (faces d),∏ v,w v (b.val v)) =
    ∑ a : {z // Proper d z},(∏ v,w (.inl v) (a.val v))*
      ∏ e,edgeWeight (fun j => w (.inr (e,j))) (a.val (d e).1) (a.val (d e).2) := by
  rw [←(KleinOctantSATBipyramidGluing.assignments d).sum_comp]
  apply sum_congr rfl
  intro a _
  change (∏ v : Vertex V E,w v (extendColors d a.val v))=_
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  rfl

def Balanced (H : Axis → Axis → R) := H 0 1*H 1 2*H 2 0=H 1 0*H 2 1*H 0 2

theorem balanced (w : Fin 6 → Axis → R) : Balanced (edgeWeight w) := by
  unfold Balanced
  simp only [factor,show complete 0 1=2 from rfl,show complete 1 2=0 from rfl,show complete 2 0=1 from rfl,
    show complete 1 0=2 from rfl,show complete 2 1=0 from rfl,show complete 0 2=1 from rfl]
  ac_rfl

/-- Realize three unary factors by placing each at a single private vertex. -/
def weights (l r p : Axis → R) : Fin 6 → Axis → R := ![r,l,fun _ => 1,fun _ => 1,p,fun _ => 1]

theorem weights_eval (l r p : Axis → R) (x y : Axis) :
    edgeWeight (weights l r p) x y=l x*r y*p (complete x y) := by
  rw [factor]
  simp [weights]

def Realizes (H : Axis → Axis → R) := ∃ w : Fin 6 → Axis → R,∀ x y,x≠y → edgeWeight w x y=H x y

theorem necessary {H : Axis → Axis → R} (h : Realizes H) : Balanced H := by
  obtain ⟨w,hw⟩ := h
  have b := balanced w
  unfold Balanced at *
  simpa only [hw 0 1 (by decide),hw 1 2 (by decide),hw 2 0 (by decide),hw 1 0 (by decide),
    hw 2 1 (by decide),hw 0 2 (by decide)] using b

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidEdgeWeights
