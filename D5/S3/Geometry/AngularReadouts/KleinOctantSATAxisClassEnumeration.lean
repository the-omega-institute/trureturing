/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisClassEnumeration
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisClassEnumeration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quotient every face table by forced opposite-corner equalities. Enumerating the classes preserves solutions bijectively, including unused vertices and disconnected or empty tables. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisConnectedBounds

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisClassEnumeration
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisFacePropagation
open KleinOctantSATAxisOppositeClasses
set_option autoImplicit false

def representatives (T : Table 3) := univ.image (fun i : Fin T.vertices => (classes T)[i])
abbrev Rep (T : Table 3) := ↥(representatives T)
def rep (T : Table 3) (i : Fin T.vertices) : Rep T := ⟨(classes T)[i],mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem onto (T : Table 3) : Function.Surjective (rep T) := by
  rintro ⟨z,h⟩
  obtain ⟨i,_,eq⟩ := mem_image.mp h
  exact ⟨i,Subtype.ext eq⟩

def expand (T : Table 3) (b : Rep T → Axis) := b ∘ rep T
abbrev Admissible (T : Table 3) := {b : Rep T → Axis // checked T (expand T b)=true}

private theorem restrict_lift (T : Table 3) (a : Solution T.atIndex) :
    expand T (fun z => a.val z.val)=a.val := funext (solution_class T a.val a.property)

def solutions (T : Table 3) : Admissible T ≃ Solution T.atIndex where
  toFun b := ⟨expand T b.val,(checked_iff ..).mp b.property⟩
  invFun a := ⟨fun z => a.val z.val,(checked_iff ..).mpr (by rw [restrict_lift T a]; exact a.property)⟩
  left_inv b := by
    apply Subtype.ext; funext z
    obtain ⟨i,rfl⟩ := onto T z
    exact solution_class T (expand T b.val) ((checked_iff ..).mp b.property) i
  right_inv a := Subtype.ext (restrict_lift T a)

def feasible (T : Table 3) := decide (∃ b : Rep T → Axis, checked T (expand T b)=true)

theorem feasible_iff (T : Table 3) : feasible T=true ↔ ∃ a,∀ t, Legal (T.atIndex t) a := by
  simp only [feasible,decide_eq_true_eq]
  constructor
  · rintro ⟨b,ok⟩
    exact ⟨_,((solutions T) ⟨b,ok⟩).property⟩
  · rintro ⟨a,ok⟩
    exact ⟨_,((solutions T).symm ⟨a,ok⟩).property⟩

def weighted {R : Type*} [CommSemiring R] (T : Table 3) (w : Fin T.vertices → Axis → R) : R :=
  ∑ b : Admissible T, ∏ v,w v (expand T b.val v)

open scoped Classical in
theorem weighted_eq {R : Type*} [CommSemiring R] (T : Table 3) (w : Fin T.vertices → Axis → R) :
    weighted T w = ∑ a : Solution T.atIndex, ∏ v,w v (a.val v) := by
  exact (solutions T).sum_comp (fun a => ∏ v,w v (a.val v))

theorem choices (T : Table 3) : Fintype.card (Rep T → Axis)=3^(representatives T).card := by
  simp [Axis,Rep]

theorem class_bound (T : Table 3) : (representatives T).card≤T.vertices := by
  simpa [representatives] using card_image_le (s:=univ) (f:=fun i : Fin T.vertices => (classes T)[i])

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisClassEnumeration
