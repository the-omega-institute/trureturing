/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSharedAxisFaces
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSharedAxisFaces
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three positive orthogonal axis labels realize an octant face exactly when the three labels are distinct. Attaching one private face vertex per input graph edge extends proper three-colourings uniquely and preserves arbitrary rational weights on the original vertex labels. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSphericalSeams

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedAxisFaces
set_option autoImplicit false

open Finset KleinOctantSphericalSeams
abbrev Axis := Fin 3
abbrev Face (V : Type*) := Fin 3 → V
def Legal {V : Type*} (f : Face V) (a : V → Axis) := Function.Injective (a ∘ f)

theorem right_iff (i j : Axis) : angular (axis i) (axis j)=Real.pi/2 ↔ i≠j := by
  refine ⟨?_,edge_angle⟩
  rintro h rfl
  have d := (axis_mem i).2
  rw [angular,d,Real.arccos_one] at h
  linarith [Real.pi_pos]

theorem face_geometry {V : Type*} (f : Face V) (a : V → Axis) :
    Legal f a ↔ ∀ i j : Fin 3,i≠j → angular (axis (a (f i))) (axis (a (f j)))=Real.pi/2 := by
  simp only [right_iff]
  exact ⟨fun h _ _ ne => mt (@h _ _) ne,fun h _ _ e => by_contra (fun ne => h _ _ ne e)⟩

variable {V E : Type}
def triangle (ends : E → V × V) (e : E) : Face (V ⊕ E) :=
  ![Sum.inl (ends e).1,Sum.inl (ends e).2,Sum.inr e]

def Proper (ends : E → V × V) (a : V → Axis) := ∀ e,a (ends e).1≠a (ends e).2
def complete (i j : Axis) : Axis := -i-j

private theorem triple : ∀ i j k : Axis,
    Function.Injective (![i,j,k] : Fin 3 → Axis) ↔ i≠j ∧ k=complete i j := by
  unfold Function.Injective complete
  decide

theorem local_rule (ends : E → V × V) (e : E) (a : V ⊕ E → Axis) :
    Legal (triangle ends e) a ↔ a (.inl (ends e).1)≠a (.inl (ends e).2) ∧
      a (.inr e)=complete (a (.inl (ends e).1)) (a (.inl (ends e).2)) := by
  unfold Legal
  rw [show a ∘ triangle ends e= ![a (.inl (ends e).1),a (.inl (ends e).2),a (.inr e)] by
    funext t; fin_cases t <;> rfl]
  exact triple ..

def extend (ends : E → V × V) (a : V → Axis) : V ⊕ E → Axis :=
  Sum.elim a (fun e => complete (a (ends e).1) (a (ends e).2))

def assignments (ends : E → V × V) :
    {a // Proper ends a} ≃ {a // ∀ e,Legal (triangle ends e) a} where
  toFun a := ⟨extend ends a.val,fun e => (local_rule ..).mpr ⟨a.property e,rfl⟩⟩
  invFun a := ⟨fun v => a.val (.inl v),fun e => ((local_rule ..).mp (a.property e)).1⟩
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext; funext v
    cases v with
    | inl v => rfl
    | inr e => exact ((local_rule ..).mp (a.property e)).2.symm

theorem feasible (ends : E → V × V) :
    (∃ a,∀ e,Legal (triangle ends e) a) ↔ ∃ a,Proper ends a := by
  constructor
  · rintro ⟨a,h⟩; exact ⟨_,((assignments ends).symm ⟨a,h⟩).property⟩
  · rintro ⟨a,h⟩; exact ⟨_,(assignments ends ⟨a,h⟩).property⟩

open scoped Classical in
theorem weighted {R : Type*} [CommSemiring R] [Fintype V] [Fintype E]
    (ends : E → V × V) (w : V → Axis → R) :
    (∑ a : {a // ∀ e,Legal (triangle ends e) a}, ∏ i,w i (a.val (.inl i))) =
      ∑ a : {a // Proper ends a},∏ i,w i (a.val i) := by
  rw [←(assignments ends).sum_comp]
  rfl


end D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedAxisFaces
