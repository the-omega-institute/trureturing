/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisSharedVertices
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisSharedVertices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pinning every shared vertex separates triangle colourings into independent local extensions. Their weighted sum factors over any commutative semiring, counting each shared vertex once. Each edge-connected covered block contributes at most six extensions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFacePropagation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSharedVertices

open Finset Equiv KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
set_option autoImplicit false
variable {S C : Type} {B P J : C → Type}
variable (attach : (c : C) → B c → S) (faces : (c : C) → Faces (B c ⊕ P c) (J c))

abbrev Vertex (S : Type) {C : Type} (P : C → Type) := S ⊕ ((c : C) × P c)

def includeVertex (c : C) : B c ⊕ P c → Vertex S P :=
  Sum.elim (fun b => .inl (attach c b)) (fun p => .inr ⟨c,p⟩)

def joined : Faces (Vertex S P) ((c : C) × J c) :=
  fun j => includeVertex attach j.1 ∘ faces j.1 j.2

abbrev Extension (x : S → Axis) (c : C) :=
  {z : Solution (faces c) // ∀ b, z.val (.inl b) = x (attach c b)}

abbrev Choices := (x : S → Axis) × ((c : C) → Extension attach faces x c)

def assemble (u : Choices attach faces) : Vertex S P → Axis :=
  Sum.elim u.1 (fun p => (u.2 p.1).val.val (.inr p.2))

private theorem local_read (u : Choices attach faces) (c : C) (p : B c ⊕ P c) :
    assemble attach faces u (includeVertex attach c p) = (u.2 c).val.val p := by
  cases p with
  | inl b => exact ((u.2 c).property b).symm
  | inr _ => rfl

def assignments : Choices attach faces ≃ Solution (joined attach faces) where
  toFun u := ⟨assemble attach faces u,by
    rintro ⟨c,j⟩
    change Function.Injective (assemble attach faces u ∘ (includeVertex attach c ∘ faces c j))
    rw [←Function.comp_assoc,show assemble attach faces u ∘ includeVertex attach c=(u.2 c).val.val from
      funext (local_read attach faces u c)]
    exact (u.2 c).val.property j⟩
  invFun a := ⟨fun s => a.val (.inl s),fun c =>
    ⟨⟨a.val ∘ includeVertex attach c,fun j => a.property ⟨c,j⟩⟩,fun _ => rfl⟩⟩
  left_inv u := by
    rcases u with ⟨x,z⟩
    apply congrArg (Sigma.mk x)
    funext c
    apply Subtype.ext
    apply Subtype.ext
    funext p
    exact local_read attach faces ⟨x,z⟩ c p
  right_inv a := by
    apply Subtype.ext
    funext v
    rcases v with s|⟨c,p⟩ <;> rfl

theorem feasible : Nonempty (Solution (joined attach faces)) ↔
    ∃ x : S → Axis, ∀ c, Nonempty (Extension attach faces x c) := by
  constructor
  · rintro ⟨a⟩
    let u := (assignments attach faces).symm a
    exact ⟨u.1,fun c => ⟨u.2 c⟩⟩
  · rintro ⟨x,h⟩
    exact ⟨assignments attach faces ⟨x,fun c => (h c).some⟩⟩

open scoped Classical in
theorem six [∀ c, Fintype (B c)] [∀ c, Fintype (P c)] [∀ c, Fintype (J c)]
    (c : C) (seed : J c) (conn : ∀ j, Relation.ReflTransGen (Touch (faces c)) seed j)
    (cover : ∀ v, ∃ j i, faces c j i=v) (x : S → Axis) :
    Fintype.card (Extension attach faces x c) ≤ 6 := by
  classical
  apply (Fintype.card_le_of_injective _ (Subtype.val_injective : Function.Injective
    (Subtype.val : Extension attach faces x c → Solution (faces c)))).trans
  by_cases h : Nonempty (Solution (faces c))
  · rw [←Fintype.card_congr (orbit _ seed conn cover h.some)]
    simp [Axis,Fintype.card_perm,Nat.factorial]
  · have : IsEmpty (Solution (faces c)) := not_nonempty_iff.mp h
    simp

variable [Fintype S] [Fintype C] [∀ c, Fintype (B c)] [∀ c, Fintype (P c)] [∀ c, Fintype (J c)]
variable {R : Type} [CommSemiring R]

open scoped Classical in
noncomputable def value (w : Vertex S P → Axis → R) :=
  ∑ a : Solution (joined attach faces), ∏ v, w v (a.val v)

open scoped Classical in
theorem factor (w : Vertex S P → Axis → R) : value attach faces w =
    ∑ x : S → Axis, (∏ s, w (.inl s) (x s)) * ∏ c : C,
      ∑ z : Extension attach faces x c, ∏ p : P c, w (.inr ⟨c,p⟩) (z.val.val (.inr p)) := by
  classical
  unfold value
  rw [←(assignments attach faces).sum_comp,Fintype.sum_sigma]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [Fintype.prod_sum_type,Fintype.prod_sigma]
  rfl

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSharedVertices
