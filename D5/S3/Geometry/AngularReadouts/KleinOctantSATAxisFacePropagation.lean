/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisFacePropagation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisFacePropagation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a face list connected through shared edges, a legal global three-axis labelling is determined by one seed face. When every vertex is used, any feasible instance has exactly the six relabellings of one solution. The book's eight-face quotient has no global axis labelling. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedAxisFaces

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFacePropagation
set_option autoImplicit false

open Finset Equiv KleinOctantSATSharedAxisFaces
variable {V F : Type}
abbrev Faces (V F : Type) := F → Face V
abbrev Solution (f : Faces V F) := {a : V → Axis // ∀ j,Legal (f j) a}

def Touch (f : Faces V F) (s t : F) : Prop :=
  ∃ i j k l : Fin 3,k≠l ∧ f s i=f t k ∧ f s j=f t l

private theorem two : ∀ p q : Fin 3 → Axis,Function.Injective p → Function.Injective q →
    ∀ i j,i≠j → p i=q i → p j=q j → p=q := by
  unfold Function.Injective
  decide

private theorem propagate (f : Faces V F) (a b : Solution f) {s t : F} (h : Touch f s t)
    (agrees : ∀ i,a.val (f s i)=b.val (f s i)) : ∀ i,a.val (f t i)=b.val (f t i) := by
  obtain ⟨i,j,k,l,ne,hk,hl⟩ := h
  have e := two (a.val ∘ f t) (b.val ∘ f t) (a.property t) (b.property t) k l ne
    (by simpa only [Function.comp_apply,←hk] using agrees i)
    (by simpa only [Function.comp_apply,←hl] using agrees j)
  exact congrFun e

theorem determined (f : Faces V F) (seed : F)
    (connected : ∀ t,Relation.ReflTransGen (Touch f) seed t)
    (cover : ∀ v,∃ t i,f t i=v) (a b : Solution f)
    (same : ∀ i,a.val (f seed i)=b.val (f seed i)) : a=b := by
  have allFaces (t : F) : ∀ i,a.val (f t i)=b.val (f t i) := by
    induction connected t with
    | refl => exact same
    | tail _ edge ih => exact propagate f a b edge ih
  apply Subtype.ext; funext v
  obtain ⟨t,i,rfl⟩ := cover v
  exact allFaces t i

private noncomputable def frame (f : Faces V F) (s : F) (a : Solution f) : Perm Axis :=
  Equiv.ofBijective (a.val ∘ f s) ⟨a.property s,Finite.surjective_of_injective (a.property s)⟩

def rotate (f : Faces V F) (a : Solution f) (σ : Perm Axis) : Solution f :=
  ⟨σ ∘ a.val,fun t => σ.injective.comp (a.property t)⟩

noncomputable def orbit (f : Faces V F) (seed : F)
    (connected : ∀ t,Relation.ReflTransGen (Touch f) seed t)
    (cover : ∀ v,∃ t i,f t i=v) (a : Solution f) : Perm Axis ≃ Solution f where
  toFun := rotate f a
  invFun b := (frame f seed a).symm.trans (frame f seed b)
  left_inv σ := by
    ext i
    obtain ⟨j,rfl⟩ := (frame f seed a).surjective i
    simp only [trans_apply,symm_apply_apply]
    rfl
  right_inv b := by
    apply determined f seed connected cover
    intro i
    change frame f seed b ((frame f seed a).symm (frame f seed a i))=_
    rw [symm_apply_apply]
    rfl

open scoped Classical in
theorem six_terms {R : Type*} [CommSemiring R] [Fintype V] [Fintype F]
    (f : Faces V F) (seed : F) (connected : ∀ t,Relation.ReflTransGen (Touch f) seed t)
    (cover : ∀ v,∃ t i,f t i=v) (a : Solution f) (w : V → Axis → R) :
    (∑ b : Solution f, ∏ v,w v (b.val v)) = ∑ σ : Perm Axis,∏ v,w v (σ (a.val v)) := by
  rw [←(orbit f seed connected cover a).sum_comp]
  rfl

theorem chart_pairs : ∀ v w : KleinOctantExactOne.Site,v≠w →
    ∃ u s i j,i≠j ∧ KleinOctantBareLinks.corners u s i=v ∧ KleinOctantBareLinks.corners u s j=w := by
  decide +kernel

theorem chart_obstruction : ¬∃ a : KleinOctantExactOne.Site → Axis,
    ∀ u s,Legal (KleinOctantBareLinks.corners u s) a := by
  rintro ⟨a,h⟩
  have inj : Function.Injective a := by
    intro v w hw; by_contra ne
    obtain ⟨u,s,i,j,hij,rfl,rfl⟩ := chart_pairs v w ne
    exact hij ((h u s) hw)
  have impossible := Fintype.card_le_of_injective a inj
  norm_num [KleinOctantExactOne.Site,Axis] at impossible


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFacePropagation
