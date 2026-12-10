/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisListPalette
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisListPalette
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile forbidden vertex colours into ordinary edges to a shared reference triangle. Unweighted colourings split into a palette permutation and a unique list colouring. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidNumbering

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisListPalette
open Equiv KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
set_option autoImplicit false
variable {V E B : Type} (d : E → V × V) (ban : B → V × Axis)

abbrev Allowed := {a : V → Axis // Proper d a ∧ ∀ b,a (ban b).1≠(ban b).2}
abbrev Edge (E B : Type) := E ⊕ (B ⊕ Axis)

def graph : Edge E B → (V ⊕ Axis) × (V ⊕ Axis)
  | .inl e => (.inl (d e).1,.inl (d e).2)
  | .inr (.inl b) => (.inl (ban b).1,.inr (ban b).2)
  | .inr (.inr i) => (.inr i,.inr (i+1))

private theorem cyclic : ∀ c : Axis → Axis,(∀ i,c i≠c (i+1)) ↔ Function.Injective c := by
  unfold Function.Injective; decide

theorem loopless (hd : ∀ e,(d e).1≠(d e).2) : ∀ e,(graph d ban e).1≠(graph d ban e).2 := by
  rintro (e|b|i)
  · exact fun h => hd e (Sum.inl.inj h)
  · exact Sum.inl_ne_inr
  · intro h
    have impossible := Sum.inr.inj h
    fin_cases i <;> contradiction

def paint (σ : Perm Axis) (a : V → Axis) : V ⊕ Axis → Axis := Sum.elim (σ ∘ a) σ

theorem paint_ok (σ : Perm Axis) (a : Allowed d ban) : Proper (graph d ban) (paint σ a.val) := by
  rintro (e|b|i)
  · exact σ.injective.ne (a.property.1 e)
  · exact σ.injective.ne (a.property.2 b)
  · exact (cyclic σ).mpr σ.injective i

abbrev Coloring := {z // Proper (graph d ban) z}

private theorem reference_inj (z : Coloring d ban) : Function.Injective (fun i : Axis => z.val (.inr i)) :=
  (cyclic _).mp fun i => z.property (.inr (.inr i))

noncomputable def frame (z : Coloring d ban) : Perm Axis :=
  Equiv.ofBijective _ ⟨reference_inj d ban z,Finite.surjective_of_injective (reference_inj d ban z)⟩

noncomputable def read (z : Coloring d ban) : Allowed d ban :=
  ⟨fun v => (frame d ban z).symm (z.val (.inl v)),by
    constructor
    · intro e
      exact (frame d ban z).symm.injective.ne (z.property (.inl e))
    · intro b eq
      apply z.property (.inr (.inl b))
      exact (frame d ban z).symm_apply_eq.mp eq⟩

noncomputable def assignments : Perm Axis × Allowed d ban ≃ Coloring d ban where
  toFun p := ⟨paint p.1 p.2.val,paint_ok d ban p.1 p.2⟩
  invFun z := (frame d ban z,read d ban z)
  left_inv := by
    rintro ⟨σ,a⟩
    have eq : frame d ban ⟨paint σ a.val,paint_ok d ban σ a⟩=σ := by ext; rfl
    apply Prod.ext eq
    apply Subtype.ext
    funext v
    change (frame d ban _).symm (σ (a.val v))=_
    rw [eq,Equiv.symm_apply_apply]
  right_inv z := by
    apply Subtype.ext
    funext v
    cases v with
    | inl v => exact (frame d ban z).apply_symm_apply _
    | inr i => rfl

noncomputable def facesEquiv : Perm Axis × Allowed d ban ≃ Solution (KleinOctantSATBipyramidGluing.faces (graph d ban)) :=
  (assignments d ban).trans (KleinOctantSATBipyramidGluing.assignments _)

theorem paired (hd : ∀ e,(d e).1≠(d e).2) :
    KleinOctantSATAxisClosedEdges.Paired (KleinOctantSATBipyramidGluing.faces (graph d ban)) :=
  KleinOctantSATBipyramidGluing.paired _ (loopless d ban hd)

open scoped Classical in
theorem six [Fintype V] [Fintype E] [Fintype B] :
    Fintype.card (Solution (KleinOctantSATBipyramidGluing.faces (graph d ban)))=6*Fintype.card (Allowed d ban) := by
  rw [←Fintype.card_congr (facesEquiv d ban)]
  simp [Fintype.card_perm,Axis,Nat.factorial]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisListPalette
