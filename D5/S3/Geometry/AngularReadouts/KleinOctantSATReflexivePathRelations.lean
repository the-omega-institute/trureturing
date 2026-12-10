/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATReflexivePathRelations
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATReflexivePathRelations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parallel palette-relative paths implement exactly the reflexive binary relations on three axes. Six permutations give equality with one internal assignment per matching pair once the public assignment and reference frame are fixed. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedPathProduct

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATReflexivePathRelations
open KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct
set_option autoImplicit false
variable {V E : Type}
variable (d : E → V × V) (R : E → Axis → Axis → Prop)

abbrev Occurrence := (e : E) × {π : Equiv.Perm Axis // ¬R e (π 1) (π 0)}
def ports (b : Occurrence R) := d b.1
def orient (b : Occurrence R) := b.2.val

private theorem move_pair : ∀ x y : Axis,x≠y → ∃ π : Equiv.Perm Axis,π 1=x ∧ π 0=y := by decide +kernel

theorem relation (refl : ∀ e x,R e x x) (a : V → Axis) :
    (∃ z : Model (ports d R) (orient R),relative (ports d R) (orient R) z=a) ↔ ∀ e,R e (a (d e).1) (a (d e).2) := by
  rw [possible]
  constructor
  · intro good e
    by_contra fail
    have ne : a (d e).1≠a (d e).2 := by
      intro h; exact fail (h ▸ refl e _)
    obtain ⟨π,h₁,h₀⟩ := move_pair _ _ ne
    have bad : ¬R e (π 1) (π 0) := by simpa only [h₁,h₀] using fail
    exact good ⟨e,π,bad⟩ ⟨h₁.symm,h₀.symm⟩
  · intro good b eq
    apply b.2.property
    have h := good b.1
    change R b.1 (orient R b 1) (orient R b 0)
    rw [←eq.1,←eq.2]
    exact h

theorem constant_extends (σ : E → Equiv.Perm Axis) (x : Axis) :
    ∃ z : Model d σ,relative d σ z=fun _ => x := by
  apply (possible d σ _).mpr
  intro e h
  exact (by decide : (1:Axis)≠0) ((σ e).injective (h.1.symm.trans h.2))

open scoped Classical in
theorem count_bound [Fintype E] : Fintype.card (Occurrence R)≤6*Fintype.card E := by
  have inj : Function.Injective (fun b : Occurrence R => (b.1,b.2.val)) := by
    rintro ⟨e,π,h⟩ ⟨f,τ,k⟩ eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  have h := Fintype.card_le_of_injective _ inj
  simpa [Fintype.card_perm,Axis,Nat.factorial,Nat.mul_comm] using h

theorem equality_factor (x y : Axis) :
    (∏ π : Equiv.Perm Axis,KleinOctantSATPairedListPath.counts (π.symm x) (π.symm y))=
      if x=y then 1 else 0 := by
  revert x y
  decide +kernel

end D5.S3.Geometry.AngularReadouts.KleinOctantSATReflexivePathRelations
