/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSharedPathProduct
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSharedPathProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single reference triangle controls an arbitrary shared-endpoint network. The relative witness partition function has one sixfold factor, while absolute weights are averaged by summing over the six global permutations. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedPathWitnesses

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedPathProduct
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
open KleinOctantSATSharedPathWitnesses (Site edges bans Choices Local)
set_option autoImplicit false
variable {V E : Type} (d : E → V × V) (σ : E → Equiv.Perm Axis)

abbrev complex := KleinOctantSATBipyramidGluing.faces (KleinOctantSATAxisListPalette.graph (edges d) (bans σ))
abbrev Model := Solution (complex d σ)

noncomputable def encode : (Equiv.Perm Axis × ((a : V → Axis) × Choices d σ a)) ≃ Model d σ :=
  (Equiv.prodCongr (Equiv.refl _) (KleinOctantSATSharedPathWitnesses.assignments d σ)).trans
    (KleinOctantSATAxisListPalette.facesEquiv _ _)

def actual (z : Model d σ) (v : V) := z.val (.inl (.inl (.inl v)))
noncomputable def relative (z : Model d σ) := ((encode d σ).symm z).2.1

theorem actual_encode (π : Equiv.Perm Axis) (a : V → Axis) (b : Choices d σ a) (v : V) :
    actual d σ (encode d σ (π,⟨a,b⟩)) v=π (a v) := rfl

theorem paired : KleinOctantSATAxisClosedEdges.Paired (complex d σ) :=
  KleinOctantSATAxisListPalette.paired _ _ (KleinOctantSATSharedPathWitnesses.loopless d)

def multiplicity [Fintype E] (a : V → Axis) : ℕ :=
  ∏ e,KleinOctantSATPairedListPath.counts ((σ e).symm (a (d e).1)) ((σ e).symm (a (d e).2))

open scoped Classical in
private theorem card_choices [Fintype E] (a : V → Axis) :
    Fintype.card (Choices d σ a)=multiplicity d σ a := by
  rw [Fintype.card_pi]
  simp only [multiplicity,KleinOctantSATSharedPathWitnesses.local_count]

open scoped Classical in
theorem weighted [Fintype V] [Fintype E] {R : Type*} [CommSemiring R] (w : Equiv.Perm Axis → (V → Axis) → R) :
    (∑ z : Model d σ,w ((encode d σ).symm z).1 (relative d σ z)) =
      ∑ π : Equiv.Perm Axis,∑ a : V → Axis,(multiplicity d σ a : R)*w π a := by
  rw [←(encode d σ).sum_comp]
  simp only [relative,Equiv.symm_apply_apply,Fintype.sum_prod_type,Fintype.sum_sigma,Finset.sum_const,
    card_univ,nsmul_eq_mul,card_choices]

open scoped Classical in
theorem relative_weight [Fintype V] [Fintype E] {R : Type*} [CommSemiring R] (w : (V → Axis) → R) :
    (∑ z : Model d σ,w (relative d σ z))=6*(∑ a : V → Axis,(multiplicity d σ a : R)*w a) := by
  have h := weighted d σ (fun _ => w)
  simpa only [Finset.sum_const,card_univ,Fintype.card_perm,Axis,Fintype.card_fin,show Nat.factorial 3=6 by decide,
    nsmul_eq_mul,Nat.cast_ofNat] using h

open scoped Classical in
theorem absolute_weight [Fintype V] [Fintype E] {R : Type*} [CommSemiring R] (w : (V → Axis) → R) :
    (∑ z : Model d σ,w (actual d σ z))=
      ∑ π : Equiv.Perm Axis,∑ a : V → Axis,(multiplicity d σ a : R)*w (π ∘ a) := by
  have h := weighted d σ (fun π a => w (π ∘ a))
  refine Eq.trans (sum_congr rfl fun z _ => congrArg w ?_) h
  obtain ⟨⟨π,a,b⟩,rfl⟩ := (encode d σ).surjective z
  simp only [relative,Equiv.symm_apply_apply]
  rfl

theorem possible (a : V → Axis) : (∃ z : Model d σ,relative d σ z=a) ↔
    ∀ e,¬(a (d e).1=σ e 1 ∧ a (d e).2=σ e 0) := by
  have localOK (x y : Axis) : Nonempty (Local x y) ↔ ¬(x=1 ∧ y=0) := by
    rw [←Fintype.card_pos_iff,KleinOctantSATSharedPathWitnesses.local_count]
    fin_cases x <;> fin_cases y <;> decide
  constructor
  · rintro ⟨z,rfl⟩ e
    let p := (encode d σ).symm z
    exact fun h => (localOK _ _).mp ⟨p.2.2 e⟩ ⟨(σ e).symm_apply_eq.mpr h.1,(σ e).symm_apply_eq.mpr h.2⟩
  · intro h
    classical
    have pick (e : E) : Nonempty (Local ((σ e).symm (a (d e).1)) ((σ e).symm (a (d e).2))) :=
      (localOK _ _).mpr fun he => h e ⟨(σ e).symm_apply_eq.mp he.1,(σ e).symm_apply_eq.mp he.2⟩
    exact ⟨encode d σ (Equiv.refl _,⟨a,fun e => (pick e).some⟩),by simp [relative]⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedPathProduct
