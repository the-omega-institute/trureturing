/- GID: D5/S3/Geometry/AngularReadouts/SlabRookMaskedCoordinates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookMaskedCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With fixed rook windows and base alphabets, imposing any additional unary mask on native slots restricts the permutation-to-coordinate bijection. -/
import D5.S3.Geometry.AngularReadouts.SlabRookGeometricReadback

namespace D5.S3.Geometry.AngularReadouts.SlabRookMaskedCoordinates
open SlabRookIncidences SlabRookTransitions SlabRookTapeEquiv SlabIncidenceTile
open SlabRookGeometricReadback SlabRookFrameLabels SlabRookFrameProduct SlabIncidenceReadback
open IntervalSlotReader FreeSlotPolynomial PrimitiveGateReduction BlueprintRayAddress
set_option autoImplicit false

abbrev Mask (k : ℕ) := AxisFramePolynomial.Var (frames k) → Bool
def permits {k : ℕ} (M : Mask k) (f : Fin (frames k) → Gate) :=
  ∀ t, M (t,name (slot (f t)))=true

/-- An allowed point is specified directly by its coordinates and original gate witness. -/
def Feasible {k : ℕ} (M : Mask k) (p : Ray) :=
  p≤UnitSlabRecords.box (frames k) ∧ ∃ f : Fin (frames k) → Gate,
    p=address 0 (List.ofFn f) ∧ SlotCompletion.tests (List.ofFn f) (windows k) ∧
    (∀ t, nativeLabel t (f t)≠.zero) ∧ permits M f

def symbols {k : ℕ} (σ : Equiv.Perm (Fin k)) := encode (ofPerm σ)
def stream {k : ℕ} (σ : Equiv.Perm (Fin k)) := gates (k:=k) (symbols σ)
def point {k : ℕ} (σ : Equiv.Perm (Fin k)) := address 0 (tape (symbols σ))

theorem accepted {k : ℕ} (σ : Equiv.Perm (Fin k)) : Accepted k (symbols σ) :=
  encode_accepted _ (legal_perm σ)

theorem injective (k : ℕ) : Function.Injective (point (k:=k)) := by
  intro σ τ h
  apply (permEquiv k).injective
  exact Subtype.ext (point_inj _ _ ((accepted σ).1.trans (accepted τ).1.symm) h)

theorem feasible_iff {k : ℕ} (M : Mask k) (p : Ray) :
    Feasible M p ↔ ∃ σ : Equiv.Perm (Fin k), point σ=p ∧ permits M (stream σ) := by
  constructor
  · rintro ⟨box,f,rfl,pass,base,mask⟩
    obtain ⟨vs,hvs,eq⟩ := geometric_readback f pass base box.2.2
    obtain ⟨σ,hσ⟩ := (permEquiv k).surjective ⟨vs,hvs⟩
    have syms : symbols σ=vs := congrArg Subtype.val hσ
    rw [←syms] at eq
    have same : stream σ=f := List.ofFn_injective ((gates_list _ (accepted σ).1).trans eq.symm)
    exact ⟨σ,congrArg (address 0) eq.symm,same ▸ mask⟩
  · rintro ⟨σ,rfl,mask⟩
    have h := accepted σ
    have eq := gates_list _ h.1
    have len : (tape (symbols σ)).length=frames k := by rw [tape_length,h.1,frames]; ring
    refine ⟨?_,stream σ,?_,?_,(supported_iff _ h.1).mpr h.2.2,mask⟩
    · change address 0 (tape (symbols σ))≤UnitSlabRecords.box (frames k)
      rw [←len]
      exact fits _
    · exact congrArg (address 0) eq.symm
    · change SlotCompletion.tests (List.ofFn (gates (symbols σ))) _
      rw [eq]
      exact h.2.1

/-- Reindexing by any proven graph predicate retains actual coordinate multiplicities. -/
noncomputable def coordinateEquiv {k : ℕ} (M : Mask k) (P : Equiv.Perm (Fin k) → Prop)
    (ok : ∀ σ, P σ ↔ permits M (stream σ)) : {σ // P σ} ≃ {p // Feasible M p} :=
  Equiv.ofBijective (fun σ => ⟨point σ.val,(feasible_iff ..).mpr ⟨σ.val,rfl,(ok _).mp σ.property⟩⟩) (by
    constructor
    · intro a b eq
      exact Subtype.ext (injective k (congrArg Subtype.val eq))
    · rintro ⟨p,h⟩
      obtain ⟨σ,eq,mask⟩ := (feasible_iff M p).mp h
      exact ⟨⟨σ,(ok _).mpr mask⟩,Subtype.ext eq⟩)

end D5.S3.Geometry.AngularReadouts.SlabRookMaskedCoordinates
