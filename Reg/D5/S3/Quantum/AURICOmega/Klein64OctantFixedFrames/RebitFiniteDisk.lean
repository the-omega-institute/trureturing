import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (nextMatrix)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
  (Frame contract xComponent zComponent)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk
  (FlatControl reaches_iff_parity_disk)
open _root_.Reg.Support

noncomputable section

universe u

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params (fun p => Frame (Fin 2 × p.1)) (fun _ => ℝ × ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    let reduced := contract (nextMatrix p.2.2.2 A)
    (xComponent reduced, zComponent reduced)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ {ι : Type u} [fi : Fintype ι] [de : DecidableEq ι] [Nonempty ι] (c x z : ℝ),
    let n : ℝ := Fintype.card ι
    let η := n - (Fintype.card ι % 2 : ℕ)
    let readout := fun A : Frame (Fin 2 × ι) => model.readout () ⟨ι, fi, de, c⟩ A
    (∃ A : Frame (Fin 2 × ι), A.PosSemidef ∧ FlatControl A ∧
      (readout A).1 = x ∧ (readout A).2 = z) ↔
    x^2+z^2 ≤ (c^2*η/(2*n+c^2*η))^2

private theorem rejects_zero : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} (Fin 2)
  have hcard : Fintype.card ι = 2 := by simp [ι]
  obtain ⟨A, _, _, hx, _⟩ := (h (ι := ι) 1 (1 / 3) 0).mpr (by norm_num [hcard])
  norm_num [rejected, realize] at hx

private theorem attainable (x z : ℝ) (h : x ^ 2 + z ^ 2 ≤ (1 / 3 : ℝ) ^ 2) :
    let ι := ULift.{u} (Fin 2)
    ∃ A : Frame (Fin 2 × ι),
      actual.{u}.readout () ⟨ι, inferInstance, inferInstance, 1⟩ A = (x, z) := by
  let ι := ULift.{u} (Fin 2)
  have hcard : Fintype.card ι = 2 := by simp [ι]
  obtain ⟨A, _, _, hx, hz⟩ := (reaches_iff_parity_disk (ι := ι) 1 x z).mpr (by
    norm_num [hcard]
    norm_num at h
    exact h)
  exact ⟨A, Prod.ext hx hz⟩

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} (Fin 2)
  obtain ⟨A, hA⟩ := attainable.{u} 0 0 (by norm_num)
  obtain ⟨B, hB⟩ := attainable.{u} (1 / 3) 0 (by norm_num)
  refine ⟨⟨ι, inferInstance, inferInstance, 1⟩, A, B, ?_⟩
  rw [hA, hB]
  intro h
  have hx := congrArg Prod.fst h
  norm_num at hx

def source : Registration arena.{u} (type_of% @reaches_iff_parity_disk.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reaches_iff_parity_disk.{u}, rejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reaches_iff_parity_disk.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk.reaches_iff_parity_disk.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    let reduced := contract (nextMatrix p.2.2.2 A)
    (xComponent reduced, zComponent reduced)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk
