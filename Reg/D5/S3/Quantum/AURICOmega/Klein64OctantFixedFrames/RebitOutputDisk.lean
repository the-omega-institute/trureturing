import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (nextMatrix)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics (Word Flat)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
  (Frame contract xComponent zComponent radius reaches_iff_disk)
open _root_.Reg.Support

noncomputable section

private abbrev Params := Σ _ : ℕ, ℝ

private abbrev signature : Signature :=
  SingleDependentReadout.signature Params (fun p => Frame (Word (p.1 + 1))) (fun _ => ℝ × ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p A =>
    let reduced := contract (p.1 + 1) (nextMatrix p.2 A)
    (xComponent reduced, zComponent reduced)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (n : ℕ) (c x z : ℝ),
    let readout := fun A : Frame (Word (n + 1)) => model.readout () ⟨n, c⟩ A
    (∃ A : Frame (Word (n + 1)), Flat (n + 2) A ∧ A.PosSemidef ∧
      (readout A).1 = x ∧ (readout A).2 = z) ↔
    x ^ 2 + z ^ 2 ≤ radius ((2 : ℝ) ^ (n + 1)) c ^ 2

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, _, _, hx, _⟩ := (h 1 1 (1 / 3) 0).mpr (by norm_num [radius])
  norm_num [rejected, realize] at hx

private theorem attainable (x z : ℝ) (h : x ^ 2 + z ^ 2 ≤ (1 / 3 : ℝ) ^ 2) :
    ∃ A : Frame (Word 2), actual.readout () ⟨1, 1⟩ A = (x, z) := by
  obtain ⟨A, _, _, hx, hz⟩ := (reaches_iff_disk 1 1 x z).mpr (by
    have hr : radius ((2 : ℝ) ^ ((1 : ℕ) + 1)) 1 = 1 / 3 := by norm_num [radius]
    rwa [hr])
  exact ⟨A, Prod.ext hx hz⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  obtain ⟨A, hA⟩ := attainable 0 0 (by norm_num)
  obtain ⟨B, hB⟩ := attainable (1 / 3) 0 (by norm_num)
  refine ⟨⟨1, 1⟩, A, B, ?_⟩
  rw [hA, hB]
  intro h
  have hx := congrArg Prod.fst h
  norm_num at hx

def source : Registration arena (type_of% @reaches_iff_disk) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reaches_iff_disk, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reaches_iff_disk) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk.reaches_iff_disk.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk.source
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
    let reduced := contract (p.1 + 1) (nextMatrix p.2 A)
    (xComponent reduced, zComponent reduced)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
