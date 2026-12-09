import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (nextMatrix retainMatrix)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics (Word Flat)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
  (Frame contract xComponent zComponent radius reaches_iff_disk actual_cross_energy_endpoints)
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


namespace ActualCrossEnergy

open _root_.Reg.Support

universe u

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => Frame p.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    let B := nextMatrix p.2.2.2 A
    (∑ i, B (0,i) (0,i)) - ∑ i, B (1,i) (1,i)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [fi : Fintype ι] [de : DecidableEq ι]
    (c : ℝ) {A : Frame ι} (_hA : A.IsSymm)
    {a U : ℝ} (_hdiag : ∀ i, A i i = a),
    let slice (b : Fin 2) := A.submatrix (fun i => (b, i)) (fun i => (b, i))
    let baseEnergy := (Fintype.card ι : ℝ) * a ^ 2
    let capEnergy := U - baseEnergy
    ∀ (_hK : 0 ≤ capEnergy),
    let cross := ∑ i, ∑ j, A (0, i) (1, j) ^ 2
    let baseline := 2 * baseEnergy + c ^ 2 * (2 * cross)
    let retained := c ^ 2 * capEnergy / (baseline + c ^ 2 * capEnergy)
    let original := c ^ 2 * capEnergy / (2 * baseEnergy + c ^ 2 * capEnergy)
    let readout := model.readout () ⟨ι, fi, de, c⟩ A
    let p := (slice 0 * slice 0).trace - baseEnergy
    let q := (slice 1 * slice 1).trace - baseEnergy
    let d := |p - q|
    let gap := baseline * (capEnergy - d) + c ^ 2 * capEnergy * (p + q - d)
    (|readout| ≤ retained ↔ c = 0 ∨ (capEnergy = 0 ∧ p = q) ∨ (0 < capEnergy ∧ 0 ≤ gap)) ∧
      retained ≤ original ∧
      (retained = original ↔ c = 0 ∨ capEnergy = 0 ∨ (∀ i j, A (0, i) (1, j) = 0)) ∧
      (retained < original ↔ c ≠ 0 ∧ 0 < capEnergy ∧ (∃ i j, A (0, i) (1, j) ≠ 0)) ∧
      (retained = 0 ↔ c = 0 ∨ capEnergy = 0) ∧
      (original = 0 ↔ c = 0 ∨ capEnergy = 0) ∧
      (c = 0 → readout = 0) ∧
      (c ≠ 0 → 0 < capEnergy →
        (baseline = 0 → retained = 1 ∧ original = 1 ∧ readout = (p - q) / (p + q) ∧
          (readout = retained ↔ 0 < p ∧ q = 0) ∧ (readout = -retained ↔ p = 0 ∧ 0 < q)) ∧
        (0 < baseline →
          (|readout| = retained ↔ gap = 0) ∧
          (|readout| = original ↔ gap + 2 * c ^ 2 * cross * d = 0) ∧
          (readout = retained ↔ q < p ∧ gap = 0) ∧ (readout = -retained ↔ p < q ∧ gap = 0) ∧
          (gap = 0 ↔ (p = capEnergy ∧ q = 0) ∨ (p = 0 ∧ q = capEnergy) ∨
            (capEnergy < d ∧ baseline * (d - capEnergy) = c ^ 2 * capEnergy * (p + q - d)))))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} Unit
  have hdiag : ∀ i, (1 : Frame ι) i i = 1 := fun i => Matrix.one_apply_eq i
  have hK : 0 ≤ (1 : ℝ) - (Fintype.card ι : ℝ) * (1 : ℝ) ^ 2 := by simp
  have hr := (h (ι := ι) 0 (A := 1) (a := 1) (U := 1) Matrix.isSymm_one hdiag hK).1.mpr
    (Or.inl rfl)
  norm_num [rejected, realize] at hr

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} Unit
  let B : Frame ι := Matrix.diagonal fun i => if i.1 = 0 then 1 else 0
  refine ⟨⟨ι, inferInstance, inferInstance, 0⟩, 0, B, ?_⟩
  simp [actual, realize, nextMatrix, retainMatrix, B, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

def source : Registration arena.{u} (type_of% @actual_cross_energy_endpoints.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_cross_energy_endpoints.{u}, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@actual_cross_energy_endpoints.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk.actual_cross_energy_endpoints.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk.ActualCrossEnergy.source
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
    let B := nextMatrix p.2.2.2 A
    (∑ i, B (0,i) (0,i)) - ∑ i, B (1,i) (1,i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ActualCrossEnergy

end
end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
