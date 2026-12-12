import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
  (interpolated_ratio)
open _root_.Reg.Support

noncomputable section

private abbrev Params := Σ _ : ℝ, Σ _ : ℝ, ℝ

private abbrev signature : Signature :=
  SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ ⟨c, d, cap⟩ t =>
    (c*t)^2 * cap / (d + (c*t)^2 * cap)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (c d cap : ℝ) (_hd : 0 < d) (_hcap : 0 ≤ cap)
    (r : ℝ) (_hr : r ∈ Set.Icc 0 (c^2 * cap / (d + c^2 * cap))),
    ∃ t ∈ Set.Icc (0 : ℝ) 1, model.readout () ⟨c, d, cap⟩ t = r

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro law
  obtain ⟨t, _, h⟩ := law 1 1 1 (by norm_num) (by norm_num) (1/2)
    (by norm_num [Set.mem_Icc])
  norm_num [rejected, realize] at h

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨1, 1, 1⟩, 0, 1, ?_⟩
  norm_num [actual, realize]

def source : Registration arena (type_of% @interpolated_ratio) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@interpolated_ratio, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@interpolated_ratio) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.interpolated_ratio.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨c, d, cap⟩ t =>
    (c*t)^2 * cap / (d + (c*t)^2 * cap)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

namespace Covariance

open Matrix
open scoped Kronecker
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
  (Frame contract localLift contract_nextFrame_local_conj)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
  (nextMatrix retainMatrix retainMatrix_apply)

noncomputable section

universe u

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, ℝ
private abbrev Output := Matrix (Fin 2) (Fin 2) ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => Frame p.1) (fun _ => Output)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    contract (nextMatrix p.2.2.2 A)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [fi : Fintype ι] [de : DecidableEq ι]
    (c : ℝ) {A : Frame ι} (O : Output) (_hO : O * Oᵀ = 1)
    {a : ℝ} (_hA : ∀ i, A i i = a)
    (_hrot : ∀ i : Fin 2 × ι, ((localLift O * A * (localLift O)ᵀ : Frame ι) i i = a)),
    model.readout () ⟨ι, fi, de, c⟩ (localLift O * A * (localLift O)ᵀ) =
      O * contract (nextMatrix c A) * Oᵀ

private theorem identity_readout_nonzero :
    contract (nextMatrix 0 (1 : Frame (ULift.{u} Unit))) ≠ 0 := by
  let ι := ULift.{u} Unit
  have hr : retainMatrix 0 (1 : Frame ι) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [retainMatrix_apply, ite_eq_left rfl]
    · simp [retainMatrix_apply, h]
  have hn : nextMatrix 0 (1 : Frame ι) = (2 : ℝ)⁻¹ • (1 : Frame ι) := by
    simp [nextMatrix, hr, Matrix.trace_one, Fintype.card_prod, ι]
  intro h
  have hz := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  change contract (nextMatrix 0 (1 : Frame ι)) 0 0 = 0 at hz
  norm_num [hn, contract, Matrix.one_apply, Matrix.smul_apply] at hz

private theorem rejects_zero : ¬ arena.{u}.Law rejected := by
  intro law
  let ι := ULift.{u} Unit
  have hI : localLift (ι := ι) (1 : Output) = 1 := by
    exact Matrix.one_kronecker_one
  have h := law (ι := ι) 0 (A := 1) 1 (by simp) (a := 1)
    (by simp) (by simp [hI])
  have hz : (0 : Output) = contract (nextMatrix 0 (1 : Frame ι)) := by
    simpa [rejected, realize] using h
  exact identity_readout_nonzero hz.symm

private theorem dependence : ObservationalDependence signature.{u} actual := by
  rintro ⟨⟩
  let ι := ULift.{u} Unit
  refine ⟨⟨ι, inferInstance, inferInstance, 0⟩, 1, 0, ?_⟩
  change contract (nextMatrix 0 (1 : Frame ι)) ≠ contract (nextMatrix 0 (0 : Frame ι))
  have hzero : retainMatrix 0 (0 : Frame ι) = 0 := by
    ext i j
    simp [retainMatrix_apply]
  rw [show contract (nextMatrix 0 (0 : Frame ι)) = 0 from by
    ext b d
    simp [nextMatrix, hzero, contract]]
  exact identity_readout_nonzero

def source : Registration arena.{u} (type_of% @contract_nextFrame_local_conj.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@contract_nextFrame_local_conj.{u}, rejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@contract_nextFrame_local_conj.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.contract_nextFrame_local_conj.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.Covariance.source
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
    contract (nextMatrix p.2.2.2 A)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Covariance

namespace LocalLiftTranspose

open Matrix
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
  (Frame localLift localLift_transpose)

noncomputable section

universe u

private abbrev Params := Σ ι : Type u, DecidableEq ι
private abbrev Input := Matrix (Fin 2) (Fin 2) ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params (fun _ => Input) (fun p => Frame p.1)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p O =>
    letI := p.2
    (localLift O)ᵀ) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [de : DecidableEq ι] (O : Input),
    model.readout () ⟨ι, de⟩ O = localLift Oᵀ

private theorem rejects_zero : ¬ arena.{u}.Law rejected := by
  intro law
  have h := law (ι := ULift.{u} Unit) (1 : Input)
  change (0 : Frame (ULift.{u} Unit)) = _ at h
  have hEntry := congrArg
    (fun M : Frame (ULift.{u} Unit) => M (0, ULift.up ()) (0, ULift.up ())) h
  norm_num [localLift, Matrix.transpose_apply,
    Matrix.kronecker_apply, Matrix.one_apply] at hEntry

private theorem dependence : ObservationalDependence signature.{u} actual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Unit, inferInstance⟩, 1, 0, ?_⟩
  intro h
  have hEntry := congrArg
    (fun M : Frame (ULift.{u} Unit) => M (0, ULift.up ()) (0, ULift.up ())) h
  norm_num [actual, realize, localLift, Matrix.transpose_apply,
    Matrix.kronecker_apply, Matrix.one_apply] at hEntry

def source : Registration arena.{u} (type_of% @localLift_transpose.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@localLift_transpose.{u}, rejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@localLift_transpose.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.localLift_transpose.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.LocalLiftTranspose.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p O =>
    letI := p.2
    (localLift O)ᵀ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end LocalLiftTranspose

namespace RotationOrthogonal

open Matrix
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
  (rotation rotation_orthogonal)

noncomputable section

private abbrev Output := Matrix (Fin 2) (Fin 2) ℝ

private abbrev signature : Signature :=
  SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => Output)

private def actual : Realization signature :=
  realize signature (fun _ s t => rotation s t) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (s t : ℝ) (_hn : s^2 + t^2 = 1),
    model.readout () s t * (rotation s t)ᵀ = 1

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro law
  have h : (0 : Output) = 1 := by
    simpa only [rejected, realize, zero_mul] using law 0 1 (by norm_num)
  exact zero_ne_one h

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨0, -1, 1, ?_⟩
  change rotation 0 (-1) ≠ rotation 0 1
  intro h
  have hentry := congrArg (fun A : Output => A (1 : Fin 2) (0 : Fin 2)) h
  norm_num [rotation] at hentry

def source : Registration arena (type_of% @rotation_orthogonal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rotation_orthogonal, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rotation_orthogonal) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.rotation_orthogonal.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.RotationOrthogonal.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s t => rotation s t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end RotationOrthogonal

namespace RotateX

open Matrix
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
  (rotation xComponent zComponent rotate_x)

noncomputable section

private abbrev Params := Σ _ : ℝ, ℝ
private abbrev State := Matrix (Fin 2) (Fin 2) ℝ

private abbrev signature : Signature :=
  SingleDependentReadout.signature Params (fun _ => State) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => xComponent A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (M : State) (s t : ℝ),
    model.readout () ⟨s, t⟩ (rotation s t * M * (rotation s t)ᵀ) =
      (s^2-t^2) * xComponent M + (2*s*t) * zComponent M

private def offDiagonal : State := !![0, 1; 1, 0]

private theorem rotation_one_zero : rotation 1 0 = (1 : State) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation, Matrix.one_apply]

private theorem offDiagonal_readout :
    actual.readout () ⟨1, 0⟩ (rotation 1 0 * offDiagonal * (rotation 1 0)ᵀ) = 2 := by
  norm_num [actual, realize, rotation_one_zero, xComponent, offDiagonal]

private theorem zero_readout :
    actual.readout () ⟨1, 0⟩ (rotation 1 0 * (0 : State) * (rotation 1 0)ᵀ) = 0 := by
  simp [actual, realize, xComponent]

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro law
  have h := law offDiagonal 1 0
  norm_num [rejected, realize, xComponent, offDiagonal] at h

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨1, 0⟩, rotation 1 0 * offDiagonal * (rotation 1 0)ᵀ,
    rotation 1 0 * (0 : State) * (rotation 1 0)ᵀ, ?_⟩
  rw [offDiagonal_readout, zero_readout]
  norm_num

def source : Registration arena (type_of% @rotate_x) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rotate_x, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rotate_x) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.rotate_x.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.RotateX.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => xComponent A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end RotateX

namespace RotateZ

open Matrix
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
  (rotation xComponent zComponent rotate_z)

noncomputable section

private abbrev Params := Σ _ : ℝ, ℝ
private abbrev State := Matrix (Fin 2) (Fin 2) ℝ

private abbrev signature : Signature :=
  SingleDependentReadout.signature Params (fun _ => State) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ rotated => zComponent rotated) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (M : State) (s t : ℝ),
    model.readout () ⟨s, t⟩ (rotation s t * M * (rotation s t)ᵀ) =
      (s^2-t^2) * zComponent M - (2*s*t) * xComponent M

private def diagonalProbe : State := !![1, 0; 0, 0]

private theorem rotation_at_probe : rotation 1 0 = (1 : State) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation, Matrix.one_apply]

private theorem probe_readout :
    actual.readout () ⟨1, 0⟩ (rotation 1 0 * diagonalProbe * (rotation 1 0)ᵀ) = 1 := by
  rw [rotation_at_probe, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  norm_num [actual, realize, zComponent, diagonalProbe]

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro law
  have hz := law diagonalProbe 1 0
  norm_num [rejected, realize, zComponent, diagonalProbe] at hz

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨1, 0⟩, rotation 1 0 * diagonalProbe * (rotation 1 0)ᵀ,
    rotation 1 0 * 0 * (rotation 1 0)ᵀ, ?_⟩
  rw [probe_readout, Matrix.mul_zero, Matrix.zero_mul]
  norm_num [actual, realize, zComponent]

def source : Registration arena (type_of% @rotate_z) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rotate_z, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rotate_z) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.rotate_z.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.RotateZ.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ rotated => zComponent rotated) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end RotateZ

namespace HalfAngle

open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
  (real_rotation_for_axis)

noncomputable section

private abbrev signature : Signature :=
  SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ s t => 2 * s * t) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (x z : ℝ) (_hzx : x^2 + z^2 = 1),
    ∃ s t : ℝ, s^2 + t^2 = 1 ∧ model.readout () s t = x ∧ s^2 - t^2 = z

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro law
  obtain ⟨s, t, _, h, _⟩ := law 1 0 (by norm_num)
  norm_num [rejected, realize] at h

private theorem halfAngle_readouts :
    let s := 1 / Real.sqrt 2
    (s^2 + (-s)^2 = 1 ∧ actual.readout () s (-s) = -1 ∧ s^2 - (-s)^2 = 0) ∧
    (s^2 + s^2 = 1 ∧ actual.readout () s s = 1 ∧ s^2 - s^2 = 0) := by
  have hs : (1 / Real.sqrt 2)^2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  dsimp only
  simp only [actual, realize]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> nlinarith only [hs]

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  let s := 1 / Real.sqrt 2
  refine ⟨s, -s, s, ?_⟩
  change actual.readout () (1 / Real.sqrt 2) (-(1 / Real.sqrt 2)) ≠
    actual.readout () (1 / Real.sqrt 2) (1 / Real.sqrt 2)
  rw [halfAngle_readouts.1.2.1, halfAngle_readouts.2.2.1]
  norm_num

def source : Registration arena (type_of% @real_rotation_for_axis) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_rotation_for_axis, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@real_rotation_for_axis) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.real_rotation_for_axis.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.HalfAngle.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s t => 2 * s * t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end HalfAngle

end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.TerminalVertical

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry (reaches_iff_disk)
open _root_.Reg.Support

noncomputable section

universe u

private abbrev Params := Σ α : Type u, α → ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => p.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p a => p.2 a) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {α : Type u} (domain : Set α) (x z : α → ℝ)
    (rotate : ℝ → ℝ → α → α) {R : ℝ} (_hR : 0 ≤ R)
    (_rotation_law : ∀ s t a, s^2+t^2=1 → a ∈ domain →
      let b := rotate s t a
      b ∈ domain ∧ x b = (s^2-t^2) * x a + (2*s*t) * z a ∧
        z b = (s^2-t^2) * z a - (2*s*t) * x a)
    (_vertical_cap : ∀ a ∈ domain, |z a| ≤ R)
    (_vertical_attainment : ∀ r ∈ Set.Icc 0 R,
      ∃ a ∈ domain, x a = 0 ∧ z a = r)
    (u v : ℝ),
    (∃ a ∈ domain, x a = u ∧ model.readout () ⟨α, z⟩ a = v) ↔ u^2+v^2 ≤ R^2

private abbrev Plane := ULift.{u} (ℝ × ℝ)
private def diskX (a : Plane.{u}) : ℝ := a.down.1
private def diskZ (a : Plane.{u}) : ℝ := a.down.2
private def unitDisk : Set Plane.{u} := {a | diskX a ^ 2 + diskZ a ^ 2 ≤ 1}

private def diskRotate (s t : ℝ) (a : Plane.{u}) : Plane.{u} :=
  ⟨((s^2-t^2) * diskX a + (2*s*t) * diskZ a,
    (s^2-t^2) * diskZ a - (2*s*t) * diskX a)⟩

private theorem disk_rotation (s t : ℝ) (a : Plane.{u}) (hst : s^2+t^2=1)
    (ha : a ∈ unitDisk) :
    let b := diskRotate s t a
    b ∈ unitDisk ∧ diskX b = (s^2-t^2) * diskX a + (2*s*t) * diskZ a ∧
      diskZ b = (s^2-t^2) * diskZ a - (2*s*t) * diskX a := by
  refine ⟨?_, rfl, rfl⟩
  change diskX (diskRotate s t a) ^ 2 + diskZ (diskRotate s t a) ^ 2 ≤ 1
  calc
    _ = (s^2+t^2)^2 * (diskX a ^ 2 + diskZ a ^ 2) := by
      dsimp [diskRotate, diskX, diskZ]
      ring
    _ = diskX a ^ 2 + diskZ a ^ 2 := by simp [hst]
    _ ≤ 1 := ha

private theorem disk_cap (a : Plane.{u}) (ha : a ∈ unitDisk) : |diskZ a| ≤ 1 := by
  change diskX a ^ 2 + diskZ a ^ 2 ≤ 1 at ha
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  nlinarith [sq_nonneg (diskX a)]

private theorem disk_attainment (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    ∃ a ∈ unitDisk.{u}, diskX a = 0 ∧ diskZ a = r := by
  refine ⟨⟨(0, r)⟩, ?_, rfl, rfl⟩
  change (0 : ℝ)^2 + r^2 ≤ 1
  simpa using (sq_le_sq₀ hr.1 zero_le_one).mpr hr.2

private theorem rejects_zero : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨_, _, _, hz⟩ := (law unitDisk diskX diskZ diskRotate (R := 1)
    zero_le_one disk_rotation disk_cap disk_attainment 0 1).mpr (by norm_num)
  exact zero_ne_one hz

private theorem dependence : ObservationalDependence signature.{u} actual := by
  rintro ⟨⟩
  refine ⟨⟨Plane.{u}, diskZ⟩, ⟨(0, 0)⟩, ⟨(0, 1)⟩, ?_⟩
  exact zero_ne_one

def source : Registration arena.{u} (type_of% @reaches_iff_disk.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reaches_iff_disk.{u}, rejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reaches_iff_disk.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.reaches_iff_disk.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.TerminalVertical.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p a => p.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.TerminalVertical
