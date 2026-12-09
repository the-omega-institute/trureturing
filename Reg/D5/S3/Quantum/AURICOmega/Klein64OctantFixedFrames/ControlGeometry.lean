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

end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
