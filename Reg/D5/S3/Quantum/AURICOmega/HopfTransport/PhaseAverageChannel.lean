import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PhaseAverageChannel

/-! Source-bound audit of the first equality in the phase-average specification. -/

open scoped Quaternion BigOperators
open Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel (unitI unitJ)
open _root_.D5.S3.Quantum.AURICOmega.QuaternionRayKernel (hopf spinor)
open _root_.D5.S3.Quantum.Information.ActualPureQubitCostInfimum (bloch)
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PhaseAverageChannel

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PhaseAverageChannel

abbrev UnitQuat := unitary ℍ[ℝ]

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : UnitQuat, UnitQuat)
    (fun _ => UnitQuat) (fun _ => ℍ[ℝ])

def actual : Realization signature :=
  realize signature (fun _ p q => transportedMean p.1 p.2 q) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (L R q : UnitQuat),
    let c := (hopf R⁻¹).imI
    let x := hopf (L * q * R⁻¹)
    let y := hopf (L * (q * unitI) * R⁻¹)
    let u := (spinor (q : ℍ[ℝ])).ofLp
    let v := transportedMean 1 R q
    r.readout () ⟨L, R⟩ q = c • ((L : ℍ[ℝ]) * hopf q * star (L : ℍ[ℝ])) ∧
      (1/2 : ℝ) • (x + y) = transportedMean L R q ∧
      Quaternion.normSq (x-y) = 4 * (1-c^2) ∧
      bloch (phaseAverageMap R (vecMulVec u (star u))) =
        WithLp.toLp 2 ![v.imK, v.imJ, v.imI] ∧
      (∀ A, phaseAverageMap R A =
        c • A + ((1-c)/2) • (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      (∀ A, (phaseAverageMap R A).trace = A.trace) ∧
      ((phaseAverageMap R).IsCompletelyPositive ↔ -1/3 ≤ c) ∧
      (∃ basis : Fin 4 → (Fin 2 × Fin 2 → ℂ),
        (∑ k, vecMulVec (basis k) (star (basis k))) =
          (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∧
        ∀ k, basis k ≠ 0 ∧
          ((1/2 : ℝ) • (phaseAverageMap R).choi_matrix) *ᵥ basis k =
            (if k = 0 then (1+3*c)/4 else (1-c)/4 : ℝ) • basis k)

private lemma at_identity (q : UnitQuat) : transportedMean 1 1 q = hopf q := by
  have h := (phase_average_spec 1 1 q).1
  simpa [hopf, unitI] using h

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := congrArg (fun x : ℍ[ℝ] => x.imI) (h 1 1 1).1
  norm_num [rejected, realize, hopf, unitI] at hc

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 1⟩, 1, unitJ, ?_⟩
  change transportedMean 1 1 1 ≠ transportedMean 1 1 unitJ
  rw [at_identity, at_identity]
  intro h
  have hc := congrArg (fun x : ℍ[ℝ] => x.imI) h
  norm_num [hopf, unitI, unitJ, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_mul] at hc

def source : Registration arena (type_of% @phase_average_spec) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@phase_average_spec, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_average_spec) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PhaseAverageChannel.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PhaseAverageChannel.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => transportedMean p.1 p.2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PhaseAverageChannel
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PhaseAverageChannel
