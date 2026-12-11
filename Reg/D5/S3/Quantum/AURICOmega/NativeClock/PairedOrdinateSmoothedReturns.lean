import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.HeightNormalization (count)
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.SignedReturnLimits
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnCoefficients (fixedDegreeBell)
open Filter LeanInformationAudit
open scoped Topology

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ density => density ^ 2) Empty.elim

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) Empty.elim

def arena : Arena where
  signature := signature
  Law R :=
    ((∀ M, Tendsto (fun H => R.readout () () ((count H : ℝ) / H) *
        (signedPrimeClockReturns M H).1) atTop (𝓝 (fixedDegreeBell M))) ∧
      Tendsto fixedDegreeBell atTop (𝓝 bellLimitCoefficient)) ∧
    (∀ M, Tendsto (fun H => ((count H : ℝ) / H)^2 * (signedPrimeClockReturns M H).2)
      atTop (𝓝 0))

private theorem erased_law_false : ¬ arena.Law erased := by
  intro failure
  obtain ⟨⟨pointwise, limit⟩, _⟩ := failure
  have zero (M : ℕ) : fixedDegreeBell M = 0 := by
    have h := pointwise M
    change Tendsto (fun H => 0 * (signedPrimeClockReturns M H).1) atTop (𝓝 (fixedDegreeBell M)) at h
    simp only [zero_mul] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have bellZero : fixedDegreeBell = fun _ => 0 := funext zero
  rw [bellZero] at limit
  have coefficientZero : bellLimitCoefficient = 0 :=
    tendsto_nhds_unique limit tendsto_const_nhds
  have positive := signed_clock_bell_limit_interval.1
  rw [coefficientZero] at positive
  norm_num at positive

private theorem observed_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ)^2 ≠ (1 : ℝ)^2
  norm_num

def evidence : Registration arena (type_of% @signed_clock_return_limits) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨signed_clock_return_limits, erased, erased_law_false⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_law_false
  dependence := observed_dependence

def registerSignedClockReturnLimits :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@signed_clock_return_limits) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.signedClockReturnLimits
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ density => density ^ 2) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "body", "fn", "fn", "arg",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns
