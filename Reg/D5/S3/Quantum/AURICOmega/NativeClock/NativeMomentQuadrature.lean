import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentQuadrature
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentQuadrature

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleUniformMoments
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PrimeLocalCircle
open MeasureTheory
open scoped Interval

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ, (nativeTargetMoment (R.readout () () k) : ℝ) =
    (1 / 2 : ℝ) * (∫ u : ℝ in (-1)..1, ((4 + Real.sqrt 7 * u) / 8)^k)

private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have h₁ := h 1
  change (nativeTargetMoment 0 : ℝ) =
    (1 / 2 : ℝ) * (∫ u : ℝ in (-1)..1, ((4 + Real.sqrt 7 * u) / 8)^1) at h₁
  rw [← raw_moment_integral 1] at h₁
  have hzero : nativeTargetMoment 0 = 1 := by
    norm_num [nativeTargetMoment, Finset.sum_range_succ]
  have hone : nativeTargetMoment 1 = 1 / 2 := by
    norm_num [nativeTargetMoment, Finset.sum_range_succ]
  norm_num [hzero, hone] at h₁

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@raw_moment_integral)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨raw_moment_integral, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@raw_moment_integral) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleUniformMoments.raw_moment_integral.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentQuadrature.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentQuadrature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentQuadrature
