import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Hyperbolic.RealTanhNonneg
import Reg.Support.SingleDependentReadout
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic.NormNum

namespace Reg.D5.S3.Analytic.Hyperbolic.RealTanhNonneg

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.Hyperbolic.RealTanhNonneg (tanh_nonneg)

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => Real.tanh h) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {h : ℝ}, 0 ≤ h → 0 ≤ R.readout () () h

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have bad : (0 : ℝ) ≤ -1 := h (h := 0) le_rfl
  norm_num at bad

def source : Registration arena (type_of% @tanh_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tanh_nonneg, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejectedLaw
  dependence := by
    intro i
    exact ⟨(), 0, 1, Real.tanh_injective.ne zero_ne_one⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tanh_nonneg) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Analytic.Hyperbolic.RealTanhNonneg.unit
  realizationName := `Reg.D5.S3.Analytic.Hyperbolic.RealTanhNonneg.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => Real.tanh h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Hyperbolic.RealTanhNonneg
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Analytic.Hyperbolic.RealTanhNonneg
