import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanHalflineMellinKernel

/-! Audit of the reciprocal-tail integral on its actual scalar source. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanHalflineMellinKernel
open LeanInformationAudit

namespace Reg.D5.S3.Observer.Hilbert.NymanHalflineMellinKernel

abbrev signature := Reg.Support.SingleDependentReadout.signature ℝ
  (fun _ => ℝ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ a x =>
    ((Int.fract (1 / (a * x)) : ℝ) : ℂ) / (x : ℂ)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (a : ℝ), 1 ≤ a →
    (∫ x in Ioi (1 : ℝ), R.readout () a x) = (a : ℂ)⁻¹

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 1 (by norm_num)
  norm_num [rejected, realize] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 2, 4, ?_⟩
  change ((Int.fract (1 / (1 * 2 : ℝ)) : ℝ) : ℂ) / 2 ≠
    ((Int.fract (1 / (1 * 4 : ℝ)) : ℝ) : ℂ) / 4
  norm_num

def family : Registration arena (type_of% @source_tail_integral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨source_tail_integral, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_tail_integral) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanHalflineMellinKernel.source_tail_integral.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanHalflineMellinKernel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a x =>
    ((Int.fract (1 / (a * x)) : ℝ) : ℂ) / (x : ℂ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanHalflineMellinKernel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family

end Reg.D5.S3.Observer.Hilbert.NymanHalflineMellinKernel
