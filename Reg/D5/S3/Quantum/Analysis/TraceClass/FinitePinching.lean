import D5.S3.Quantum.Analysis.TraceClass.FinitePinching
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open LeanInformationAudit TraceClassCompression
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Quantum.Analysis.TraceClass.FinitePinching

universe u v

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ x _ => x ≤ -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type v} [Fintype ι]
    (P : ι → H →L[ℂ] H) (_hP : ∀ i, IsStarProjection (P i))
    (_horth : ∀ i j, i ≠ j → P i * P j = 0) (T : TraceClass H),
    ‖∑ i, compress (P i) T‖ = ∑ i, ‖compress (P i) T‖ ∧
      R.readout () () (∑ i, ‖compress (P i) T‖) ‖T‖

private abbrev Sample := EuclideanSpace ℂ (ULift.{u} Unit)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  have hbad := (h (H := Sample.{u}) (ι := ULift.{v} Unit) (fun _ => 0)
    (fun _ => IsStarProjection.zero _) (fun _ _ _ => zero_mul _) 0).2
  change (∑ i : ULift.{v} Unit, ‖compress (0 : Sample.{u} →L[ℂ] Sample.{u}) 0‖) ≤ -1 at hbad
  have hn : (0 : ℝ) ≤ ∑ i : ULift.{v} Unit, ‖compress (0 : Sample.{u} →L[ℂ] Sample.{u}) 0‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun h 0) le_rfl
  norm_num at hbad

def sourceRegistration : Registration arena.{u,v} (type_of% @norm_sum_compress_eq_and_le.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨norm_sum_compress_eq_and_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_sum_compress_eq_and_le.{u,v}) (Realization signature) Unit Unit where
  unitName := `TraceClassCompression.norm_sum_compress_eq_and_le.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.TraceClass.FinitePinching.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.TraceClass.FinitePinching
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.TraceClass.FinitePinching
