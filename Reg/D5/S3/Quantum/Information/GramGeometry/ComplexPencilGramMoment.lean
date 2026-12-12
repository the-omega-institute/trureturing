import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Information.GramGeometry.ComplexPencilGramMoment
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Quantum.Information.GramGeometry.ComplexPencilGramMoment
open Matrix LeanInformationAudit MeasureTheory TopologicalSpace
open scoped BigOperators
open _root_.D5.S3.Quantum.Information.GramGeometry.ComplexPencilGramMoment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

noncomputable section
universe u v
set_option linter.checkUnivs false

private abbrev Params := (_d : ℕ) × (m : Type u) × (n : Type v) ×
  (_fm : Fintype m) × Fintype n
private abbrev Sig :=
  signature Params.{u,v} (fun p => Fin p.1 → Matrix p.2.1 p.2.2.1 ℂ) (fun _ => ℂ)

private def gramNumerator {d : ℕ} {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    (A : Fin d → Matrix m n ℂ) : ℂ :=
  Matrix.trace ((∑ i, (A i)ᴴ * A i) * (∑ i, (A i)ᴴ * A i)) +
    Matrix.trace ((∑ i, A i * (A i)ᴴ) * (∑ i, A i * (A i)ᴴ))

private def observe (p : Params.{u,v}) (A : Fin p.1 → Matrix p.2.1 p.2.2.1 ℂ) : ℂ :=
  letI : Fintype p.2.1 := p.2.2.2.1
  letI : Fintype p.2.2.1 := p.2.2.2.2
  gramNumerator A

private def actual : Realization Sig.{u,v} :=
  realize Sig (fun _ => observe) (fun e => nomatch e)
private def bad : Realization Sig.{u,v} :=
  realize Sig (fun _ _ _ => 1) (fun e => nomatch e)

private def law (r : Realization Sig.{u,v}) : Prop :=
  ∀ {d : ℕ} [NeZero d] {m : Type u} {n : Type v} [fm : Fintype m] [fn : Fintype n]
    (A : Fin d → Matrix m n ℂ),
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      let P := ∑ i : Fin d, U.1 i 0 • A i
      Matrix.trace ((Pᴴ * P) * (Pᴴ * P))
      ∂(Measure.haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ)))) =
      r.readout () ⟨d, m, n, fm, fn⟩ A / ((d : ℂ) * (d + 1))

private abbrev arena : Arena where
  signature := Sig.{u,v}
  Law := law

private theorem badFails : ¬ arena.{u,v}.Law bad := by
  intro h
  have hbad := h (fun _ : Fin 1 => (0 : Matrix (ULift.{u} Unit) (ULift.{v} Unit) ℂ))
  norm_num [bad, realize] at hbad

private theorem dependence : ObservationalDependence Sig.{u,v} actual := by
  intro role
  let M := ULift.{u} Unit
  let N := ULift.{v} Unit
  let A : Fin 1 → Matrix M N ℂ := fun _ => Matrix.of fun _ _ => 1
  refine ⟨⟨1, M, N, inferInstance, inferInstance⟩, (fun _ => 0), A, ?_⟩
  change gramNumerator (fun _ => (0 : Matrix M N ℂ)) (d := 1) ≠ gramNumerator A
  norm_num [gramNumerator, A, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_unique, M, N]

private def evidence : Registration arena.{u,v} (type_of% (@firstColumn_gram_trace_sq.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@firstColumn_gram_trace_sq.{u,v}, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

private def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@firstColumn_gram_trace_sq.{u,v}) (Realization Sig.{u,v}) Unit Unit where
  unitName := .str ``evidence "unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨evidence.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Sig (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.ComplexPencilGramMoment
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end
end Reg.D5.S3.Quantum.Information.GramGeometry.ComplexPencilGramMoment
