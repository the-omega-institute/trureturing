import D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound audit of the component fixed-space criterion. -/

namespace Reg.D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements

open _root_.D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements
open _root_.D5.S3.Quantum.Decoherence.ProjectedUnistochasticDynamics
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

noncomputable section

universe u

private abbrev ReadoutParameters :=
  Σ labels : Type u, Σ _ : Fintype labels, Σ _ : DecidableEq labels, Matrix labels labels ℂ

private abbrev fixedSignature : Signature where
  Params := ReadoutParameters.{u}
  State p := Matrix p.1 p.1 ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix p.1 p.1 ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualPair : Realization fixedSignature.{u} :=
  realize fixedSignature (fun _ p X =>
    @pairReadout p.1 p.2.1 p.2.2.1 p.2.2.2 X) (fun e => nomatch e)

private def erasedPair : Realization fixedSignature.{u} :=
  realize fixedSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev fixedArena : Arena where
  signature := fixedSignature.{u}
  Law R := ∀ {ι : Type u} [finiteLabels : Fintype ι] [decideLabels : DecidableEq ι]
    (U : Matrix ι ι ℂ), U ∈ unitaryGroup ι ℂ → ∀ X : Matrix ι ι ℂ,
    R.readout () ⟨ι, finiteLabels, decideLabels, U⟩ X = X ↔
      ∃ f : Sum ι ι → ℂ,
        (∀ a b, SameComponent (transitionMatrix U) a b → f a = f b) ∧
        X = Matrix.diagonal (fun i => f (.inl i))

private theorem erased_rejected : ¬ fixedArena.{u}.Law erasedPair := by
  intro h
  let U : Matrix PUnit.{u + 1} PUnit ℂ := 1
  have hz := (h U (one_mem _) 1).mpr ⟨fun _ => 1, fun _ _ _ => rfl, Matrix.diagonal_one.symm⟩
  exact zero_ne_one hz

private theorem actual_dependence : ObservationalDependence fixedSignature.{u} actualPair := by
  intro _
  let U : Matrix PUnit.{u + 1} PUnit ℂ := 1
  refine ⟨⟨PUnit, inferInstance, inferInstance, U⟩, 0, 1, ?_⟩
  change pairReadout U 0 ≠ pairReadout U 1
  have hzero : pairReadout U 0 = 0 :=
    (pair_fixed_iff U (one_mem _) 0).mpr ⟨fun _ => 0, fun _ _ _ => rfl, Matrix.diagonal_zero.symm⟩
  have hone : pairReadout U 1 = 1 :=
    (pair_fixed_iff U (one_mem _) 1).mpr ⟨fun _ => 1, fun _ _ _ => rfl, Matrix.diagonal_one.symm⟩
  rw [hzero, hone]
  exact zero_ne_one

def fixedFamily : Registration fixedArena.{u} (type_of% @pair_fixed_iff.{u}) where
  actual := actualPair
  bridge := Iff.rfl
  variation := ⟨@pair_fixed_iff.{u}, erasedPair, erased_rejected⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erasedPair, fun other h => (h (Subsingleton.elim other role)).elim,
        rfl, erased_rejected⟩
    · intro anchor
      exact nomatch anchor
  dependence := actual_dependence

def fixedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pair_fixed_iff.{u}) (Realization fixedSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements.pair_fixed_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements.fixedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fixedArena.{u}⟩
  objectArena := .source ⟨fixedArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixedArena.{u} ⟨fixedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fixedSignature
    (fun _ p X => @pairReadout p.1 p.2.1 p.2.2.1 p.2.2.2 X)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private def actualAverage : Realization fixedSignature.{u} :=
  realize fixedSignature (fun _ p X =>
    @componentReadout p.1 p.2.1 p.2.2.1 p.2.2.2 X) (fun e => nomatch e)

private abbrev averageArena : Arena where
  signature := fixedSignature.{u}
  Law R := ∀ {ι : Type u} [finiteLabels : Fintype ι] [decideLabels : DecidableEq ι]
    (U : Matrix ι ι ℂ), U ∈ unitaryGroup ι ℂ → ∀ X Y : Matrix ι ι ℂ,
    Y = R.readout () ⟨ι, finiteLabels, decideLabels, U⟩ X ↔
      pairReadout U Y = Y ∧ ∀ i : ι,
        (∑ k ∈ columns (transitionMatrix U) (.inl i), Y k k) =
          ∑ k ∈ columns (transitionMatrix U) (.inl i), X k k

private theorem average_erased_rejected : ¬ averageArena.{u}.Law erasedPair := by
  intro h
  let U : Matrix PUnit.{u + 1} PUnit ℂ := 1
  have hf : pairReadout U 1 = 1 :=
    (pair_fixed_iff U (one_mem _) 1).mpr
      ⟨fun _ => 1, fun _ _ _ => rfl, Matrix.diagonal_one.symm⟩
  have hz := (h U (one_mem _) 1 1).mpr ⟨hf, fun _ => rfl⟩
  exact one_ne_zero hz

private theorem average_dependence : ObservationalDependence fixedSignature.{u} actualAverage := by
  intro _
  let U : Matrix PUnit.{u + 1} PUnit ℂ := 1
  refine ⟨⟨PUnit, inferInstance, inferInstance, U⟩, 0, 1, ?_⟩
  change componentReadout U 0 ≠ componentReadout U 1
  have hzero : componentReadout U 0 = 0 :=
    ((component_readout_unique U (one_mem _) 0 0).mpr
      ⟨(pair_fixed_iff U (one_mem _) 0).mpr
        ⟨fun _ => 0, fun _ _ _ => rfl, Matrix.diagonal_zero.symm⟩, fun _ => rfl⟩).symm
  have hone : componentReadout U 1 = 1 :=
    ((component_readout_unique U (one_mem _) 1 1).mpr
      ⟨(pair_fixed_iff U (one_mem _) 1).mpr
        ⟨fun _ => 1, fun _ _ _ => rfl, Matrix.diagonal_one.symm⟩, fun _ => rfl⟩).symm
  rw [hzero, hone]
  exact zero_ne_one

def averageFamily : Registration averageArena.{u} (type_of% @component_readout_unique.{u}) where
  actual := actualAverage
  bridge := Iff.rfl
  variation := ⟨@component_readout_unique.{u}, erasedPair, average_erased_rejected⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erasedPair, fun other h => (h (Subsingleton.elim other role)).elim,
        rfl, average_erased_rejected⟩
    · intro anchor
      exact nomatch anchor
  dependence := average_dependence

def averageRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@component_readout_unique.{u}) (Realization fixedSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements.component_readout_unique.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements.averageFamily
  realizationSource := none
  generated := false
  arena := .source ⟨averageArena.{u}⟩
  objectArena := .source ⟨averageArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source averageArena.{u} ⟨averageFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fixedSignature
    (fun _ p X => @componentReadout p.1 p.2.1 p.2.2.1 p.2.2.2 X)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Decoherence.AlternatingUnreadMeasurements
