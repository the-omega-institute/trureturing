import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.RandomCircuits.HaarFirstColumnMoments
import Reg.Support.UniverseSingleReadout

/-! # Source registrations for the indexed Haar first-column moments -/

namespace Reg.D5.S3.Quantum.RandomCircuits.HaarFirstColumnMoments

open MeasureTheory TopologicalSpace LeanInformationAudit
open _root_.D5.S3.Quantum.RandomCircuits.HaarFirstColumnMoments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (sensitivity signature)

noncomputable section
set_option autoImplicit false

namespace SecondMoment

private abbrev Params := (d : ℕ) × Fin d
private abbrev Sig := signature Params (fun p => Fin p.1) (fun _ => ℂ)

private def observe (p : Params) (j : Fin p.1) : ℂ :=
  if p.2 = j then 1 else 0

private def actual : Realization Sig :=
  realize Sig (fun _ => observe) (fun e => nomatch e)

private def alwaysDiagonal : Realization Sig :=
  realize Sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := Sig
  Law r := ∀ {d : ℕ} [NeZero d] (i j : Fin d),
    (∫ u : Matrix.unitaryGroup (Fin d) ℂ, star (u.1 i 0) * u.1 j 0
      ∂(Measure.haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ)))) =
      r.readout () ⟨d, i⟩ j / (d : ℂ)

private theorem alwaysDiagonal_fails : ¬ arena.Law alwaysDiagonal := by
  intro h
  have ha := firstColumn_secondMoment (0 : Fin 2) 1
  have hb := h (0 : Fin 2) 1
  rw [ha] at hb
  norm_num [alwaysDiagonal, realize] at hb

private theorem dependence : ObservationalDependence Sig actual := by
  intro role
  refine ⟨⟨2, 0⟩, 0, 1, ?_⟩
  norm_num [actual, realize, observe]

private def evidence : Registration arena (type_of% (@firstColumn_secondMoment)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@firstColumn_secondMoment, alwaysDiagonal, alwaysDiagonal_fails⟩
  sensitivity := sensitivity arena.Law actual alwaysDiagonal alwaysDiagonal_fails
  dependence := dependence

private def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@firstColumn_secondMoment) (Realization Sig) Unit Unit where
  unitName := .str ``evidence "unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Sig (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.RandomCircuits.HaarFirstColumnMoments
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end SecondMoment

namespace FourthMoment

private abbrev Params := (d : ℕ) × (_i : Fin d) × (_j : Fin d) × Fin d

private abbrev Sig : Signature where
  Params := Params
  State p := Fin p.1
  Role := Bool
  finiteRole :=
    ⟨⟨([false, true] : List Bool), by decide⟩, fun b => by cases b <;> decide⟩
  nonemptyRole := inferInstance
  Output _ _ := ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def direct (p : Params) (l : Fin p.1) : ℂ :=
  if p.2.1 = p.2.2.1 ∧ p.2.2.2 = l then 1 else 0

private def exchanged (p : Params) (l : Fin p.1) : ℂ :=
  if p.2.1 = l ∧ p.2.2.2 = p.2.2.1 then 1 else 0

-- The role order above matches the source's direct and exchanged occurrences.
private def observe (role : Bool) (p : Params) (l : Fin p.1) : ℂ :=
  Bool.rec (direct p l) (exchanged p l) role

private def actual : Realization Sig :=
  realize Sig observe (fun e => nomatch e)

private def omitRole (omitted : Bool) : Realization Sig :=
  realize Sig (fun role p l => if role = omitted then 0 else observe role p l)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := Sig
  Law r := ∀ {d : ℕ} [NeZero d] (i j k l : Fin d),
    (∫ u : Matrix.unitaryGroup (Fin d) ℂ,
      star (u.1 i 0) * u.1 j 0 * star (u.1 k 0) * u.1 l 0
      ∂(Measure.haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ)))) =
      (r.readout false ⟨d, i, j, k⟩ l + r.readout true ⟨d, i, j, k⟩ l) /
        ((d : ℂ) * (d + 1))

private theorem omitRole_fails (omitted : Bool) : ¬ arena.Law (omitRole omitted) := by
  intro h
  have ha := firstColumn_fourthMoment (0 : Fin 2) 0 0 0
  have hb := h (0 : Fin 2) 0 0 0
  rw [ha] at hb
  cases omitted <;> norm_num [omitRole, realize, observe, direct, exchanged] at hb

private theorem dependence : ObservationalDependence Sig actual := by
  intro role
  cases role
  · refine ⟨⟨2, 0, 0, 1⟩, 1, 0, ?_⟩
    norm_num [actual, realize, observe, direct]
  · refine ⟨⟨2, 0, 1, 1⟩, 0, 1, ?_⟩
    norm_num [actual, realize, observe, exchanged]

private theorem roleSensitivity : Sensitivity arena actual := by
  constructor
  · intro role
    refine ⟨omitRole role, ?_, ?_, omitRole_fails role⟩
    · intro other different
      funext p l
      simp [omitRole, actual, realize, different]
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private def evidence : Registration arena (type_of% (@firstColumn_fourthMoment)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@firstColumn_fourthMoment, omitRole true, omitRole_fails true⟩
  sensitivity := roleSensitivity
  dependence := dependence

private def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@firstColumn_fourthMoment) (Realization Sig) Unit Unit where
  unitName := .str ``evidence "unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Sig observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.RandomCircuits.HaarFirstColumnMoments
    definition := none
    coordinates := #[0, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end FourthMoment

end
end Reg.D5.S3.Quantum.RandomCircuits.HaarFirstColumnMoments
