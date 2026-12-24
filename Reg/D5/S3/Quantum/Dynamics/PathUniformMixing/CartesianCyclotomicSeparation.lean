import D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the left path frequencies in the independence and mixed-relation laws. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation
open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations (PathIndex frequency)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

noncomputable section

namespace Independence

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun a => Option (PositiveIndex (2 ^ a)))
    (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ a i => i.elim (1 : ℂ) (fun r => (positiveFrequency (2 ^ a) r : ℂ)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : ℕ} (_ : Odd b),
    LinearIndependent (cyclotomicSubfield b) (fun i => R.readout () a i)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hi := Fintype.linearIndependent_iff.mp (h (a := 2) (b := 9) (by decide))
    (fun _ => 1) (by simp [rejected, realize]) none
  exact one_ne_zero hi

def sourceRegistration : Registration arena (type_of% @one_and_positive_frequencies_independent) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_and_positive_frequencies_independent, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ actual rejected rejected_fails
  dependence := by
    intro i
    let r : PositiveIndex 4 := ⟨1, by decide⟩
    refine ⟨2, none, some r, fun he => ?_⟩
    have hs : (none : Option (PositiveIndex 4)) = some r :=
      (one_and_positive_frequencies_independent (a := 2) (b := 9) (by decide)).injective he
    cases hs

def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@one_and_positive_frequencies_independent) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``one_and_positive_frequencies_independent "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ a i => i.elim (1 : ℂ) (fun r => (positiveFrequency (2 ^ a) r : ℂ)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn", "fn", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Independence

namespace MixedRelation

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun a => PositiveIndex (2 ^ a)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ a i => positiveFrequency (2 ^ a) i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : ℕ} (_ : Odd b) (c : PositiveIndex (2 ^ a) → ℤ) (d : PathIndex b → ℤ),
    (∑ i, (c i : ℝ) * R.readout () a i) + (∑ j, (d j : ℝ) * frequency b j) = 0 ↔
      (∀ i, c i = 0) ∧ (∑ j, (d j : ℝ) * frequency b j) = 0

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hz := (h (a := 2) (b := 9) (by decide) (fun _ => 1) (fun _ => 0)).mp
    (by simp [rejected, realize])
  exact one_ne_zero (hz.1 ⟨1, by decide⟩)

def sourceRegistration : Registration arena (type_of% @mixed_integer_relation_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixed_integer_relation_iff, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ actual rejected rejected_fails
  dependence := by
    intro i
    let r : PositiveIndex 8 := ⟨1, by decide⟩
    let s : PositiveIndex 8 := ⟨2, by decide⟩
    refine ⟨3, r, s, fun he => ?_⟩
    have he' : some r = some s :=
      (one_and_positive_frequencies_independent (a := 3) (b := 9) (by decide)).injective
        (congrArg Complex.ofReal he)
    exact (by decide : r ≠ s) (Option.some.inj he')

def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixed_integer_relation_iff) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``mixed_integer_relation_iff "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ a i => positiveFrequency (2 ^ a) i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg",
        "fn", "arg", "arg", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MixedRelation

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianCyclotomicSeparation
