import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.BalazardReciprocalCells

/-! Audit of the complete jump energy in the actual Nyman synthesis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.BalazardReciprocalCells
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open LeanInformationAudit
open scoped BigOperators

namespace Reg.D5.S3.Observer.Hilbert.BalazardReciprocalCells

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N)) (fun _ => ℕ → ℝ)

def jumpSequence (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) : ℕ → ℝ :=
  fun j => ‖jumpReadout N c (j + 1)‖ ^ 2

def actual : Realization signature :=
  realize signature (fun _ N c => jumpSequence N c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ j => if j = 0 then 1 else 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ N c, Summable (R.readout () N c) ∧
    (∑' j, R.readout () N c j) ≤ 5 * ‖synthesis N c‖ ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (h 0 0).2
  norm_num [rejected, realize] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, EuclideanSpace.basisFun (Fin 1) ℂ 0, ?_⟩
  intro he
  have hh := congrArg (fun f : ℕ → ℝ => f 0) he
  norm_num [actual, realize, jumpSequence, jumpReadout] at hh

def family : Registration arena (type_of% @synthesis_jump_energy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨synthesis_jump_energy, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@synthesis_jump_energy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.BalazardReciprocalCells.synthesis_jump_energy.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.BalazardReciprocalCells.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => jumpSequence N c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.BalazardReciprocalCells
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family

namespace SixtyfourFifteenths

def arena : Arena where
  signature := signature
  Law R := ∀ N c, Summable (R.readout () N c) ∧
    (∑' j, R.readout () N c j) ≤ (64 / 15 : ℝ) * ‖synthesis N c‖ ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (h 0 0).2
  norm_num [rejected, realize] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, EuclideanSpace.basisFun (Fin 1) ℂ 0, ?_⟩
  intro he
  have hh := congrArg (fun f : ℕ → ℝ => f 0) he
  norm_num [actual, realize, jumpSequence, jumpReadout] at hh

def family : Registration arena (type_of% @synthesis_jump_energy_sixtyfour_fifteenths) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨synthesis_jump_energy_sixtyfour_fifteenths, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@synthesis_jump_energy_sixtyfour_fifteenths) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.BalazardReciprocalCells.synthesis_jump_energy_sixtyfour_fifteenths.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.BalazardReciprocalCells.SixtyfourFifteenths.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => jumpSequence N c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.BalazardReciprocalCells
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family

end SixtyfourFifteenths

end Reg.D5.S3.Observer.Hilbert.BalazardReciprocalCells
