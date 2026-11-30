import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Walks.Q61Clock.Q61PellClockRate
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.Walks.Q61Clock.Q61PellClockRate

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S1.Recurrence.PellCompanionGcd (P)
open _root_.Q61ClosedCircleTransfer (theta theta_bounds)
open _root_.Q61DiminishingClock (optimalGain)
open _root_.Q61PellClockRate (optimalGain_eq_pell_plateau)

set_option autoImplicit false
noncomputable section

abbrev gainSignature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def gainActual : Realization gainSignature :=
  realize gainSignature (fun _ _ n => optimalGain n) (fun e => Empty.elim e)

def gainRejected : Realization gainSignature :=
  realize gainSignature (fun _ _ _ => 0) (fun e => Empty.elim e)

abbrev gainArena : Arena where
  signature := gainSignature
  Law r := ∀ k n : ℕ, P (k + 1) ≤ n → n < P (k + 2) →
    r.readout () () n = theta ^ (k + 1)

private theorem gainBad : ¬ gainArena.Law gainRejected := by
  intro h
  have hzero : (0 : ℝ) = theta ^ (0 + 1 : ℕ) :=
    h 0 1 (by decide) (by decide)
  exact (pow_pos theta_bounds.1 _).ne' hzero.symm

private theorem gainDependence : ObservationalDependence gainSignature gainActual := by
  intro i
  refine ⟨(), 1, 2, ?_⟩
  change optimalGain 1 ≠ optimalGain 2
  rw [optimalGain_eq_pell_plateau 0 1 (by decide) (by decide),
    optimalGain_eq_pell_plateau 1 2 (by decide) (by decide)]
  have h := mul_lt_mul_of_pos_left theta_bounds.2 theta_bounds.1
  rw [mul_one] at h
  simpa [pow_succ] using h.ne'

def gainSource : Registration gainArena
    (type_of% @optimalGain_eq_pell_plateau) where
  actual := gainActual
  bridge := Iff.rfl
  variation := ⟨optimalGain_eq_pell_plateau, gainRejected, gainBad⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨gainRejected, ?_, rfl, gainBad⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := gainDependence

def gainRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@optimalGain_eq_pell_plateau) (Realization gainSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Graph.Walks.Q61Clock.Q61PellClockRate.gain
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Walks.Q61Clock.Q61PellClockRate.gainSource
  realizationSource := none
  generated := false
  arena := .source ⟨gainArena⟩
  objectArena := .source ⟨gainArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gainArena ⟨gainSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gainSignature (fun _ _ n => optimalGain n) (fun e => Empty.elim e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Walks.Q61Clock.Q61PellClockRate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }
