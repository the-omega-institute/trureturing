import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum

open _root_.D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped ENNReal unitInterval

private def fair : Schedule := fun _ => ⟨1/2, by constructor <;> norm_num⟩

private theorem fair_admissible : Admissible fair := by
  refine ⟨1/2, by norm_num, ?_⟩
  intro t
  constructor <;> norm_num [fair]

abbrev signature : Signature where
  Params := ℕ
  State _ := Schedule
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ≥0∞
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ n p => expected n p) (fun a => nomatch a)

def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ,
    (∀ p : Schedule, Admissible p →
      expected n p < ⊤ ∧ (↑(n+2) : ℝ≥0∞) < R.readout () n p) ∧
    IsGLB {e : ℝ≥0∞ | ∃ p : Schedule, Admissible p ∧ expected n p = e}
      (↑(n+2) : ℝ≥0∞)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hbad : (↑(0+2 : ℕ) : ℝ≥0∞) < 0 := ((h 0).1 fair fair_admissible).2
  exact (not_lt_of_ge (zero_le (a := (↑(0+2 : ℕ) : ℝ≥0∞)))) hbad

private theorem actual_nonconstant : ObservationalDependence signature actual := by
  classical
  intro i
  cases i
  have strict : (↑(0+2 : ℕ) : ℝ≥0∞) < expected 0 fair := ((result 0).1 fair fair_admissible).2
  by_contra! hconstant
  have hlow : expected 0 fair ∈ lowerBounds
      {e : ℝ≥0∞ | ∃ p : Schedule, Admissible p ∧ expected 0 p = e} := by
    rintro e ⟨p, hp, rfl⟩
    exact le_of_eq (hconstant 0 fair p)
  exact (not_le_of_gt strict) ((result 0).2.2 hlow)

def registration : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, zeroReadout, zero_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, rfl, zero_rejected⟩
      intro j neq
      exact False.elim (neq (Subsingleton.elim _ _))
    · intro a
      exact nomatch a
  dependence := actual_nonconstant


def fullRegistration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.result)
    (type_of% (realize signature (fun _ n p => expected n p) (fun a => nomatch a))) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.result.__information_unit,
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ n p => expected n p) (fun a => nomatch a)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum,
    definition := none, coordinates := #[0], readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "arg", "arg"],
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

end Reg.D5.S3.Combinatorics.Graph.Walks.IdnaniCyclePatrolInfimum

