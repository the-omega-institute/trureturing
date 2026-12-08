import D5.S3.Arith.NumericalSemigroups.LiuFrobeniusQuotient
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The real floor-log value is the single observation in the quotient law. -/

namespace Reg.D5.S3.Arith.NumericalSemigroups.LiuFrobeniusQuotient

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Arith.NumericalSemigroups.LiuFrobeniusQuotient
open LeanInformationAudit

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ × ℕ × ℕ) (fun _ => ℤ)

noncomputable def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ => realFormula) (fun e => nomatch e)

private def erased : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def law (R : DependentFamily.Realization signature) : Prop :=
  ∀ (input : ℕ × ℕ × ℕ), 0 < input.1 → 0 < input.2.1 →
    input.1.Coprime input.2.1 → 0 < input.2.2 →
    let g := R.readout () () input
    g = formula input.1 input.2.1 input.2.2 ∧
      ((g = -1 ∧ ∀ n, n ∈ quotient input.1 input.2.1 input.2.2) ∨
        ∃ n : ℕ, g = (n : ℤ) ∧ IsGreatest {k | k ∉ quotient input.1 input.2.1 input.2.2} n)

def arena : DependentFamily.Arena where
  signature := signature
  Law := law

private theorem withGap : realFormula (2, 3, 1) = 1 :=
  (openProblem11 (2, 3, 1) (by decide) (by decide) (by decide) (by decide)).1.trans (by decide)

private theorem withoutGap : realFormula (2, 3, 2) = -1 :=
  (openProblem11 (2, 3, 2) (by decide) (by decide) (by decide) (by decide)).1.trans (by decide)

private theorem erased_fails : ¬ law erased := by
  intro h
  have he : (-1 : ℤ) = formula 2 3 1 :=
    (h (2, 3, 1) (by decide) (by decide) (by decide) (by decide)).1
  have hf : formula 2 3 1 = 1 := by decide
  rw [hf] at he
  omega

abbrev sourceScope := type_of% (@openProblem11)

noncomputable def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨openProblem11, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual erased erased_fails
  dependence := by
    intro role
    cases role
    refine ⟨(), (2, 3, 1), (2, 3, 2), ?_⟩
    change realFormula (2, 3, 1) ≠ realFormula (2, 3, 2)
    rw [withGap, withoutGap]
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@openProblem11) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.NumericalSemigroups.LiuFrobeniusQuotient.openProblem11.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.LiuFrobeniusQuotient.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ => realFormula) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.LiuFrobeniusQuotient
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.Arith.NumericalSemigroups.LiuFrobeniusQuotient
