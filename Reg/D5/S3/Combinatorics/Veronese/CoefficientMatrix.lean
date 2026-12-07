import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Veronese.CoefficientMatrix

namespace Reg.D5.S3.Combinatorics.Veronese.CoefficientMatrix

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Veronese

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature where
  Params := ℕ × ℕ
  State _ := ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature := realize signature
  (fun _ p e => digitCoefficient p.1 p.2 e) (fun e => nomatch e)

private def zeroFamily : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b m : ℕ) (e : ℤ), 1 ≤ b →
    (0 < R.readout () (b, m) e ↔ 0 ≤ e ∧ e ≤ (m : ℤ) * ((b : ℤ) - 1))

private theorem zeroFamily_violates_support : ¬ arena.Law zeroFamily := by
  intro h
  have hz := (h 1 0 0 (by decide)).mpr (by simp)
  exact (Nat.lt_irrefl 0) hz

private theorem coefficient_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(1, 0), 0, -1, ?_⟩
  change digitCoefficient 1 0 0 ≠ digitCoefficient 1 0 (-1)
  have hpos := (digitCoefficient_pos_iff 1 0 0 (by decide)).mpr (by simp)
  have hzero : digitCoefficient 1 0 (-1) = 0 := by simp [digitCoefficient]
  rw [hzero]
  exact hpos.ne'

def supportEvidence : Registration arena (type_of% @digitCoefficient_pos_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨digitCoefficient_pos_iff, zeroFamily, zeroFamily_violates_support⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroFamily, fun j h => (h (Subsingleton.elim j i)).elim,
        rfl, zeroFamily_violates_support⟩
    · intro e
      exact nomatch e
  dependence := coefficient_dependence

def supportRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@digitCoefficient_pos_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Veronese.digitCoefficient_pos_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Veronese.CoefficientMatrix.supportEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨supportEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Veronese.CoefficientMatrix
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end

end Reg.D5.S3.Combinatorics.Veronese.CoefficientMatrix
