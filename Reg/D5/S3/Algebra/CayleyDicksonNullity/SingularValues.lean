import D5.S3.Algebra.CayleyDicksonNullity.SingularValues
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the singular values of a two-term left multiplication. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.CayleyDicksonNullity.SingularValues

open _root_.D5.S3.Algebra.CayleyDicksonNullity.SingularValues
open _root_.D5.S3.Algebra.CayleyDicksonNullity.PairNullity
open _root_.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

namespace Levels

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℝ, ℝ)
    (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ p i => leftSingularValues p.1
    (p.2.2.2.1 • e (std ℝ) p.1 p.2.1 + p.2.2.2.2 • e (std ℝ) p.1 p.2.2.1) i) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {n a b : ℕ} (_ : a < 2 ^ n) (_ : b < 2 ^ n) (_ : a ≠ b) (α β : ℝ),
    2 * nu n a b ≤ 2 ^ n ∧
    (∀ i, i < nu n a b → r.readout () ⟨n, a, b, α, β⟩ i = |α| + |β|) ∧
    (∀ i, nu n a b ≤ i → i < 2 ^ n - nu n a b →
      leftSingularValues n (α • e (std ℝ) n a + β • e (std ℝ) n b) i = √(α ^ 2 + β ^ 2)) ∧
    (∀ i, 2 ^ n - nu n a b ≤ i → i < 2 ^ n →
      leftSingularValues n (α • e (std ℝ) n a + β • e (std ℝ) n b) i = |(|α| - |β|)|)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := (h (n := 4) (a := 1) (b := 10) (by decide) (by decide) (by decide) 0 0).2.1 0
      (by decide)
  change (-1 : ℝ) = _ at h0
  norm_num at h0

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨4, 1, 10, 1, 1⟩, 0, 15, ?_⟩
  obtain ⟨-, h1, -, h2⟩ := singularValues_two_term (n := 4) (a := 1) (b := 10) (by decide)
    (by decide) (by decide) 1 1
  intro h
  have h3 := ((h1 0 (by decide)).symm.trans h).trans (h2 15 (by decide) (by norm_num))
  norm_num at h3

def source : Registration arena (type_of% @singularValues_two_term) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@singularValues_two_term, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@singularValues_two_term) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.SingularValues.singularValues_two_term.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.SingularValues.Levels.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p i => leftSingularValues p.1
    (p.2.2.2.1 • e (std ℝ) p.1 p.2.1 + p.2.2.2.2 • e (std ℝ) p.1 p.2.2.1) i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.SingularValues
    definition := none
    coordinates := #[0, 1, 2, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn",
          "arg", "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Levels

end Reg.D5.S3.Algebra.CayleyDicksonNullity.SingularValues
