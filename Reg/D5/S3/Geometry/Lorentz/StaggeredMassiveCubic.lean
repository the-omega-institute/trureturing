import D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fintype.Card
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.StaggeredMassiveCubic

noncomputable section

universe v

private abbrev Inputs := Σ ι : Type v, Σ _ : Fintype ι, ι → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Inputs.{v} (fun p => p.1 → ℝ) (fun _ => ℝ)

private def actual : Realization signature.{v} :=
  realize signature (fun _ p k => @phase p.1 p.2.1 p.2.2 0 k) (fun a => nomatch a)

private def erased : Realization signature.{v} :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private def massiveLaw (A : Realization signature.{v}) : Prop :=
  ∀ (ι : Type v) [finite : Fintype ι] (weight : ι → ℝ), (∀ i, 0 ≤ weight i) → ∀ M : ℝ, 0 < M →
    M + (∑ i, weight i) < 1 → ∀ (p k : ι → ℝ), (∃ i, 0 < weight i ∧ Real.sin (k i / 2) ≠ 0) →
    (0 < phase weight M p ∧ phase weight M p < Real.pi) ∧
    (0 < phase weight M (fun i => k i - p i) ∧
      phase weight M (fun i => k i - p i) < Real.pi) ∧
    (0 < phase weight 0 k ∧ phase weight 0 k < Real.pi) ∧
    (∀ (s t u : ℝ) (n : ℤ), s ^ 2 = 1 → t ^ 2 = 1 → u ^ 2 = 1 →
      s * phase weight M p + t * phase weight M (fun i => k i - p i) +
        u * A.readout () ⟨ι, finite, weight⟩ k ≠ n * (2 * Real.pi))

private abbrev arena : Arena := ⟨signature.{v}, massiveLaw.{v}⟩

private abbrev TestAxes := ULift.{v} (Fin 3)

private def testWeight : TestAxes.{v} → ℝ := fun _ => 1 / 8

private def testP : TestAxes.{v} → ℝ := fun _ => Real.pi / 2

private def testK : TestAxes.{v} → ℝ := fun _ => Real.pi

private theorem testWeight_pos (i : TestAxes.{v}) : 0 < testWeight i := by
  norm_num [testWeight]

private theorem testStrict : (1 : ℝ) / 8 + (∑ i, testWeight i) < 1 := by
  norm_num [testWeight, Finset.sum_const, Fintype.card_ulift]

private theorem test_nonzero :
    ∃ i : TestAxes.{v}, 0 < testWeight i ∧ Real.sin (testK i / 2) ≠ 0 := by
  exact ⟨⟨0⟩, testWeight_pos _, by simp [testK, Real.sin_pi_div_two]⟩

private theorem erased_fails : ¬ arena.{v}.Law erased.{v} := by
  intro h
  have hsame : (fun i => testK i - testP i) = testP := by
    funext i
    unfold testK testP
    ring
  have hh := (h TestAxes.{v} testWeight (fun i => (testWeight_pos i).le) (1 / 8) (by norm_num) testStrict
    testP testK test_nonzero).2.2.2 1 (-1) 1 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num [erased, realize] at hh
  rw [hsame, add_neg_cancel] at hh
  exact hh rfl

private theorem dependence : ObservationalDependence signature.{v} actual.{v} := by
  intro _
  refine ⟨⟨TestAxes.{v}, inferInstance, testWeight⟩, testK, (fun _ => 0), ?_⟩
  change phase testWeight 0 testK ≠ phase testWeight 0 (fun _ => 0)
  have hpos := (strict_equal_mass_staggered_nonresonance TestAxes.{v} testWeight (fun i => (testWeight_pos i).le)
    (1 / 8) (by norm_num) testStrict testP testK test_nonzero).2.2.1.1
  have hzero : phase testWeight 0 (fun _ => 0) = 0 := by simp [phase, spatialWeight]
  rw [hzero]
  exact hpos.ne'

def source : Registration arena.{v} (type_of% @strict_equal_mass_staggered_nonresonance.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@strict_equal_mass_staggered_nonresonance, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_equal_mass_staggered_nonresonance.{v}) (Realization signature.{v}) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.StaggeredMassiveCubic.strict_equal_mass_staggered_nonresonance.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.StaggeredMassiveCubic.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{v}⟩
  objectArena := .source ⟨arena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{v} ⟨source.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p k => @phase p.1 p.2.1 p.2.2 0 k) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
