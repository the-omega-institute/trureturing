import D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.StaggeredMassiveCubic

noncomputable section

private abbrev Momenta := Fin 3 → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Momenta (fun _ => Momenta) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ weight k => phase weight 0 k) (fun a => nomatch a)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private def massiveLaw (A : Realization signature) : Prop :=
  ∀ (weight : Momenta), (∀ i, 0 < weight i) → ∀ M : ℝ, 0 < M →
    M + (∑ i, weight i) < 1 → ∀ (p k : Momenta), (∃ i, Real.sin (k i / 2) ≠ 0) →
    (0 < phase weight M p ∧ phase weight M p < Real.pi) ∧
    (0 < phase weight M (fun i => k i - p i) ∧
      phase weight M (fun i => k i - p i) < Real.pi) ∧
    (0 < phase weight 0 k ∧ phase weight 0 k < Real.pi) ∧
    (∀ (s t u : ℝ) (n : ℤ), s ^ 2 = 1 → t ^ 2 = 1 → u ^ 2 = 1 →
      s * phase weight M p + t * phase weight M (fun i => k i - p i) +
        u * A.readout () weight k ≠ n * (2 * Real.pi))

private abbrev arena : Arena := ⟨signature, massiveLaw⟩

private def testWeight : Momenta := fun _ => 1 / 8

private def testP : Momenta := fun _ => Real.pi / 2

private def testK : Momenta := fun _ => Real.pi

private theorem testWeight_pos (i : Fin 3) : 0 < testWeight i := by
  norm_num [testWeight]

private theorem testStrict : (1 : ℝ) / 8 + (∑ i, testWeight i) < 1 := by
  norm_num [testWeight, Fin.sum_univ_three]

private theorem test_nonzero : ∃ i, Real.sin (testK i / 2) ≠ 0 := by
  exact ⟨0, by simp [testK, Real.sin_pi_div_two]⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hsame : (fun i => testK i - testP i) = testP := by
    funext i
    unfold testK testP
    ring
  have hh := (h testWeight testWeight_pos (1 / 8) (by norm_num) testStrict
    testP testK test_nonzero).2.2.2 1 (-1) 1 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num [erased, realize, hsame] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨testWeight, testK, (fun _ => 0), ?_⟩
  change phase testWeight 0 testK ≠ phase testWeight 0 (fun _ => 0)
  have hpos := (strict_equal_mass_staggered_nonresonance testWeight testWeight_pos
    (1 / 8) (by norm_num) testStrict testP testK test_nonzero).2.2.1.1
  have hzero : phase testWeight 0 (fun _ => 0) = 0 := by simp [phase, spatialWeight]
  rw [hzero]
  exact hpos.ne'

def source : Registration arena (type_of% @strict_equal_mass_staggered_nonresonance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨strict_equal_mass_staggered_nonresonance, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_equal_mass_staggered_nonresonance) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.StaggeredMassiveCubic.strict_equal_mass_staggered_nonresonance.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.StaggeredMassiveCubic.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ weight k => phase weight 0 k) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
