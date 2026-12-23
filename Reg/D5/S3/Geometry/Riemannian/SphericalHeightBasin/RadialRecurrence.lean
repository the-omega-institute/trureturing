import D5.S3.Geometry.Riemannian.SphericalHeightBasin
import D5.S3.Geometry.Riemannian.SphericalHeightRetraction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Source-bound readouts for radial iteration and the meridian tail. -/

open Real Set LeanInformationAudit
open scoped InnerProductSpace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightBasin

noncomputable section

namespace Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin

open _root_.D5.S3.Geometry.Riemannian.SphericalHeightRetraction

universe u

namespace TestDirections

abbrev TestSpace := EuclideanSpace ℝ (ULift.{u} (Fin 2))

def north : TestSpace.{u} := EuclideanSpace.single ⟨0⟩ 1

theorem north_unit : ‖north.{u}‖ = 1 := by
  rw [north, EuclideanSpace.single, PiLp.norm_single, norm_one]

end TestDirections

open TestDirections (TestSpace north north_unit)

theorem exists_test_directions :
    ∃ p v : TestSpace.{u}, ‖p‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪p, v⟫_ℝ = 0 := by
  let v : TestSpace.{u} := EuclideanSpace.single ⟨1⟩ 1
  refine ⟨north, v, north_unit, ?_, ?_⟩
  · rw [show v = EuclideanSpace.single ⟨1⟩ 1 from rfl,
      EuclideanSpace.single, PiLp.norm_single, norm_one]
  · simp [north, v, EuclideanSpace.inner_single_left]

-- Both recurrence laws observe the whole scalar update at a fixed step size.
namespace RadialReadout

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ η r => radialStep η r) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change radialStep 0 0 ≠ radialStep 0 1
  norm_num [radialStep, turning]

end RadialReadout

namespace RadiusIterate

open RadialReadout

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p x : E},
    ‖p‖ = 1 → ‖x‖ = 1 → ∀ {η : ℝ}, 0 ≤ η → ∀ n : ℕ,
    radius p ((step p η)^[n] x) = (R.readout () η)^[n] (radius p x)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hf := (step_fixed_iff north_unit north_unit 0).2 (Or.inl rfl)
  have hh := h north_unit north_unit (η := 0) (by norm_num) 1
  change radius north.{u} (step north 0 north) = 0 at hh
  rw [hf] at hh
  have : radius north.{u} north = π := by simp [radius, north_unit]
  exact pi_pos.ne' (this.symm.trans hh)

def source : Registration arena.{u} (type_of% @radius_iterate.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radius_iterate.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radius_iterate.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.radius_iterate.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.RadiusIterate.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η r => radialStep η r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RadiusIterate

namespace RadiusStep

open RadialReadout

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p x : E},
    ‖p‖ = 1 → ‖x‖ = 1 → ∀ {η : ℝ}, 0 ≤ η →
    radius p (step p η x) = R.readout () η (radius p x)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hf := (step_fixed_iff north_unit north_unit 0).2 (Or.inl rfl)
  have hh := h north_unit north_unit (η := 0) (by norm_num)
  change radius north.{u} (step north 0 north) = 0 at hh
  rw [hf] at hh
  have : radius north.{u} north = π := by simp [radius, north_unit]
  exact pi_pos.ne' (this.symm.trans hh)

def source : Registration arena.{u} (type_of% @radius_step.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radius_step.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radius_step.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.radius_step.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.RadiusStep.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η r => radialStep η r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RadiusStep

namespace TailMeridian

open RadialReadout

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p v : E},
    ‖p‖ = 1 → ‖v‖ = 1 → ⟪p, v⟫_ℝ = 0 → ∀ {η r : ℝ}, 1 < η → ∀ k n : ℕ,
    r ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k + 1)) →
    (step p η)^[k + n] (meridian p v r) =
      meridian p ((-1 : ℝ) ^ n • v) ((R.readout () η)^[k + n] r)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  obtain ⟨p, v, hp, hv, hpv⟩ := exists_test_directions.{u}
  have hη : (1 : ℝ) < 3 := by norm_num
  obtain ⟨r, hr⟩ := exists_between
    ((arrivalRadius_increases hη).1 (show (0 : ℕ) < 1 by decide))
  have he := h hp hv hpv hη 0 1 hr
  have ha := tail_meridian hp hv hpv hη 0 1 hr
  have hr' := (first_inner_entry hη 0 hr).2 1
  change radialStep 3 r ∈ Ioo 0 (reversalRadius 3) at hr'
  have hh := congrArg (fun y => ⟪p, y⟫_ℝ) (ha.symm.trans he)
  change ⟪p, meridian p ((-1 : ℝ) ^ (1 : ℕ) • v) (radialStep 3 r)⟫_ℝ =
    ⟪p, meridian p ((-1 : ℝ) ^ (1 : ℕ) • v) 0⟫_ℝ at hh
  have hcos : cos (radialStep 3 r) = 1 := by
    simpa [meridian, inner_add_right, real_inner_smul_right, hp, hpv] using hh
  have hlt := strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show radialStep 3 r ∈ Icc 0 π from
      ⟨hr'.1.le, hr'.2.le.trans (arccos_le_pi _)⟩) hr'.1
  rw [cos_zero, hcos] at hlt
  exact (lt_irrefl _) hlt

def source : Registration arena.{u} (type_of% @tail_meridian.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tail_meridian.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tail_meridian.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.tail_meridian.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.TailMeridian.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η r => radialStep η r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TailMeridian

end Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin
