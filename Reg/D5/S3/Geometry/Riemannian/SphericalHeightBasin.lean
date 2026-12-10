import D5.S3.Geometry.Riemannian.SphericalHeightBasin
import D5.S3.Geometry.Riemannian.SphericalHeightRetraction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Source-bound readouts of the spherical height basin theorems. -/

open Real Set Filter LeanInformationAudit
open scoped Topology
open scoped InnerProductSpace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightBasin

noncomputable section

namespace Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin

open _root_.D5.S3.Geometry.Riemannian.SphericalHeightRetraction

namespace RadialDescent

private abbrev signature : Signature.{0,0,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ η r => radialStep η r) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ r => r) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {η r : ℝ}, 0 < η → η ≤ 2 → r ∈ Ioo 0 π → R.readout () η r < r

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hh := h (η := 1) (r := π/2) (by norm_num) (by norm_num)
    ⟨by positivity, by linarith [pi_pos]⟩
  exact (lt_irrefl _) hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change radialStep 0 0 ≠ radialStep 0 1
  norm_num [radialStep, turning]

def source : Registration arena (type_of% @radialStep_lt_self) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radialStep_lt_self, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radialStep_lt_self) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.radialStep_lt_self.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.RadialDescent.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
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
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RadialDescent

namespace OuterBranch

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ η r => outerStep η r) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {η : ℝ}, 1 < η →
    StrictMonoOn (outerStep η) (Icc (reversalRadius η) π) ∧
      BijOn (R.readout () η) (Icc (reversalRadius η) π) (Icc 0 π)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨r, _, hr⟩ := (h (η := 2) (by norm_num)).2.2.2
    (show π ∈ Icc (0 : ℝ) π from ⟨pi_pos.le, le_rfl⟩)
  change (0 : ℝ) = π at hr
  exact pi_pos.ne hr

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change outerStep 0 0 ≠ outerStep 0 1
  norm_num [outerStep, turning]

def source : Registration arena (type_of% @outerStep_bijective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outerStep_bijective, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outerStep_bijective) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.outerStep_bijective.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.OuterBranch.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η r => outerStep η r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OuterBranch

namespace ArrivalLatitudes

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ η k => arrivalRadius η k) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {η : ℝ}, 1 < η →
    StrictMono (R.readout () η) ∧ Tendsto (arrivalRadius η) atTop (𝓝 π)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (lt_irrefl (0 : ℝ)) ((h (η := 2) (by norm_num)).1 (show (0 : ℕ) < 1 by decide))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨2, 0, 1, ((arrivalRadius_increases (η := 2) (by norm_num)).1 (by decide)).ne⟩

def source : Registration arena (type_of% @arrivalRadius_increases) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@arrivalRadius_increases, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@arrivalRadius_increases) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.arrivalRadius_increases.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.ArrivalLatitudes.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η r => arrivalRadius η r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ArrivalLatitudes

namespace InnerEntry

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ η r => radialStep η r) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {η r : ℝ}, 1 < η → ∀ k : ℕ,
    r ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1)) →
    (∀ n < k, reversalRadius η < (radialStep η)^[n] r) ∧
      (∀ n, (R.readout () η)^[k+n] r ∈ Ioo 0 (reversalRadius η))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hη : (1 : ℝ) < 2 := by norm_num
  obtain ⟨r, hr⟩ := exists_between ((arrivalRadius_increases hη).1 (show (0 : ℕ) < 1 by decide))
  have hzero := (h hη 0 hr).2 1
  change (0 : ℝ) ∈ Ioo 0 (reversalRadius 2) at hzero
  exact (lt_irrefl 0) hzero.1

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change radialStep 0 0 ≠ radialStep 0 1
  norm_num [radialStep, turning]

def source : Registration arena (type_of% @first_inner_entry) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@first_inner_entry, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@first_inner_entry) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.first_inner_entry.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.InnerEntry.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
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
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InnerEntry

universe u

private abbrev TestSpace := EuclideanSpace ℝ (ULift.{u} (Fin 2))

private def north : TestSpace.{u} := EuclideanSpace.single ⟨0⟩ 1

private theorem north_unit : ‖north.{u}‖ = 1 := by
  rw [north, EuclideanSpace.single, PiLp.norm_single, norm_one]

private theorem south_ne_north : -north.{u} ≠ north := by
  intro h
  have he := congrArg (fun v : TestSpace.{u} => v ⟨0⟩) h
  norm_num [north, PiLp.single_apply] at he

private theorem south_radius : radius north.{u} (-north) = 0 := by
  simp [radius, inner_neg_right, north_unit]


namespace MeridianTurn

private abbrev signature : Signature := _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ η r => turning η r) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => π) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p v : E},
    ‖p‖ = 1 → ‖v‖ = 1 → ⟪p, v⟫_ℝ = 0 → ∀ η r : ℝ,
      step p η (meridian p v r) = meridian p v (r - R.readout () η r)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  let v : TestSpace.{u} := EuclideanSpace.single ⟨1⟩ 1
  have hv : ‖v‖ = 1 := by
    change ‖EuclideanSpace.single (⟨1⟩ : ULift.{u} (Fin 2)) (1 : ℝ)‖ = 1
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hpv : ⟪north.{u}, v⟫_ℝ = 0 := by
    simp [north, v, EuclideanSpace.inner_single_left]
  have he := h north_unit hv hpv 0 0
  change step north 0 (meridian north v 0) = meridian north v (0 - π) at he
  have hfix := (step_fixed_iff (x := -north.{u}) north_unit (by simpa using north_unit) 0).2
    (Or.inl rfl)
  have h₀ : meridian north v 0 = -north := by simp [meridian]
  have hπ : meridian north v (0 - π) = north := by simp [meridian]
  rw [h₀, hπ, hfix] at he
  exact south_ne_north he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, π / 2, ?_⟩
  change turning 1 0 ≠ turning 1 (π / 2)
  simp only [turning, sin_zero, mul_zero, arctan_zero, sin_pi_div_two, one_mul, arctan_one]
  exact (div_pos pi_pos (by norm_num : (0 : ℝ) < 4)).ne

def source : Registration arena.{u} (type_of% @step_meridian.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@step_meridian.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@step_meridian.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.step_meridian.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.MeridianTurn.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η r => turning η r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MeridianTurn


namespace SouthLimit

private abbrev Parameters :=
  Σ E : Type u, Σ g : NormedAddCommGroup E, Σ _ : @InnerProductSpace ℝ E _ g.toSeminormedAddCommGroup, Σ _ : E, ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun q => q.1) (fun q => q.1)

private def actual : Realization signature.{u} :=
  realize signature (fun _ q x => @step q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 x) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ q _ => q.2.2.2.1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {E : Type u} [g : NormedAddCommGroup E] [i : InnerProductSpace ℝ E] {p x : E},
    ‖p‖ = 1 → ‖x‖ = 1 → x ≠ p → ∀ {η : ℝ}, 0 < η → η ≤ 2 →
      Tendsto (fun n : ℕ => (R.readout () ⟨E, g, i, p, η⟩)^[n] x) atTop (𝓝 (-p))

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hh := h north_unit (by simpa using north_unit) south_ne_north
    (η := 1) (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ => (fun _ : TestSpace.{u} => north)^[n] (-north))
      atTop (𝓝 north) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => by
      cases n with
      | zero => omega
      | succ n => simp [Function.iterate_succ_apply']⟩)
  exact south_ne_north (tendsto_nhds_unique hh ht)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨TestSpace.{u}, inferInstance, inferInstance, north, 1⟩, -north, north, ?_⟩
  have hx : ‖-north.{u}‖ = 1 := by simpa using north_unit
  change step north 1 (-north : TestSpace.{u}) ≠ step north 1 north
  rw [(step_fixed_iff north_unit hx 1).2 (Or.inr (Or.inr rfl)),
    (step_fixed_iff north_unit north_unit 1).2 (Or.inr (Or.inl rfl))]
  exact south_ne_north

def source : Registration arena.{u} (type_of% @tendsto_south.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tendsto_south.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tendsto_south.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.tendsto_south.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.SouthLimit.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ q x => @step q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[0, 3, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SouthLimit


namespace SouthArrival

private abbrev signature : Signature := _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ η k => arrivalRadius η k) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p x : E},
    ‖p‖ = 1 → ‖x‖ = 1 → x ≠ p → ∀ {η : ℝ}, 1 < η → ∀ k : ℕ,
      ((step p η)^[k] x = -p ∧ ∀ n < k, (step p η)^[n] x ≠ -p) ↔
        radius p x = R.readout () η k

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hh := (h north_unit (by simpa using north_unit) south_ne_north
    (η := 2) (by norm_num) 0).1 ⟨rfl, by simp⟩
  change radius north.{u} (-north) = -1 at hh
  norm_num [south_radius] at hh

def source : Registration arena.{u} (type_of% @first_south_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@first_south_iff.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨2, 0, 1, ((arrivalRadius_increases (η := 2) (by norm_num)).1 (by decide)).ne⟩

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@first_south_iff.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.first_south_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.SouthArrival.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η k => arrivalRadius η k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SouthArrival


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

theorem exists_test_directions :
    ∃ p v : TestSpace.{u}, ‖p‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪p, v⟫_ℝ = 0 := by
  let v : TestSpace.{u} := EuclideanSpace.single ⟨1⟩ 1
  refine ⟨north, v, north_unit, ?_, ?_⟩
  · rw [show v = EuclideanSpace.single ⟨1⟩ 1 from rfl,
      EuclideanSpace.single, PiLp.norm_single, norm_one]
  · simp [north, v, EuclideanSpace.inner_single_left]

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

namespace Supercritical

private abbrev signature : Signature := _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ η k => arrivalRadius η k) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p x : E},
    ‖p‖ = 1 → ‖x‖ = 1 → x ≠ p → ∀ {η : ℝ}, 2 < η →
    (∃ k : ℕ, radius p x = R.readout () η k ∧
      (step p η)^[k] x = -p ∧ ∀ n < k, (step p η)^[n] x ≠ -p) ∨
    (∃ (k : ℕ) (v : E), ‖v‖ = 1 ∧ ⟪p, v⟫_ℝ = 0 ∧
      x = meridian p v (radius p x) ∧
      radius p x ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k+1)) ∧
      (∀ n < k, reversalRadius η < radius p ((step p η)^[n] x)) ∧
      (∀ n, radius p ((step p η)^[k+n] x) ∈ Ioo 0 (reversalRadius η)) ∧
      Tendsto (fun n : ℕ => radius p ((step p η)^[n] x)) atTop (𝓝 (criticalRadius η)) ∧
      let c := criticalHeight η
      let w := ((-1 : ℝ)^k * √(1-c^2)) • v
      Tendsto (fun n : ℕ => (step p η)^[2*n] x) atTop (𝓝 (c • p + w)) ∧
        Tendsto (fun n : ℕ => (step p η)^[2*n+1] x) atTop (𝓝 (c • p - w)))

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  rcases h north_unit (by simpa using north_unit) south_ne_north
    (η := 3) (by norm_num) with ⟨k, hk, _⟩ | ⟨k, v, _, _, _, hk, _⟩
  · change radius north.{u} (-north) = -1 at hk
    norm_num [south_radius] at hk
  · have hle := (arrivalRadius_increases (η := 3) (by norm_num)).1.monotone
      (Nat.zero_le k)
    change 0 ≤ arrivalRadius 3 k at hle
    rw [south_radius] at hk
    exact (not_lt_of_ge hle) hk.1

def source : Registration arena.{u} (type_of% @supercritical_basin.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@supercritical_basin.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨2, 0, 1, ((arrivalRadius_increases (η := 2) (by norm_num)).1 (by decide)).ne⟩

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@supercritical_basin.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.supercritical_basin.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.Supercritical.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η k => arrivalRadius η k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Supercritical


namespace OrbitUnit
private abbrev signature := SouthLimit.signature.{u}
private def actual : Realization signature := SouthLimit.actual
private def erased : Realization signature :=
  realize signature (fun _ q _ => letI := q.2.1; (0 : q.1)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [g : NormedAddCommGroup E] [i : InnerProductSpace ℝ E] {p x : E},
    ‖x‖ = 1 → ∀ η : ℝ, ∀ n : ℕ, ‖(R.readout () ⟨E, g, i, p, η⟩)^[n] x‖ = 1
private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hh := h (p := north.{u}) north_unit 1 1
  change ‖(0 : TestSpace.{u})‖ = 1 at hh
  simp at hh

def source : Registration arena.{u} (type_of% @orbit_unit.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orbit_unit.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := SouthLimit.dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orbit_unit.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.orbit_unit.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.OrbitUnit.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ q x => @step q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[0, 3, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end OrbitUnit

namespace MeridianUnit
private abbrev Parameters :=
  Σ E : Type u, Σ g : NormedAddCommGroup E, Σ _ : @InnerProductSpace ℝ E _ g.toSeminormedAddCommGroup, Σ _ : E, E
private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun _ => ℝ) (fun q => q.1)
private def actual : Realization signature.{u} :=
  realize signature (fun _ q r => @meridian q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 r) (fun e => nomatch e)
private def erased : Realization signature.{u} :=
  realize signature (fun _ q _ => @meridian q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0) (fun e => nomatch e)
private def east : TestSpace.{u} := EuclideanSpace.single ⟨1⟩ 1
private theorem east_unit : ‖east.{u}‖ = 1 := by
  rw [east, EuclideanSpace.single, PiLp.norm_single, norm_one]
private theorem north_east : ⟪north.{u}, east⟫_ℝ = 0 := by
  simp [north, east, EuclideanSpace.inner_single_left]
private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨TestSpace.{u}, inferInstance, inferInstance, north, east⟩, 0, π, ?_⟩
  change meridian north east 0 ≠ meridian north east π
  simpa [meridian] using south_ne_north.{u}
private def zeroReadout : Realization signature.{u} :=
  realize signature (fun _ q _ => letI := q.2.1; (0 : q.1)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {E : Type u} [g : NormedAddCommGroup E] [i : InnerProductSpace ℝ E] {p v : E},
    ‖p‖ = 1 → ‖v‖ = 1 → ⟪p, v⟫_ℝ = 0 → ∀ r : ℝ, ‖R.readout () ⟨E, g, i, p, v⟩ r‖ = 1
private theorem erased_fails : ¬ arena.{u}.Law zeroReadout := by
  intro h
  have hh := h north_unit east_unit north_east 0
  change ‖(0 : TestSpace.{u})‖ = 1 at hh
  simp at hh

def source : Registration arena.{u} (type_of% @meridian_unit.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@meridian_unit.{u}, zeroReadout, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zeroReadout erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@meridian_unit.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.meridian_unit.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.MeridianUnit.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ q r => @meridian q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end MeridianUnit

namespace MeridianRadius
private abbrev signature := MeridianUnit.signature.{u}
private def actual : Realization signature := MeridianUnit.actual
private def erased : Realization signature := MeridianUnit.erased
private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {E : Type u} [g : NormedAddCommGroup E] [i : InnerProductSpace ℝ E] {p v : E},
    ‖p‖ = 1 → ⟪p, v⟫_ℝ = 0 → ∀ {r : ℝ}, r ∈ Icc 0 π → radius p (R.readout () ⟨E, g, i, p, v⟩ r) = r
private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hh := h north_unit MeridianUnit.north_east (r := π) ⟨pi_pos.le, le_rfl⟩
  change radius north (meridian north MeridianUnit.east 0) = π at hh
  rw [radius_meridian north_unit MeridianUnit.north_east ⟨le_rfl, pi_pos.le⟩] at hh
  exact pi_pos.ne' hh.symm

def source : Registration arena.{u} (type_of% @radius_meridian.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radius_meridian.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := MeridianUnit.dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radius_meridian.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.radius_meridian.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.MeridianRadius.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ q r => @meridian q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end MeridianRadius

namespace CriticalRadiusData

private abbrev arena : Arena where
  signature := MeridianTurn.signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p v : E},
    ‖p‖ = 1 → ‖v‖ = 1 → ⟪p, v⟫_ℝ = 0 → ∀ {η : ℝ}, 2 < η →
    0 < criticalRadius η ∧ 2 * criticalRadius η < reversalRadius η ∧
      R.readout () η (criticalRadius η) = 2 * criticalRadius η

private theorem erased_fails : ¬ arena.{u}.Law MeridianTurn.erased := by
  intro h
  obtain ⟨p, v, hp, hv, hpv⟩ := exists_test_directions.{u}
  obtain ⟨_, hbound, hturn⟩ := h hp hv hpv (η := 3) (by norm_num)
  change π = 2 * criticalRadius 3 at hturn
  rw [← hturn] at hbound
  exact (not_lt_of_ge (arccos_le_pi _)) hbound

private theorem dependence : ObservationalDependence MeridianTurn.signature MeridianTurn.actual := by
  intro _
  obtain ⟨p, v, hp, hv, hpv⟩ := exists_test_directions.{0}
  obtain ⟨hq, _, hturn⟩ := criticalRadius_data hp hv hpv (η := 3) (by norm_num)
  refine ⟨3, 0, criticalRadius 3, ?_⟩
  change turning 3 0 ≠ turning 3 (criticalRadius 3)
  rw [hturn]
  simpa only [turning, sin_zero, mul_zero, arctan_zero] using
    (mul_pos (by norm_num : (0 : ℝ) < 2) hq).ne

def source : Registration arena.{u} (type_of% @criticalRadius_data.{u}) where
  actual := MeridianTurn.actual
  bridge := Iff.rfl
  variation := ⟨@criticalRadius_data.{u}, MeridianTurn.erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MeridianTurn.actual MeridianTurn.erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@criticalRadius_data.{u}) (Realization MeridianTurn.signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.criticalRadius_data.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.CriticalRadiusData.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MeridianTurn.signature (fun _ η r => turning η r) (fun e => nomatch e))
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
        "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CriticalRadiusData

end Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin
