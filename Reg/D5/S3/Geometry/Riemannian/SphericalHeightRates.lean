import D5.S3.Geometry.Riemannian.SphericalHeightRates
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The norm-error readout in the south-pole rate law. -/

open Real Set Filter LeanInformationAudit
open scoped InnerProductSpace Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightRetraction
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightBasin
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightRates

namespace Reg.D5.S3.Geometry.Riemannian.SphericalHeightRates

noncomputable section

universe u

private abbrev Parameters :=
  Σ E : Type u, Σ _ : NormedAddCommGroup E, E

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun q => q.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ q y =>
    letI : NormedAddCommGroup q.1 := q.2.1
    ‖(show q.1 from y) + q.2.2‖) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {E : Type u} [g : NormedAddCommGroup E] [_i : InnerProductSpace ℝ E] {p x : E},
    ‖p‖ = 1 → ‖x‖ = 1 → x ≠ p → ∀ {η : ℝ}, 0 < η → η ≤ 2 →
    let e := R.readout () ⟨E, g, p⟩
    let orbit := fun n : ℕ => (step p η)^[n] x
    (∀ k, orbit k = -p → ∀ m, orbit (m + k) = -p) ∧
      ((∀ n, orbit n ≠ -p) →
        Tendsto (fun n => e (orbit (n + 1)) / e (orbit n)) atTop (𝓝 |1 - η|) ∧
        (η = 1 → Tendsto (fun n => e (orbit (n + 1)) / e (orbit n) ^ 3) atTop (𝓝 (1 / 2))) ∧
        (η = 2 → Tendsto (fun n : ℕ => (n : ℝ) * e (orbit n) ^ 2) atTop (𝓝 (1 / 6))))

private abbrev TestSpace := EuclideanSpace ℝ (ULift.{u} (Fin 2))

private def north : TestSpace.{u} := EuclideanSpace.single ⟨0⟩ 1

private theorem north_unit : ‖north.{u}‖ = 1 := by
  rw [north, EuclideanSpace.single, PiLp.norm_single, norm_one]

-- The midpoint of the first two arrival radii lies in an open gap.
private theorem nonlanding_at_two :
    ∃ x : TestSpace.{u}, ‖x‖ = 1 ∧ x ≠ north ∧ ∀ n, (step north 2)^[n] x ≠ -north := by
  let p : TestSpace.{u} := north
  let v : TestSpace.{u} := EuclideanSpace.single ⟨1⟩ 1
  have hp : ‖p‖ = 1 := north_unit
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hpv : ⟪p, v⟫_ℝ = 0 := by
    simp [p, v, north, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have hvp : ⟪v, p⟫_ℝ = 0 := (real_inner_comm p v).trans hpv
  let r := arrivalRadius 2 1 / 2
  let x := meridian p v r
  have hmono := (arrivalRadius_increases (by norm_num : (1 : ℝ) < 2)).1
  have h1 : 0 < arrivalRadius 2 1 := by simpa only [arrivalRadius] using hmono (Nat.zero_lt_succ 0)
  have hπ : arrivalRadius 2 1 ≤ π := by
    exact ge_of_tendsto (arrivalRadius_increases (by norm_num : (1 : ℝ) < 2)).2
      (eventually_atTop.2 ⟨1, fun _ hn => hmono.monotone hn⟩)
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < arrivalRadius 2 1 := by dsimp [r]; linarith
  have hrπ : r < π := hr1.trans_le hπ
  have hx : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [x, meridian, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        hp, hv, mul_one, sq_abs]
      simp only [hpv, hvp, mul_zero, add_zero, zero_add, neg_sq]
      nlinarith [sin_sq_add_cos_sq r]
    nlinarith [norm_nonneg x]
  have hr : radius p x = r := by
    simp [x, radius, meridian, inner_add_right, real_inner_smul_right, hp, hpv,
      arccos_cos hr0.le hrπ.le]
  have hn : x ≠ p := by
    intro he
    rw [he] at hr
    have hnp : radius p p = π := by simp [radius, hp]
    exact hrπ.ne (hr.symm.trans hnp)
  refine ⟨x, hx, hn, ?_⟩
  by_contra! h
  obtain ⟨k, hk, hbefore⟩ := Nat.findX h
  have he := (first_south_iff hp hx hn (by norm_num : (1 : ℝ) < 2) k).1
    ⟨hk, fun n hn => hbefore n hn⟩
  rw [hr] at he
  cases k with
  | zero => exact hr0.ne' (he.trans (by rfl))
  | succ k =>
    exact (not_le_of_gt hr1) (he ▸ hmono.monotone (Nat.succ_le_succ (Nat.zero_le k)))

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  obtain ⟨x, hx, hn, hnever⟩ := nonlanding_at_two.{u}
  have ht := ((h north_unit hx hn (η := 2) (by norm_num) le_rfl).2 hnever).2.2 rfl
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop (𝓝 (1 / 6)) := by
    simpa [erased, realize] using ht
  exact not_tendsto_atTop_of_tendsto_nhds hcast tendsto_natCast_atTop_atTop

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨TestSpace.{u}, inferInstance, north⟩, -north, 0, ?_⟩
  change ‖-north.{u} + north‖ ≠ ‖(0 : TestSpace.{u}) + north‖
  simp [north_unit]

def source : Registration arena.{u} (type_of% @south_convergence_rates.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@south_convergence_rates.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@south_convergence_rates.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightRates.south_convergence_rates.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightRates.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ q y =>
      letI : NormedAddCommGroup q.1 := q.2.1
      ‖(show q.1 from y) + q.2.2‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightRates
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Riemannian.SphericalHeightRates
