import D5.S3.Geometry.Riemannian.SphericalHeightBasin
import D5.S3.Geometry.Riemannian.SphericalHeightRetraction
import D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Source-bound radial recurrence readout of the supercritical orbit rate. -/

open Real Set Filter LeanInformationAudit
open scoped Topology InnerProductSpace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Riemannian
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightBasin
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightRetraction
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate

noncomputable section

namespace Reg.D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate

universe u

private theorem exists_positive_orbit :
    ∃ (p x : EuclideanSpace ℝ (ULift.{u} (Fin 2))), ‖p‖ = 1 ∧ ‖x‖ = 1 ∧ x ≠ p ∧
      (∀ k, radius p x ≠ arrivalRadius 3 k) ∧ 0 < radius p (step p 3 x) := by
  obtain ⟨p, v, hp, hv, hpv⟩ := SphericalHeightBasin.exists_test_directions.{u}
  let c := criticalHeight 3
  let x := c • p + √(1 - c ^ 2) • v
  let y := c • p - √(1 - c ^ 2) • v
  obtain ⟨hc, hc', hx, _, hpx, hpy, _, hxy, hyx⟩ :=
    critical_two_cycle hp hv hpv (η := 3) (by norm_num)
  change ‖x‖ = 1 at hx
  change ⟪p, x⟫_ℝ = c at hpx
  change ⟪p, y⟫_ℝ = c at hpy
  change step p 3 x = y at hxy
  change step p 3 y = x at hyx
  have hh : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hn : x ≠ p := by
    intro h
    rw [h, hh] at hpx
    linarith
  have hheight (n : ℕ) : ⟪p, (step p 3)^[n] x⟫_ℝ = c ∧
      ⟪p, (step p 3)^[n] y⟫_ℝ = c := by
    induction n with
    | zero => exact ⟨hpx, hpy⟩
    | succ n ih => simpa only [Function.iterate_succ_apply, hxy, hyx] using ⟨ih.2, ih.1⟩
  refine ⟨p, x, hp, hx, hn, ?_, ?_⟩
  · intro k hk
    have hs := ((first_south_iff hp hx hn (η := 3) (by norm_num) k).mpr hk).1
    have he := (hheight k).1
    rw [hs, inner_neg_right, hh] at he
    linarith
  · rw [hxy, radius, hpy]
    apply arccos_pos.mpr
    linarith

namespace OrbitRate

open _root_.Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.RadialReadout

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p x : E},
    ‖p‖ = 1 → ‖x‖ = 1 → x ≠ p → ∀ {η : ℝ}, 2 < η →
    (∀ k, radius p x ≠ arrivalRadius η k) →
    let X := fun n : ℕ => (step p η)^[n] x
    let a := fun n : ℕ => radius p (X n)
    let q := criticalRadius η
    let e := fun n : ℕ => a n - q
    let s := fun t : ℝ => (1 + √(1 + 2 * t ^ 2)) / 2
    let m := fun t : ℝ => s t / (s t - 1) ^ 2 - 1
    let η₀ : ℝ := √(4 + 2 * √5)
    let φ : ℝ := (1 + √5) / 2
    let K := √φ * (1 + 1 / (2 * φ ^ 2))
    (∀ n, a n = (R.readout () η)^[n] (radius p x)) ∧
    (-1 < m η ∧ m η < 1) ∧ StrictAntiOn m (Ioi 2) ∧
    2 < η₀ ∧ (m η = 0 ↔ η = η₀) ∧
    ((∃ N, X (N + 1) ≠ X N ∧ X (N + 2) = X N ∧ ∀ n, a (N + n) = q) ∨
     ((∀ n, a n ≠ q) ∧ Tendsto a atTop (𝓝 q) ∧
      Tendsto (fun n => e (n + 1) / e n) atTop (𝓝 (m η)) ∧
      (η = η₀ → 0 < K ∧ Tendsto (fun n => e (n + 1) / e n ^ 2) atTop (𝓝 (-K))) ∧
      ∃ (k : ℕ) (u : E), ‖u‖ = 1 ∧ ⟪p, u⟫_ℝ = 0 ∧
        x = meridian p u (radius p x) ∧
        radius p x ∈ Ioo (arrivalRadius η k) (arrivalRadius η (k + 1)) ∧
        ∀ j : Fin 2,
          let v := (-1 : ℝ) ^ (k + (j : ℕ)) • u
          let b := fun n : ℕ => ‖X (2 * n + (j : ℕ)) - meridian p v q‖
          (η ≠ η₀ → 0 < m η ^ 2 ∧ m η ^ 2 < 1 ∧
            Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 (m η ^ 2))) ∧
          (η = η₀ → 0 < K ^ 3 ∧
            Tendsto (fun n => b (n + 1) / b n ^ 4) atTop (𝓝 (K ^ 3)))))

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  obtain ⟨p, x, hp, hx, hn, hpre, hpos⟩ :=
    exists_positive_orbit.{u}
  have hh := (h hp hx hn (η := 3) (by norm_num) hpre).1 1
  change radius p (step p 3 x) = 0 at hh
  exact hpos.ne' hh

def source : Registration arena.{u} (type_of% @supercritical_orbit_rate.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@supercritical_orbit_rate.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@supercritical_orbit_rate.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate.supercritical_orbit_rate.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate.OrbitRate.source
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
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate
    definition := none
    coordinates := #[8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrbitRate

end Reg.D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate
