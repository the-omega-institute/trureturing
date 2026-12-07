import D5.S3.Geometry.Lorentz.StaggeredUnequalMassBranch
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.StaggeredMassiveCubic
open _root_.D5.S3.Geometry.Lorentz.StaggeredUnequalMassBranch
open LeanInformationAudit Set
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.StaggeredUnequalMassBranch

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Fin 3 → ℝ) (fun _ => Fin 3 → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ weight k => phase weight 0 k) (fun a => nomatch a)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private def branchLaw (R : Realization signature) : Prop :=
  ∀ (weight : Fin 3 → ℝ)
    (_hx : 0 < weight 0) (_hy : 0 < weight 1) (_hz : 0 ≤ weight 2) (_hcfl : (∑ i, weight i) < 1)
    (mLight mHeavy transverse : ℝ) (_hL : 0 < mLight) (_hH : mLight < mHeavy) (_hP : 0 < transverse),
    let A := mLight^2 + transverse^2
    let B := mHeavy^2 + transverse^2
    let u := (B - A)^2 / (4 * B)
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) ε,
      s * mHeavy^2 + (∑ i, weight i) < 1 ∧
      let resonates := fun U : ℝ =>
        let p : Fin 3 → ℝ := ![0, meshAngle (weight 1) (s * transverse^2), 0]
        let k : Fin 3 → ℝ := ![meshAngle (weight 0) (s * U), 0, 0]
        phase weight (s * mHeavy^2) p =
          phase weight (s * mLight^2) (fun i => k i - p i) + R.readout () weight k
      ∃ U : ℝ, U ∈ Ioo u (2 * u) ∧ 0 < U - u ∧ U - u ≤ 2 * s * u * (2 * u + A) ∧
        resonates U ∧ ∀ V ∈ Ioo u (2 * u), resonates V → V = U

private abbrev arena : Arena := ⟨signature, branchLaw⟩

private def testWeight : Fin 3 → ℝ := fun _ => 1 / 8

private theorem test_mesh_symbol (x : ℝ) (hx : 0 ≤ x) (hmax : x ≤ 1 / 8) :
    (1 / 8 : ℝ) * Real.sin (meshAngle (1 / 8) x / 2)^2 = x := by
  have hr : 0 ≤ x / (1 / 8 : ℝ) := by positivity
  have hs : Real.sqrt (x / (1 / 8 : ℝ)) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have harg : meshAngle (1 / 8) x / 2 = Real.arcsin (Real.sqrt (x / (1 / 8))) := by
    unfold meshAngle
    ring
  rw [harg, Real.sin_arcsin (by linarith [Real.sqrt_nonneg (x / (1 / 8 : ℝ))]) hs, Real.sq_sqrt hr]
  ring

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hh := h testWeight (by norm_num [testWeight]) (by norm_num [testWeight])
    (by norm_num [testWeight]) (by norm_num [testWeight, Fin.sum_univ_three]) 1 2 1
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hh
  obtain ⟨ε, hε, hbranch⟩ := hh
  let s := min (ε / 2) (1 / 16)
  have hs : 0 < s := lt_min (by linarith) (by norm_num)
  have hsε : s < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsSmall : s ≤ 1 / 16 := min_le_right _ _
  obtain ⟨_, U, hU, _, _, hphase, _⟩ := hbranch s ⟨hs, hsε⟩
  have hUlo : 0 < U := by
    have hb := hU.1
    norm_num at hb
    linarith
  have hUhi : U < 1 := by
    have hb := hU.2
    norm_num at hb
    linarith
  have hsU : 0 ≤ s * U := mul_nonneg hs.le hUlo.le
  have hsU' : s * U ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left hUhi.le hs.le
    linarith
  have hp := test_mesh_symbol s hs.le (by linarith)
  have hk := test_mesh_symbol (s * U) hsU hsU'
  let p : Fin 3 → ℝ := ![0, meshAngle (1 / 8) s, 0]
  let k : Fin 3 → ℝ := ![meshAngle (1 / 8) (s * U), 0, 0]
  have hP : spatialWeight testWeight p = s := by
    simpa [spatialWeight, testWeight, p, Fin.sum_univ_three] using hp
  have hQ : spatialWeight testWeight (fun i => k i - p i) = s * U + s := by
    simpa [spatialWeight, testWeight, p, k, Fin.sum_univ_three, neg_div, Real.sin_neg] using
      congrArg₂ (· + ·) hk hp
  have hres : phase testWeight (s * 4) p =
      phase testWeight s (fun i => k i - p i) := by
    simpa [erased, realize, p, k, testWeight, show (2 : ℝ)^2 = 4 by norm_num] using hphase
  rw [phase, phase, hP, hQ] at hres
  have hrad : s + (s * U + s) < s * 4 + s := by
    have h := mul_lt_mul_of_pos_left hUhi hs
    linarith only [h, hs]
  have hroot := Real.sqrt_lt_sqrt (by positivity : 0 ≤ s + (s * U + s)) hrad
  have hangle := Real.arcsin_lt_arcsin
    (by linarith [Real.sqrt_nonneg (s + (s * U + s))]) hroot
    ((Real.sqrt_le_left (by norm_num)).mpr (by linarith))
  linarith only [hangle, hres]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨testWeight, ![Real.pi, 0, 0], (fun _ => 0), ?_⟩
  change phase testWeight 0 ![Real.pi, 0, 0] ≠ phase testWeight 0 (fun _ => 0)
  have hzero : phase testWeight 0 (fun _ => 0) = 0 := by simp [phase, spatialWeight]
  have hnonzero : phase testWeight 0 ![Real.pi, 0, 0] > 0 := by
    simp [phase, spatialWeight, Fin.sum_univ_three, testWeight]
  simpa only [hzero] using hnonzero.ne'

def source : Registration arena (type_of% @strict_unequal_mass_staggered_small_branch) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@strict_unequal_mass_staggered_small_branch, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_unequal_mass_staggered_small_branch) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.StaggeredUnequalMassBranch.strict_unequal_mass_staggered_small_branch.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.StaggeredUnequalMassBranch.source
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
    owner := `D5.S3.Geometry.Lorentz.StaggeredUnequalMassBranch
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "body", "body", "arg", "value",
        "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.StaggeredUnequalMassBranch
