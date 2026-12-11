import D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget

open _root_.D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
open _root_.D5.S3.Geometry.Lorentz.TwoBoostWigner
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Real

noncomputable section

private abbrev signature (P S : Type) : Signature where
  Params := P
  State := fun _ => S
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def rejected (P S : Type) (c : ℝ) : Realization (signature P S) :=
  realize (signature P S) (fun _ _ _ => c) (fun e => nomatch e)

private theorem single_role_sensitivity {A : Arena.{0, 0, 0, 0, 0}}
    (hRole : Subsingleton A.signature.Role) (hAnchor : IsEmpty A.signature.Anchor)
    {O bad : Realization A.signature}
    (hBad : ¬ A.Law bad) : Sensitivity A O := by
  constructor
  · intro i
    exact ⟨bad, fun j h => (h (hRole.elim j i)).elim, (funext fun e => (hAnchor.false e).elim), hBad⟩
  · intro i
    exact (hAnchor.false i).elim

private def budgetActual : Realization (signature Unit ℝ) :=
  realize (signature Unit ℝ) (fun _ _ s => cosh (s / 2)) (fun e => nomatch e)

private abbrev diskArena : Arena where
  signature := signature Unit ℝ
  Law O := ∀ {s : ℝ}, 0 ≤ s → ∀ z : ℂ,
    let C := O.readout () () s
    let disk := 1 ≤ z.re ∧ z.re ≤ C ∧ z.im ^ 2 ≤ (z.re - 1) * (C - z.re)
    ((∃ a b θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = s ∧ phasePoint a b θ = z) ↔ disk) ∧
    ((∃ a b θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ s ∧ phasePoint a b θ = z) ↔ disk)

private theorem disk_rejected : ¬ diskArena.Law (rejected Unit ℝ 0) := by
  intro h
  have hOne := (h (s := 0) le_rfl 1).1.mp ⟨0, 0, 0, le_rfl, le_rfl, by simp, by
    apply Complex.ext <;> simp [phasePoint, center, amplitude]⟩
  have hBad : (1 : ℝ) ≤ 0 := hOne.2.1
  norm_num at hBad

def diskSource : Registration diskArena (type_of% @phase_disk) where
  actual := budgetActual
  bridge := Iff.rfl
  variation := ⟨@phase_disk, rejected Unit ℝ 0, disk_rejected⟩
  sensitivity := single_role_sensitivity (A := diskArena) inferInstance inferInstance
    (bad := rejected Unit ℝ 0) disk_rejected
  dependence := by
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change cosh (0 / 2) ≠ cosh (2 / 2)
    norm_num [ne_of_lt (one_lt_cosh.mpr one_ne_zero)]

private def splitActual : Realization (signature ℝ ℂ) :=
  realize (signature ℝ ℂ)
    (fun _ s z => 2 * arcosh (z.re - z.im ^ 2 / (cosh (s / 2) - z.re)))
    (fun e => nomatch e)

private abbrev splitArena : Arena where
  signature := signature ℝ ℂ
  Law O := ∀ {s a b : ℝ} {z : ℂ},
    a + b = s → 1 ≤ z.re → z.re < cosh (s / 2) →
    z.im ^ 2 ≤ (z.re - 1) * (cosh (s / 2) - z.re) →
    let _D := z.re - z.im ^ 2 / (cosh (s / 2) - z.re)
    let d := O.readout () s z
    (∃ θ, phasePoint a b θ = z) ↔
      (a = (s + d) / 2 ∧ b = (s - d) / 2) ∨ (b = (s + d) / 2 ∧ a = (s - d) / 2)

private theorem split_rejected : ¬ splitArena.Law (rejected ℝ ℂ 1) := by
  intro h
  have hC : 1 < cosh ((2 : ℝ) / 2) :=
    one_lt_cosh.mpr (by norm_num)
  have hsplit := @inverse_split 2 1 1 1 (by norm_num) (by simp)
    (by simpa only [Complex.one_re] using hC) (by simp)
  have hw : ∃ θ, phasePoint 1 1 θ = 1 := hsplit.mpr (Or.inl (by simp [arcosh_zero]))
  have hbad := (h (s := 2) (a := 1) (b := 1) (z := 1) (by norm_num) (by simp)
    (by simpa only [Complex.one_re] using hC) (by simp)).mp hw
  change ((1 : ℝ) = (2 + 1) / 2 ∧ (1 : ℝ) = (2 - 1) / 2) ∨
    ((1 : ℝ) = (2 + 1) / 2 ∧ (1 : ℝ) = (2 - 1) / 2) at hbad
  norm_num at hbad

def splitSource : Registration splitArena (type_of% @inverse_split) where
  actual := splitActual
  bridge := Iff.rfl
  variation := ⟨@inverse_split, rejected ℝ ℂ 1, split_rejected⟩
  sensitivity := single_role_sensitivity (A := splitArena) inferInstance inferInstance
    (bad := rejected ℝ ℂ 1) split_rejected
  dependence := by
    intro i
    refine ⟨2, 1, 2, ?_⟩
    change 2 * arcosh ((1 : ℂ).re - (1 : ℂ).im ^ 2 / (cosh (2 / 2) - (1 : ℂ).re)) ≠
      2 * arcosh ((2 : ℂ).re - (2 : ℂ).im ^ 2 / (cosh (2 / 2) - (2 : ℂ).re))
    norm_num [arcosh_zero, ne_of_gt (arcosh_pos (by norm_num : (1 : ℝ) < 2))]

private def directionActual : Realization (signature Unit ℝ) :=
  realize (signature Unit ℝ) (fun _ _ θ => cos θ) (fun e => nomatch e)

private abbrev tipArena : Arena where
  signature := signature Unit ℝ
  Law O := ∀ {a b θ : ℝ},
    phasePoint a b θ = ((cosh ((a + b) / 2) : ℝ) : ℂ) ↔
      a = 0 ∨ b = 0 ∨ O.readout () () θ = 1

private theorem tip_rejected : ¬ tipArena.Law (rejected Unit ℝ 0) := by
  intro h
  have hz := (right_tip (a := 1) (b := 1) (θ := 0)).mpr (Or.inr (Or.inr cos_zero))
  have hbad := (h (a := 1) (b := 1) (θ := 0)).mp hz
  change (1 : ℝ) = 0 ∨ (1 : ℝ) = 0 ∨ (0 : ℝ) = 1 at hbad
  norm_num at hbad

def tipSource : Registration tipArena (type_of% @right_tip) where
  actual := directionActual
  bridge := Iff.rfl
  variation := ⟨@right_tip, rejected Unit ℝ 0, tip_rejected⟩
  sensitivity := single_role_sensitivity (A := tipArena) inferInstance inferInstance
    (bad := rejected Unit ℝ 0) tip_rejected
  dependence := by
    intro i
    refine ⟨(), 0, π, ?_⟩
    change cos 0 ≠ cos π
    norm_num [cos_pi]

private def costActual : Realization (signature Unit ℂ) :=
  realize (signature Unit ℂ)
    (fun _ _ z => 2 * arcosh (z.re + z.im ^ 2 / (z.re - 1)))
    (fun e => nomatch e)

private abbrev costArena : Arena where
  signature := signature Unit ℂ
  Law O := ∀ (s : ℝ) (z : ℂ),
    (∃ a b θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = s ∧ phasePoint a b θ = z) ↔
      (z = 1 ∧ 0 ≤ s) ∨ (1 < z.re ∧ O.readout () () z ≤ s)

private theorem cost_rejected : ¬ costArena.Law (rejected Unit ℂ 0) := by
  intro h
  have hReach := (h 0 2).mpr (Or.inr ⟨by norm_num, le_rfl⟩)
  have hRe := ((phase_disk le_rfl (2 : ℂ)).1.mp hReach).2.1
  norm_num at hRe

private theorem cost_dependence : ObservationalDependence (signature Unit ℂ) costActual := by
  intro i
  refine ⟨(), 1, 2, ?_⟩
  change 2 * arcosh ((1 : ℂ).re + (1 : ℂ).im ^ 2 / ((1 : ℂ).re - 1)) ≠
    2 * arcosh ((2 : ℂ).re + (2 : ℂ).im ^ 2 / ((2 : ℂ).re - 1))
  norm_num [arcosh_zero, ne_of_gt (arcosh_pos (by norm_num : (1 : ℝ) < 2))]

def costSource : Registration costArena (type_of% @attainable_sums) where
  actual := costActual
  bridge := Iff.rfl
  variation := ⟨@attainable_sums, rejected Unit ℂ 0, cost_rejected⟩
  sensitivity := single_role_sensitivity (A := costArena) inferInstance inferInstance
    (bad := rejected Unit ℂ 0) cost_rejected
  dependence := cost_dependence

private abbrev tiesArena : Arena where
  signature := signature Unit ℝ
  Law O := ∀ {a b θ : ℝ} {z : ℂ}, 1 < z.re →
    a + b = 2 * arcosh (z.re + z.im ^ 2 / (z.re - 1)) →
    (z.im ≠ 0 → phasePoint a b θ = z → a = b) ∧
    (z.im = 0 → (phasePoint a b θ = z ↔ a = 0 ∨ b = 0 ∨ O.readout () () θ = 1))

private theorem ties_rejected : ¬ tiesArena.Law (rejected Unit ℝ 0) := by
  intro h
  let z : ℂ := ((cosh 1 : ℝ) : ℂ)
  have hx : 1 < z.re := by
    change 1 < cosh 1
    exact one_lt_cosh.mpr (by norm_num)
  have hy : z.im = 0 := Complex.ofReal_im _
  have hs : (1 : ℝ) + 1 = 2 * arcosh (z.re + z.im ^ 2 / (z.re - 1)) := by
    rw [hy]
    change (1 : ℝ) + 1 = 2 * arcosh (cosh 1 + 0 ^ 2 / (cosh 1 - 1))
    rw [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, arcosh_cosh zero_le_one]
    norm_num
  have hz : phasePoint 1 1 0 = z := by
    simpa only [z, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using
      (right_tip (a := 1) (b := 1) (θ := 0)).mpr (Or.inr (Or.inr cos_zero))
  have hBad := ((h (a := 1) (b := 1) (θ := 0) hx hs).2 hy).mp hz
  change (1 : ℝ) = 0 ∨ (1 : ℝ) = 0 ∨ (0 : ℝ) = 1 at hBad
  norm_num at hBad

def tiesSource : Registration tiesArena (type_of% @minimizing_splits) where
  actual := directionActual
  bridge := Iff.rfl
  variation := ⟨@minimizing_splits, rejected Unit ℝ 0, ties_rejected⟩
  sensitivity := single_role_sensitivity (A := tiesArena) inferInstance inferInstance
    (bad := rejected Unit ℝ 0) ties_rejected
  dependence := by
    intro i
    refine ⟨(), 0, π, ?_⟩
    change cos 0 ≠ cos π
    norm_num [cos_pi]

def diskRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@phase_disk) (Realization (signature Unit ℝ)) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget.phase_disk.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget.diskSource
  realizationSource := none
  generated := false
  arena := .source ⟨diskArena⟩
  objectArena := .source ⟨diskArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source diskArena ⟨diskSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Unit ℝ) (fun _ _ s => cosh (s / 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def splitRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@inverse_split) (Realization (signature ℝ ℂ)) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget.inverse_split.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget.splitSource
  realizationSource := none
  generated := false
  arena := .source ⟨splitArena⟩
  objectArena := .source ⟨splitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source splitArena ⟨splitSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℝ ℂ) (fun _ s z => 2 * arcosh (z.re - z.im ^ 2 / (cosh (s / 2) - z.re))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tipRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@right_tip) (Realization (signature Unit ℝ)) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget.right_tip.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget.tipSource
  realizationSource := none
  generated := false
  arena := .source ⟨tipArena⟩
  objectArena := .source ⟨tipArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tipArena ⟨tipSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Unit ℝ) (fun _ _ s => cos s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def costRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@attainable_sums) (Realization (signature Unit ℂ)) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget.attainable_sums.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget.costSource
  realizationSource := none
  generated := false
  arena := .source ⟨costArena⟩
  objectArena := .source ⟨costArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source costArena ⟨costSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Unit ℂ) (fun _ _ z => 2 * arcosh (z.re + z.im ^ 2 / (z.re - 1))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tiesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@minimizing_splits) (Realization (signature Unit ℝ)) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget.minimizing_splits.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget.tiesSource
  realizationSource := none
  generated := false
  arena := .source ⟨tiesArena⟩
  objectArena := .source ⟨tiesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tiesArena ⟨tiesSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Unit ℝ) (fun _ _ θ => cos θ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
