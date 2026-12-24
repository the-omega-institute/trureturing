import D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign

open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev addressSignature :=
  SingleDependentReadout.signature Unit (fun _ => Fin 8) (fun _ => ℕ)

private abbrev addressCount (d : Fin 8) : ℕ :=
  (Finset.univ.filter fun p : Fin 8 × Fin 8 =>
    p.1.val - p.2.val + (p.2.val - p.1.val) = d.val).card

private def actualAddress : Realization addressSignature :=
  realize addressSignature (fun _ _ => addressCount) (fun e => nomatch e)

private def erasedAddress : Realization addressSignature :=
  realize addressSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev addressArena : Arena where
  signature := addressSignature
  Law r := ∀ d : Fin 8, r.readout () () d = (![8, 14, 12, 10, 8, 6, 4, 2] : Fin 8 → ℕ) d

private theorem rejects_erased_address : ¬ addressArena.Law erasedAddress := by
  intro claim
  have zeroCount := claim 0
  change (0 : ℕ) = 8 at zeroCount
  omega

private theorem address_indices_differ : addressCount 0 ≠ addressCount 1 := by
  simp only [addressCount, eight_exposure_address_counts]
  decide

def addressSource : Registration addressArena (type_of% (@eight_exposure_address_counts)) where
  actual := actualAddress
  bridge := Iff.rfl
  variation := ⟨eight_exposure_address_counts, erasedAddress, rejects_erased_address⟩
  sensitivity := SingleDependentReadout.sensitivity
    addressArena.Law actualAddress erasedAddress rejects_erased_address
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 0, 1, address_indices_differ⟩

def addressAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eight_exposure_address_counts) (Realization addressSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign.eight_exposure_address_counts.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign.addressSource
  realizationSource := none
  generated := false
  arena := .source ⟨addressArena⟩
  objectArena := .source ⟨addressArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source addressArena ⟨addressSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize addressSignature (fun _ _ d =>
    (Finset.univ.filter fun p : Fin 8 × Fin 8 =>
      p.1.val - p.2.val + (p.2.val - p.1.val) = d.val).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev floorSignature :=
  SingleDependentReadout.signature ℕ (fun _ => ℕ → ℝ) (fun _ => ℝ)

private noncomputable def actualFloor : Realization floorSignature :=
  realize floorSignature (fun _ _ a => a 0) (fun e => nomatch e)

private def erasedFloor : Realization floorSignature :=
  realize floorSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev floorArena : Arena where
  signature := floorSignature
  Law r := ∀ (n : ℕ) (a : ℕ → ℝ),
    (∑ k ∈ Finset.range (n + 1), a k) = 1 →
    (∀ θ, 0 ≤ commonLiftScore n a θ) →
    1 / ((n : ℝ) + 1) ≤ r.readout () n a

private theorem rejects_erased_floor : ¬ floorArena.Law erasedFloor := by
  intro claim
  have valid : ∀ θ, 0 ≤ commonLiftScore 0 (fun _ => 1) θ := by
    intro θ
    change 0 ≤ 1 + ∑ k ∈ Finset.range 0, Real.cos ((k + 1 : ℕ) * θ)
    norm_num
  have tooSmall := claim 0 (fun _ => 1) (by simp) valid
  norm_num [erasedFloor, realize] at tooSmall

noncomputable def floorSource : Registration floorArena (type_of% (@common_lift_origin_floor)) where
  actual := actualFloor
  bridge := Iff.rfl
  variation := ⟨common_lift_origin_floor, erasedFloor, rejects_erased_floor⟩
  sensitivity := SingleDependentReadout.sensitivity
    floorArena.Law actualFloor erasedFloor rejects_erased_floor
  dependence := by
    rintro ⟨⟩
    refine ⟨0, (fun _ => 1), (fun _ => 0), ?_⟩
    exact one_ne_zero

noncomputable def floorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_lift_origin_floor) (Realization floorSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign.common_lift_origin_floor.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign.floorSource
  realizationSource := none
  generated := false
  arena := .source ⟨floorArena⟩
  objectArena := .source ⟨floorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source floorArena ⟨floorSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize floorSignature (fun _ _ a => a 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private noncomputable def forcedOrigin : Realization floorSignature :=
  realize floorSignature (fun _ n _ => 1 / ((n : ℝ) + 1)) (fun e => nomatch e)

private abbrev equalityArena : Arena where
  signature := floorSignature
  Law r := ∀ (n : ℕ), 0 < n → ∀ a : ℕ → ℝ,
    (∑ k ∈ Finset.range (n + 1), a k) = 1 →
    r.readout () n a = 1 / ((n : ℝ) + 1) →
    ((∀ θ, 0 ≤ commonLiftScore n a θ) ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → a k = 2 * ((n : ℝ) + 1 - k) / ((n : ℝ) + 1)^2)

private theorem rejects_forced_origin : ¬ equalityArena.Law forcedOrigin := by
  intro claim
  let originOnly : ℕ → ℝ := fun k => if k = 0 then 1 else 0
  have mass : (∑ k ∈ Finset.range (1 + 1), originOnly k) = 1 := by
    norm_num [originOnly, Finset.sum_range_succ]
  have stable : ∀ θ, 0 ≤ commonLiftScore 1 originOnly θ := by
    intro θ
    change 0 ≤ originOnly 0 +
      ∑ k ∈ Finset.range 1, originOnly (k + 1) * Real.cos ((k + 1 : ℕ) * θ)
    norm_num [originOnly, Finset.sum_range_succ]
  have wrong := (claim 1 (by omega) originOnly mass rfl).mp stable 1 (by omega) (by omega)
  norm_num [originOnly] at wrong

noncomputable def equalitySource :
    Registration equalityArena (type_of% (@common_lift_origin_equality)) where
  actual := actualFloor
  bridge := Iff.rfl
  variation := ⟨common_lift_origin_equality, forcedOrigin, rejects_forced_origin⟩
  sensitivity := SingleDependentReadout.sensitivity
    equalityArena.Law actualFloor forcedOrigin rejects_forced_origin
  dependence := by
    rintro ⟨⟩
    refine ⟨1, (fun _ => 1), (fun _ => 0), ?_⟩
    exact one_ne_zero

noncomputable def equalityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_lift_origin_equality) (Realization floorSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign.common_lift_origin_equality.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign.equalitySource
  realizationSource := none
  generated := false
  arena := .source ⟨equalityArena⟩
  objectArena := .source ⟨equalityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source equalityArena ⟨equalitySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize floorSignature (fun _ _ a => a 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
