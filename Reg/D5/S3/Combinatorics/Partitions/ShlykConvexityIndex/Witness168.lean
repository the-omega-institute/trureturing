import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Partitions.ShlykConvexityIndex.Witness168
import Reg.Support.UniverseSingleReadout

/-! Source-bound audit of the target partition's multiplicities on `Fin 168`. -/

open scoped BigOperators
open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Partitions.ShlykConvexityIndex.Witness168
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Partitions.ShlykConvexityIndex.Witness168

open private part centerRow lift_coord from
  D5.S3.Combinatorics.Partitions.ShlykConvexityIndex.Witness168
open private embedVector_off from D5.S3.Combinatorics.Partitions.ShlykConvexityIndex

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Fin 168) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ s => partition168 s) (fun e => nomatch e)

private def zeroMultiplicity : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    (∑ s : Fin 168, (s.val + 1) * R.readout () () s) = 168 ∧
    (∃ (y : Fin 6 → Fin 168 → ℕ) (μ : Fin 6 → ℝ),
      Function.Injective y ∧ (∀ j, y j ≠ R.readout () ()) ∧
      (∀ j, (∑ s, (s.val + 1) * y j s) = 168) ∧
      (∀ j, 0 < μ j) ∧ (∑ j, μ j) = 1 ∧
      (∀ s, (R.readout () () s : ℝ) = ∑ j, μ j * (y j s : ℝ))) ∧
    ∀ (r : ℕ) (y : Fin r → Fin 168 → ℕ) (μ : Fin r → ℝ),
      Function.Injective y → (∀ j, y j ≠ R.readout () ()) →
      (∀ j, (∑ s, (s.val + 1) * y j s) = 168) →
      (∀ j, 0 < μ j) → (∑ j, μ j) = 1 →
      (∀ s, (R.readout () () s : ℝ) = ∑ j, μ j * (y j s : ℝ)) → 6 ≤ r

private theorem zeroMultiplicity_fails : ¬ arena.Law zeroMultiplicity := by
  intro h
  have hweight := h.1
  simp [zeroMultiplicity, realize] at hweight

private theorem multiplicities_depend_on_coordinate :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), part 0, 0, ?_⟩
  have hpart : partition168 (part 0) = 1 := lift_coord centerRow 0
  have hoff : (0 : Fin 168) ∉ Set.range part := by
    rintro ⟨j, hj⟩
    fin_cases j <;> contradiction
  have hzero : partition168 0 = 0 := embedVector_off part _ 0 hoff
  change partition168 (part 0) ≠ partition168 0
  rw [hpart, hzero]
  decide

def family : Registration arena (type_of% partition168_has_convexity_index_six) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨partition168_has_convexity_index_six, zeroMultiplicity, zeroMultiplicity_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ zeroMultiplicity_fails
  dependence := multiplicities_depend_on_coordinate

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    partition168_has_convexity_index_six (Realization signature) Unit Unit where
  unitName := .str ``partition168_has_convexity_index_six "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => partition168 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.ShlykConvexityIndex.Witness168
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Partitions.ShlykConvexityIndex.Witness168
