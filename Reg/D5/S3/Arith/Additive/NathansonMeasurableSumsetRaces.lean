import D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the first real Lebesgue measure in the prescribed difference. -/

namespace Reg.D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces

open _root_.D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open scoped Pointwise

set_option autoImplicit false

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ S => volume.real S) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n H : ℕ) (_hn : 2 ≤ n) (_hH : 2 ≤ H) (θ : Fin (n - 1) → Fin H → ℝ),
    ∃ A : Fin n → Set ℝ,
      (∀ i, IsCompact (A i) ∧ IntervalUnion (H + 4) (A i)) ∧
      (∀ (i : Fin n) (h : ℕ), MeasurableSet (h • A i) ∧ volume (h • A i) ≠ ⊤) ∧
      (∀ (i : Fin (n - 1)) (k : Fin H),
        R.readout () () ((k.val + 1) • A ⟨i.val, by have := i.isLt; omega⟩) -
          volume.real ((k.val + 1) • A ⟨i.val + 1, by have := i.isLt; omega⟩) = θ i k) ∧
      ∀ (i j : Fin n) (h : ℕ), H + 1 ≤ h → h • A i = h • A j

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, _, _, differences, _⟩ := h 2 2 (by decide) (by decide) (fun _ _ => 1)
  have hz := differences 0 0
  change 0 - volume.real ((0 + 1 : ℕ) • A 1) = 1 at hz
  have hnonneg : 0 ≤ volume.real ((0 + 1 : ℕ) • A 1) := measureReal_nonneg
  linarith

def family : Registration arena (type_of% (@nathanson_problem_two_real)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨nathanson_problem_two_real, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro _
    refine ⟨(), ∅, Set.Icc 0 1, ?_⟩
    change volume.real (∅ : Set ℝ) ≠ volume.real (Set.Icc (0 : ℝ) 1)
    simp [Real.volume_real_Icc]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@nathanson_problem_two_real) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces.nathanson_problem_two_real
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => volume.real S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces
