import D5.S3.Arith.Additive.GoldbachIntervals
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Vary the radius controlling the location of the first prime. -/

set_option autoImplicit false
noncomputable section
open Real LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.Additive.GoldbachIntervals

namespace Reg.D5.S3.Arith.Additive.GoldbachIntervals

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ t => radius t) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {x y : ℝ}, 3 ≤ y → 3 ≤ x - y →
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ x - y - R.readout () () (x - y) < p ∧ (p : ℝ) ≤ x - y ∧
      radius (x - p) < radius (y + radius (x - y)) ∧
      ∀ h : ℝ, ∃ Q : Finset ℕ,
        (∀ q ∈ Q, q.Prime ∧ Odd q ∧ Even (p + q) ∧ x - h < ↑(p + q) ∧ (↑(p + q) : ℝ) ≤ x) ∧
        min h (x - p - 2) < radius (x - p) + ∑ q ∈ Q, log q ∧
        (radius (x - p) ≤ h → Q.Nonempty)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨p, _, _, hl, hu, _⟩ := h (x := 6) (y := 3) le_rfl (by norm_num)
  change (6 : ℝ) - 3 - 0 < p at hl
  linarith

def family : Registration arena (type_of% @goldbach_intervals) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@goldbach_intervals, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 1, 3, ?_⟩
    change radius 1 ≠ radius 3
    have hl := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    rw [show radius 1 = 0 by simp [radius]]
    exact ne_of_lt (by unfold radius; positivity)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@goldbach_intervals) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Additive.GoldbachIntervals.goldbach_intervals.audit
  realizationName := `Reg.D5.S3.Arith.Additive.GoldbachIntervals.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => radius t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.GoldbachIntervals
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
end Reg.D5.S3.Arith.Additive.GoldbachIntervals
