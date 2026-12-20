import D5.S3.Zeros.AltizioStrongDiskBound
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open _root_.D5.S3.Zeros.AltizioStrongDiskBound (claim result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Zeros.AltizioStrongDiskBound

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => min (n : ℝ) (2 * Real.pi)) (fun e => nomatch e)

private def bad : Realization signature :=
  realize signature (fun _ _ n => min (n : ℝ) (2 * Real.pi) + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (_hn : 0 < n) (z : ℂ) (_hz : ‖z - 2‖ ≤ 1),
    R.readout () () n ≤ ‖∑ k ∈ Finset.range n, z ^ k‖

private theorem source_bridge : claim ↔ arena.Law actual := Iff.rfl

private theorem one_le_two_pi : (1 : ℝ) ≤ 2 * Real.pi := by
  linarith only [Real.pi_gt_three]

private theorem two_le_two_pi : (2 : ℝ) ≤ 2 * Real.pi := by
  linarith only [Real.pi_gt_three]

private theorem bad_fails : ¬ arena.Law bad := by
  intro hLaw
  have hz : ‖(2 : ℂ) - 2‖ ≤ 1 := by simp
  have h := hLaw 1 (by decide) (2 : ℂ) hz
  change min ((1 : ℕ) : ℝ) (2 * Real.pi) + 1 ≤
    ‖∑ k ∈ Finset.range 1, (2 : ℂ) ^ k‖ at h
  simp only [Nat.cast_one, min_eq_left one_le_two_pi, Finset.sum_range_one,
    pow_zero, norm_one] at h
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 1, 2, ?_⟩
  change min ((1 : ℕ) : ℝ) (2 * Real.pi) ≠ min ((2 : ℕ) : ℝ) (2 * Real.pi)
  simpa only [Nat.cast_one, Nat.cast_ofNat, min_eq_left one_le_two_pi,
    min_eq_left two_le_two_pi] using (show (1 : ℝ) ≠ 2 by norm_num)

def evidence : Registration arena claim where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp result, bad, bad_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual bad bad_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    result (Realization signature) Unit Unit where
  unitName := `D5.S3.Zeros.AltizioStrongDiskBound.result.__information_unit
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => min (n : ℝ) (2 * Real.pi))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.AltizioStrongDiskBound
    definition := some {
      owner := `D5.S3.Zeros.AltizioStrongDiskBound
      name := ``claim
      path := #[] }
    coordinates := #[]
    readouts := #[{
      -- Select the real left operand of the inequality under the four binders.
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Zeros.AltizioStrongDiskBound
