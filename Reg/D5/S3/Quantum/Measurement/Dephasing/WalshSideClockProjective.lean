import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Dephasing.WalshSideClockProjective
import Reg.Support.SingleDependentReadout

/-! Record the full relative eigenvalue list as the observable. -/

open _root_.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockProjective
open _root_.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockProjective

private abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
private abbrev Parameters := Σ d : ℕ, Σ _ : ℝ, Op d

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun p => Op p.1) (fun p => Fin p.1 → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p A => relativeEigenvalues A p.2.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (L : ℝ) (B A : Op d), A.PosDef → B.PosDef → 1 ≤ L →
    (BalancedAcceptance A B L ↔ SpectralWidth L (R.readout () ⟨d, ⟨L, B⟩⟩ A))

private def swap : Op 2 := !![0, 1; 1, 0]
private def leftClock : Op 2 := diagonal ![1 / 3, 2 / 3]
private def rightClock : Op 2 := diagonal ![2 / 3, 1 / 3]

private theorem left_pos : leftClock.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [Complex.pos_iff]

private theorem right_pos : rightClock.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [Complex.pos_iff]

private theorem swap_hermitian : swapᴴ = swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swap]

private theorem swap_involution : swap * swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem swap_left : swap * leftClock * swap = rightClock := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leftClock, rightClock, swap, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct, diagonal_apply]

private theorem matched_accepts : BalancedAcceptance leftClock rightClock 2 := by
  have hsupport : (leftClock + swap * leftClock * swap).PosDef := by
    rw [swap_left]
    exact left_pos.add right_pos
  have hboundary : ¬ ((2 : ℝ) • leftClock - swap * leftClock * swap).PosDef := by
    intro hp
    have hz := hp.diag_pos (i := (0 : Fin 2))
    rw [swap_left] at hz
    norm_num [leftClock, rightClock, diagonal_apply, Complex.real_smul, Complex.pos_iff] at hz
  have h := (accepting_effects_iff swap 2 leftClock left_pos.posSemidef hsupport
    (by norm_num) swap_hermitian swap_involution).mpr hboundary
  simpa only [swap_left] using h

private theorem identical_rejects : ¬ BalancedAcceptance rightClock rightClock 2 := by
  rintro ⟨F, G, _, _, _, hF, _, h1, h2⟩
  linarith

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  apply identical_rejects
  apply (h 2 rightClock rightClock right_pos right_pos (by norm_num)).mpr
  change SpectralWidth (2 : ℝ) (0 : Fin 2 → ℝ)
  exact ⟨0, 0, by simp⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, ⟨2, rightClock⟩⟩, leftClock, rightClock, ?_⟩
  change relativeEigenvalues leftClock rightClock ≠ relativeEigenvalues rightClock rightClock
  intro he
  have hw := (feasible_iff 2 rightClock leftClock left_pos right_pos (by norm_num)).mp matched_accepts
  rw [he] at hw
  exact identical_rejects
    ((feasible_iff 2 rightClock rightClock right_pos right_pos (by norm_num)).mpr hw)

def source : Registration arena (type_of% @feasible_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@feasible_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Dephasing.WalshSideClockProjective.feasible_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockProjective.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p A => relativeEigenvalues A p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.WalshSideClockProjective
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockProjective
