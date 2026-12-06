import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect
import Reg.Support.SingleDependentReadout

/-! The balance threshold uses the scaled matrix difference as its readout. -/

open _root_.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect

private abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private abbrev Parameters := Σ d : ℕ, Σ _ : Op d, ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun p => Op p.1) (fun p => Op p.1)

private def actual : Realization signature :=
  realize signature (fun _ p A => p.2.2 • A - p.2.1 * A * p.2.1)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (U : Op d) (L : ℝ) (A : Op d),
    A.PosDef → A.trace = 1 → 1 < L → Uᴴ = U → U * U = 1 →
    (BalancedAcceptance A (U * A * U) L ↔ ¬ (R.readout () ⟨d, ⟨U, L⟩⟩ A).PosDef)

private def swap : Op 2 := !![0, 1; 1, 0]
private def matched : Op 2 := diagonal ![1 / 3, 2 / 3]
private def uniform : Op 2 := diagonal ![1 / 2, 1 / 2]

private theorem swap_hermitian : swapᴴ = swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swap]

private theorem swap_involution : swap * swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem matched_pos : matched.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [Complex.pos_iff]

private theorem uniform_pos : uniform.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [Complex.pos_iff]

private theorem matched_trace : matched.trace = 1 := by
  norm_num [matched, trace_diagonal, Fin.sum_univ_two]

private theorem uniform_trace : uniform.trace = 1 := by
  norm_num [uniform, trace_diagonal, Fin.sum_univ_two]

private theorem matched_boundary : ¬ ((2 : ℝ) • matched - swap * matched * swap).PosDef := by
  intro hp
  have hz := hp.diag_pos (i := (0 : Fin 2))
  norm_num [matched, swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
    diagonal_apply,
    Complex.real_smul, Complex.pos_iff] at hz

private theorem uniform_obstruction : ((2 : ℝ) • uniform - swap * uniform * swap).PosDef := by
  have hh : (2 : ℝ) • uniform - swap * uniform * swap = uniform := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [uniform, swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        diagonal_apply, Complex.real_smul]
  rw [hh]
  exact uniform_pos

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hc := h swap 2 uniform uniform_pos uniform_trace (by norm_num) swap_hermitian swap_involution
  exact (accepting_effects_iff swap 2 uniform uniform_pos uniform_trace (by norm_num)
    swap_hermitian swap_involution).mp
    (hc.mpr (by
      intro hzero
      have hh := hzero.diag_pos (i := (0 : Fin 2))
      change (0 : ℂ) < 0 at hh
      exact (lt_irrefl (0 : ℂ)) hh)) uniform_obstruction

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, ⟨swap, 2⟩⟩, matched, uniform, ?_⟩
  change (2 : ℝ) • matched - swap * matched * swap ≠
    (2 : ℝ) • uniform - swap * uniform * swap
  intro he
  exact matched_boundary (he.symm ▸ uniform_obstruction)

def source : Registration arena (type_of% @accepting_effects_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@accepting_effects_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@accepting_effects_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect.accepting_effects_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect.source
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
    (fun _ p A => p.2.2 • A - p.2.1 * A * p.2.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect
