import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect

private abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private structure Parameters where
  dimension : ℕ
  flip : Op dimension
  ratio : ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun p => Op p.dimension) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ p A => BalancedAcceptance A (p.flip * A * p.flip) p.ratio)
    (fun e => nomatch e)

private def always : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (A U : Op d) (L : ℝ),
    A.PosDef → A.trace = 1 → 1 < L → Uᴴ = U → U * U = 1 →
    (R.readout () ⟨d, U, L⟩ A ↔ ¬ (L • A - U * A * U).PosDef)

private def swap : Op 2 := !![0, 1; 1, 0]
private def matched : Op 2 := diagonal ![1 / 3, 2 / 3]
private def uniform : Op 2 := diagonal ![1 / 2, 1 / 2]

private theorem swap_hermitian : swapᴴ = swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swap]

private theorem swap_involution : swap * swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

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
  norm_num [matched, swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, diagonal_apply,
    Complex.real_smul, Complex.pos_iff] at hz

private theorem uniform_obstruction : ((2 : ℝ) • uniform - swap * uniform * swap).PosDef := by
  have hh : (2 : ℝ) • uniform - swap * uniform * swap = uniform := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [uniform, swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, diagonal_apply, Complex.real_smul]
  rw [hh]
  exact uniform_pos

private theorem always_fails : ¬ arena.Law always := by
  intro h
  have hc := h uniform swap 2 uniform_pos uniform_trace (by norm_num) swap_hermitian swap_involution
  exact hc.mp trivial uniform_obstruction

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, swap, 2⟩, matched, uniform, ?_⟩
  change BalancedAcceptance matched (swap * matched * swap) 2 ≠
    BalancedAcceptance uniform (swap * uniform * swap) 2
  intro he
  have hp := (accepting_effects_iff matched swap 2 matched_pos matched_trace (by norm_num)
    swap_hermitian swap_involution).mpr matched_boundary
  exact (accepting_effects_iff uniform swap 2 uniform_pos uniform_trace (by norm_num)
    swap_hermitian swap_involution).mp (Eq.mp he hp) uniform_obstruction

def source : Registration arena (type_of% @accepting_effects_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@accepting_effects_iff, always, always_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual always always_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@accepting_effects_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect.accepting_effects_iff.__information_unit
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
    (fun _ p A => BalancedAcceptance A (p.flip * A * p.flip) p.ratio) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg[0]"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.WalshSideClockEffect
