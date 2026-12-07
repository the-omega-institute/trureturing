import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of exact-size CTLN witness feasibility at a given ratio. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize
  (HasWitness exists_logarithmic_witnesses)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Classical

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ n q => decide (HasWitness n q)) (fun e => nomatch e)

private def reversedRatio : Realization signature :=
  realize signature (fun _ n q => decide (HasWitness n (-q))) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ q : ℝ, a * Real.log (n : ℝ) ≤ q ∧
    R.readout () n q = true

private theorem bridge : (type_of% (@exists_logarithmic_witnesses)) ↔ arena.Law actual := by
  simp only [arena, actual, realize, decide_eq_true_eq]

private theorem reversedRatio_fails : ¬ arena.Law reversedRatio := by
  intro law
  obtain ⟨a, ha, n₀, hall⟩ := law
  let n := max n₀ 1
  obtain ⟨q, hlower, hreadout⟩ := hall n (le_max_left n₀ 1)
  have hn : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_max_right n₀ 1)
  have hq : 0 ≤ q := (mul_nonneg ha.le (Real.log_nonneg hn)).trans hlower
  change decide (HasWitness n (-q)) = true at hreadout
  have hw : HasWitness n (-q) := of_decide_eq_true hreadout
  exact (not_lt_of_ge ((neg_nonpos.mpr hq).trans zero_le_one)) hw.1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨_, _, n₀, hall⟩ := exists_logarithmic_witnesses
  obtain ⟨q, _, hw⟩ := hall n₀ le_rfl
  refine ⟨n₀, q, 1, ?_⟩
  change decide (HasWitness n₀ q) ≠ decide (HasWitness n₀ 1)
  intro heq
  have hOne : HasWitness n₀ 1 := of_decide_eq_true (heq.symm.trans (decide_eq_true hw))
  exact (lt_irrefl (1 : ℝ)) hOne.1

def family : Registration arena (type_of% (@exists_logarithmic_witnesses)) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp exists_logarithmic_witnesses, reversedRatio, reversedRatio_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual reversedRatio
    reversedRatio_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@exists_logarithmic_witnesses) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize.exists_logarithmic_witnesses
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n q => decide (HasWitness n q)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize
    definition := none
    coordinates := #[2]
    readouts := #[{
      -- Enter the binders a, n₀, n, the size hypothesis, and q, in order.
      -- Select the right conjunct HasWitness n q and take its ratio argument as state.
      path := #["arg", "body", "arg", "arg", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize
