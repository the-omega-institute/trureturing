import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the ratio supplied to exact-size CTLN witness feasibility. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize
  (HasWitness exists_logarithmic_witnesses)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ q => q) (fun e => nomatch e)

private def reversedRatio : Realization signature :=
  realize signature (fun _ _ q => -q) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ q : ℝ, a * Real.log (n : ℝ) ≤ q ∧
    HasWitness n (R.readout () n q)

private theorem bridge : (type_of% (@exists_logarithmic_witnesses)) ↔ arena.Law actual :=
  Iff.rfl

private theorem reversedRatio_fails : ¬ arena.Law reversedRatio := by
  intro law
  obtain ⟨a, ha, n₀, hall⟩ := law
  let n := max n₀ 1
  obtain ⟨q, hlower, hw⟩ := hall n (le_max_left n₀ 1)
  have hn : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_max_right n₀ 1)
  have hq : 0 ≤ q := (mul_nonneg ha.le (Real.log_nonneg hn)).trans hlower
  change HasWitness n (-q) at hw
  exact (not_lt_of_ge ((neg_nonpos.mpr hq).trans zero_le_one)) hw.1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨_, _, n₀, hall⟩ := exists_logarithmic_witnesses
  obtain ⟨q, _, hw⟩ := hall n₀ le_rfl
  refine ⟨n₀, q, 1, ?_⟩
  change q ≠ (1 : ℝ)
  exact ne_of_gt hw.1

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
  readout := some (realize signature (fun _ _ q => q) (fun e => nomatch e))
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
      -- Select q in the right conjunct HasWitness n q.
      path := #["arg", "body", "arg", "arg", "body", "body", "body", "arg", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize
