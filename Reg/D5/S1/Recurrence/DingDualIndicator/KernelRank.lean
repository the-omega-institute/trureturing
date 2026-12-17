import D5.S1.Recurrence.DingDualIndicator.KernelRank
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-!
The selected observation is the rational dimension of the full 2-kernel span.
The source recurrence and the finite-dimensionality conjunct stay in the law.
-/

noncomputable section

namespace Reg.D5.S1.Recurrence.DingDualIndicator.KernelRank

open _root_.D5.S1.Recurrence.DingDualIndicator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ → ℤ) (fun _ => ℕ)

abbrev actual : Realization signature :=
  realize signature (fun _ _ a => Module.finrank ℚ (arxivKernel2Span a)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} (_hr : 1 ≤ r) {a : ℕ → ℤ} (_ha : ArxivDingRecurrence r a),
    Module.Finite ℚ (arxivKernel2Span a) ∧ R.readout () () a = r ^ 2 + 3 * r + 3

private abbrev rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hrank := (h (r := 1) (by decide) (cast_b_arxivDingRecurrence 1)).2
  change (0 : ℕ) = 1 ^ 2 + 3 * 1 + 3 at hrank
  norm_num at hrank

private theorem zero_span : arxivKernel2Span (fun _ => 0) = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro _ ⟨_, rfl⟩
  exact Submodule.zero_mem _

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), fun _ => 0, fun n => (b 1 n : ℤ), ?_⟩
  change Module.finrank ℚ (arxivKernel2Span (fun _ => 0)) ≠
    Module.finrank ℚ (arxivKernel2Span (fun n => (b 1 n : ℤ)))
  rw [zero_span, (ding_q4_arxiv (by decide) (cast_b_arxivDingRecurrence 1)).2]
  simp

def family : Registration arena (type_of% (@ding_q4_arxiv)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ding_q4_arxiv, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@ding_q4_arxiv) (Realization signature) (Type) Unit where
  unitName := `D5.S1.Recurrence.DingDualIndicator.ding_q4_arxiv.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.DingDualIndicator.KernelRank.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ a => Module.finrank ℚ (arxivKernel2Span a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.DingDualIndicator.KernelRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Recurrence.DingDualIndicator.KernelRank
