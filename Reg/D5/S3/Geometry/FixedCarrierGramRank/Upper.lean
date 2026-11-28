import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.FixedCarrierGramRank.Upper
import Mathlib.Tactic.NormNum

/-! The fixed contrast entry is an origin readout of the existential kernel witness. -/

namespace Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank (Carrier IsGramKernelWithZero uniform_rank_five)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Carrier → Carrier → ℚ)
    (fun _ => Carrier) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ K x => K 0 x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ K x => K 0 x - 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {t d : ℚ}, 0 ≤ t → d ^ 2 ≤ 1 - t →
    ∃ K : Carrier → Carrier → ℚ, IsGramKernelWithZero 5 K ∧
      R.readout () K (3, 0) = 0 ∧
      ∃ g h : Carrier, K 0 g = t ∧ K 0 h - K g h = d ∧
        K 0 h = (1 + d) / 2 ∧ K g h = (1 - d) / 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨K, hK, hzero, _⟩ := law (t := 1 / 2) (d := 0) (by norm_num) (by norm_num)
  -- The perturbed zero requirement forces the off-diagonal entry outside [0, 1].
  change K 0 (3, 0) - 2 = 0 at hzero
  have hbound := (hK.toIsGramKernel.bounds 0 (3, 0)).2
  rw [sub_eq_zero.mp hzero] at hbound
  norm_num at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  obtain ⟨K, hK, hzero, _⟩ :=
    uniform_rank_five (t := 1 / 2) (d := 0) (by norm_num) (by norm_num)
  refine ⟨K, 0, (3, 0), ?_⟩
  change K 0 0 ≠ K 0 (3, 0)
  rw [hK.toIsGramKernel.normalized 0, hzero]
  norm_num

def family : Registration arena (type_of% @uniform_rank_five) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_rank_five, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_rank_five) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.unit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ K x => K 0 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Upper
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper
