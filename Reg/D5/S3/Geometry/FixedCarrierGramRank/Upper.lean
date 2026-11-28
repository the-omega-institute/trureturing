import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.FixedCarrierGramRank.Upper
import Mathlib.Tactic.NormNum

/-! The fixed contrast entry is an origin readout of the existential kernel witness. -/

namespace Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank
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
  Law R := ∀ {t d : ℚ},
    (∃ K : Carrier → Carrier → ℚ, IsGramKernelWithZero 5 K ∧
      R.readout () K (3, 0) = 0 ∧
      ∃ g h : Carrier, K 0 g = t ∧ K 0 h - K g h = d ∧
        K 0 h = (1 + d) / 2 ∧ K g h = (1 - d) / 2) ↔
    0 ≤ t ∧ d ^ 2 ≤ 1 - t

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨K, hK, hzero, _⟩ := (law (t := 1 / 2) (d := 0)).mpr (by norm_num)
  -- The perturbed zero requirement forces the off-diagonal entry outside [0, 1].
  change K 0 (3, 0) - 2 = 0 at hzero
  have hbound := (hK.toIsGramKernel.bounds 0 (3, 0)).2
  rw [sub_eq_zero.mp hzero] at hbound
  norm_num at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  obtain ⟨K, hK, hzero, _⟩ :=
    (uniform_rank_five (t := 1 / 2) (d := 0)).mpr (by norm_num)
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
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace Character

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (unitary (Plane 3))
    (fun _ => Carrier) (fun _ => unitary (Plane 3))

private def actual : Realization signature :=
  realize signature (fun _ u x => character u x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨1, 0, (3, 0), by
    change character 1 0 ≠ character 1 (3, 0)
    decide +kernel⟩

private abbrev subArena : Arena where
  signature := signature
  Law R := ∀ (u : unitary (Plane 3)) (x y : Carrier),
    R.readout () u (x - y) = character u x / character u y

private theorem subRejected : ¬ subArena.Law rejected := by
  intro law
  have h := law 1 (3, 0) 0
  change 1 = character 1 (3, 0) / character 1 0 at h
  exact (by decide +kernel : 1 ≠ character 1 (3, 0) / character 1 0) h

def subFamily : Registration subArena (type_of% @character_sub) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@character_sub, rejected, subRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity subArena.Law actual rejected
    subRejected
  dependence := dependence

def subAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@character_sub) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.Character.subUnit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.Character.subFamily
  realizationSource := none
  generated := false
  arena := .source ⟨subArena⟩
  objectArena := .source ⟨subArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source subArena ⟨subFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ u x => character u x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Upper
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Character

namespace Faithfulness

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => unitary (Plane 3)) (fun _ => Carrier → unitary (Plane 3))

private def actual : Realization signature :=
  realize signature (fun _ _ u => character u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ u : unitary (Plane 3),
    Function.Injective (R.readout () () u) ↔ ¬ IsOfFinOrder u

private def lag : unitary (Plane 3) := rotation 3 (-11 / 13) (4 / 13) (by norm_num)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hu : ¬ IsOfFinOrder lag := by
    intro horder
    apply Admissible.two_mul_not_integral (r := -11 / 13) (by norm_num [Admissible])
    have ht := isIntegral_trace_of_isOfFinOrder lag.val (Submonoid.isOfFinOrder_coe.mpr horder)
    simpa only [QuadraticAlgebra.trace_def, zero_mul, add_zero, lag, rotation] using ht
  have h := (law lag).mpr hu (a₁ := (3, 0)) (a₂ := 0) rfl
  exact (by decide +kernel : ((3, 0) : Carrier) ≠ 0) h

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 1, lag, ?_⟩
  intro h
  have he := congrFun h ((0, 1) : Carrier)
  change character 1 (0, 1) = character lag (0, 1) at he
  exact (by decide +kernel : character 1 (0, 1) ≠ character lag (0, 1)) he

def family : Registration arena (type_of% @character_faithful) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@character_faithful, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@character_faithful) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.Faithfulness.unit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.Faithfulness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => character u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Upper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Faithfulness

end
end Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper
