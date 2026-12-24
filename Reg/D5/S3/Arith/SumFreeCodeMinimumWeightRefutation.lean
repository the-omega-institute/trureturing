import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.SumFreeCodeMinimumWeightRefutation
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation

open _root_.D5.S3.Arith.SumFreeCodeDimensionRefutation (V g parityCheck SumFree)
open _root_.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation (F F_weight_lower F_sumFree)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev Word := V 2 → ZMod 3

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Word) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ w => hammingNorm w) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law family := ∀ w : Word, parityCheck 2 1 F w = 0 → w ≠ 0 →
    5 ≤ family.readout () () w

private def allOnesWord : Word := fun _ => 1

private theorem allOnesWord_certificate :
    parityCheck 2 1 F allOnesWord = 0 ∧ allOnesWord ≠ 0 ∧
      hammingNorm allOnesWord = 9 := by decide

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨kernel, nonzero, _⟩ := allOnesWord_certificate
  have h : 5 ≤ (0 : ℕ) := law allOnesWord kernel nonzero
  exact (by decide : ¬ (5 ≤ (0 : ℕ))) h

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, allOnesWord, ?_⟩
  change hammingNorm (0 : Word) ≠ hammingNorm allOnesWord
  rw [hammingNorm_zero, allOnesWord_certificate.2.2]
  decide

def evidence : Registration arena (type_of% @F_weight_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨F_weight_lower, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@F_weight_lower) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.F_weight_lower.__information_unit
  realizationName := `Reg.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => hammingNorm w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.SumFreeCodeMinimumWeightRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace SumFreeness

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => V 2) (fun _ => V 2)

def actual : Realization signature :=
  realize signature (fun _ _ x => F x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law r := SumFree 1 (r.readout () ())

private theorem zero_not_sumFree : ¬ SumFree 1 (0 : V 2 → V 2) := by
  intro hz
  let u : Fin 1 → V 2 := fun _ => ![1, 0]
  have hu0 : u 0 ≠ 0 := by decide
  exact hz 0 u (linearIndependent_unique_iff.mpr hu0) (by simp)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact zero_not_sumFree h

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), ![0, 0], ![1, 0], ?_⟩
  change F ![0, 0] ≠ F ![1, 0]
  decide

def evidence : Registration arena (type_of% @F_sumFree) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨F_sumFree, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@F_sumFree) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.F_sumFree.__information_unit
  realizationName := `Reg.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.SumFreeness.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => F x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.SumFreeCodeMinimumWeightRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SumFreeness

local notation "ternaryCheck" =>
  _root_.D5.S3.Arith.SumFreeCodeDimensionRefutation.parityCheck
local notation "genericCheck" =>
  _root_.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.parityCheck
open _root_.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation
  (minimumWeight parityCheck_eq_ternary split_square_minimumWeight)

namespace Parity

abbrev Check := type_of% (ternaryCheck 2 1 g)
abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => V 2 → V 2) (fun _ => Check)

def actual : Realization signature :=
  realize signature (fun _ _ f => ternaryCheck 2 1 f) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law r := ∀ [Fact (Nat.Prime 3)] (f : V 2 → V 2),
    genericCheck (ZMod 3) 2 1 f = r.readout () () f

private def oneMap : V 2 → V 2 := fun _ => ![1, 0]

private def pointWord : V 2 → ZMod 3 := fun x => if x = ![0, 0] then 1 else 0

private theorem nonconstant : ternaryCheck 2 1 oneMap ≠ ternaryCheck 2 1 (0 : V 2 → V 2) := by
  intro h
  have he := congrArg (fun (a : Check) => a pointWord (.inr 0)) h
  exact (by decide : ternaryCheck 2 1 oneMap pointWord (.inr 0) ≠
    ternaryCheck 2 1 (0 : V 2 → V 2) pointWord (.inr 0)) he

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf : genericCheck (ZMod 3) 2 1 oneMap = (0 : Check) := h oneMap
  rw [parityCheck_eq_ternary] at hf
  have he := congrArg (fun (a : Check) => a pointWord (.inr 0)) hf
  exact (by decide : ternaryCheck 2 1 oneMap pointWord (.inr 0) ≠ 0) he

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), oneMap, 0, nonconstant⟩

def evidence : Registration arena (type_of% @parityCheck_eq_ternary) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@parityCheck_eq_ternary, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@parityCheck_eq_ternary) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.parityCheck_eq_ternary.__information_unit
  realizationName := `Reg.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.Parity.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => ternaryCheck 2 1 f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.SumFreeCodeMinimumWeightRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Parity

namespace Split

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => V 2) (fun _ => V 2)

def actual : Realization signature :=
  realize signature (fun _ _ x => g x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law r := ∀ [Fact (Nat.Prime 3)], minimumWeight (ZMod 3) 2 1 (r.readout () ()) = 4

private def lineWord : V 2 → ZMod 3 := fun x => if x 0 = 0 then 1 else 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hk : ternaryCheck 2 1 (0 : V 2 → V 2) lineWord = 0 := by decide
  have hn : lineWord ≠ 0 := by decide
  have hw : hammingNorm lineWord = 3 := by decide
  have hb : minimumWeight (ZMod 3) 2 1 (0 : V 2 → V 2) ≤ 3 := by
    apply sInf_le
    exact ⟨lineWord, hn, by rw [parityCheck_eq_ternary]; exact hk, by rw [hw]; rfl⟩
  have he : minimumWeight (ZMod 3) 2 1 (0 : V 2 → V 2) = 4 := h
  rw [he] at hb
  exact (by decide : ¬ ((4 : ℕ∞) ≤ 3)) hb

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), ![0, 0], ![1, 0], ?_⟩
  change g ![0, 0] ≠ g ![1, 0]
  decide

def evidence : Registration arena (type_of% @split_square_minimumWeight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@split_square_minimumWeight, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@split_square_minimumWeight) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.split_square_minimumWeight.__information_unit
  realizationName := `Reg.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation.Split.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => g x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.SumFreeCodeMinimumWeightRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Split

end Reg.D5.S3.Arith.SumFreeCodeMinimumWeightRefutation
