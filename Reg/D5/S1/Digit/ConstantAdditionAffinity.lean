import D5.S1.Digit.ConstantAdditionAffinity
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S1.Digit.ConstantAdditionAffinity

open _root_.D5.S1.Digit.ConstantAdditionAffinity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def two : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev affineArena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (c : BitVec n),
    (∀ x u v : BitVec n,
      (x + c) ^^^ ((x ^^^ u) + c) ^^^ ((x ^^^ v) + c) ^^^ ((x ^^^ u ^^^ v) + c) = 0) ↔
      2 ^ (R.readout () () n - 2) ∣ c.toNat

/-- With the exponent frozen at `0`, the law would make adding one affine on three-bit words. -/
private theorem affine_rejected : ¬ affineArena.Law two := by
  intro h
  have hall := (h 3 1#3).mpr (by decide)
  have hdvd := (add_const_affine_iff 3 1#3).mp hall
  revert hdvd
  decide

def affineFamily : Registration affineArena (type_of% @add_const_affine_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@add_const_affine_iff,two,affine_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ affine_rejected
  dependence := depends

def affineRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@add_const_affine_iff) (Realization signature) Unit Unit where
  unitName := `D5.S1.Digit.ConstantAdditionAffinity.add_const_affine_iff.__information_unit
  realizationName := `Reg.D5.S1.Digit.ConstantAdditionAffinity.affineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨affineArena⟩
  objectArena := .source ⟨affineArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source affineArena ⟨affineFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Digit.ConstantAdditionAffinity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev translationArena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (c : BitVec n),
    (∃ e : BitVec n, ∀ x : BitVec n, x + c = x ^^^ e) ↔
      2 ^ (R.readout () () n - 1) ∣ c.toNat

/-- With the exponent frozen at `0`, the law would make adding one an XOR translation on
two-bit words. -/
private theorem translation_rejected : ¬ translationArena.Law one := by
  intro h
  have hall := (h 2 1#2).mpr (by decide)
  have hdvd := (add_const_eq_xor_iff 2 1#2).mp hall
  revert hdvd
  decide

def translationFamily : Registration translationArena (type_of% @add_const_eq_xor_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@add_const_eq_xor_iff,one,translation_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ translation_rejected
  dependence := depends

def translationRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@add_const_eq_xor_iff) (Realization signature) Unit Unit where
  unitName := `D5.S1.Digit.ConstantAdditionAffinity.add_const_eq_xor_iff.__information_unit
  realizationName := `Reg.D5.S1.Digit.ConstantAdditionAffinity.translationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨translationArena⟩
  objectArena := .source ⟨translationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source translationArena ⟨translationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Digit.ConstantAdditionAffinity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Digit.ConstantAdditionAffinity
