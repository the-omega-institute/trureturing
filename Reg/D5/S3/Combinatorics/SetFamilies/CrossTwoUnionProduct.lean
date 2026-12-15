import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ CubeFamily (fun _ => ℕ)

private def count (n : ℕ) (F : CubeFamily n) : ℕ := F.card

def actual : Realization signature :=
  realize signature (fun _ n => count n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, ∀ F G H : CubeFamily n,
    (∀ A ∈ F, ∀ B ∈ G, ∀ C ∈ H, (A ∪ B ∪ C).card+2 ≤ n) →
    ((show ℕ from R.readout () n F)*G.card*H.card ≤ sharpProductLimit n) ∧
      (F.card*G.card*H.card = sharpProductLimit n ↔
        n < 2 ∨ ∃ Z : Finset (Fin n), Z.card=n-2 ∧
          F=Z.powerset ∧ G=Z.powerset ∧ H=Z.powerset)

private theorem witness :
    ∀ A ∈ ({∅} : CubeFamily 2), ∀ B ∈ ({∅} : CubeFamily 2), ∀ C ∈ ({∅} : CubeFamily 2),
      (A ∪ B ∪ C).card + 2 ≤ 2 := by
  simp

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (h (n := 2) {∅} {∅} {∅} witness).1
  change 2*1*1 ≤ sharpProductLimit 2 at hh
  norm_num [sharpProductLimit] at hh

def familyRegistration : Registration arena (type_of% (@exact_product_bound)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_product_bound,rejected,rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(2 : ℕ),(∅ : CubeFamily 2),({∅} : CubeFamily 2),?_⟩
    change (∅ : CubeFamily 2).card ≠ ({∅} : CubeFamily 2).card
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@exact_product_bound) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.exact_product_bound.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (realize signature (fun _ _ F => F.card) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body",
        "fn","arg","fn","arg","fn","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
