import D5.S3.Combinatorics.SetFamilies.CrossUnionDensity
import Reg.D5.S3.Combinatorics.SetFamilies.CrossUnionShifts

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamilies.CrossUnionDensity

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open _root_.Reg.D5.S3.Combinatorics.SetFamilies.CrossUnionShifts
  (signature actual rejected actual_dependence emptyOnly emptyOnly_cross emptyOnly_rightClosed)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 2 ≤ n → ∀ {F : Fin 3 → CubeFamily n},
    CrossOmit 2 F → (∀ j, RightClosed (F j)) →
    (show ℕ from R.readout () n F) ≤ (2^(n-2))^3 ∧
      (productCard F = (2^(n-2))^3 → ∀ j, ∃ A ∈ F j, A.card = n-2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (h (n := 2) (by decide) (F := emptyOnly 2)
    (emptyOnly_cross (by decide)) emptyOnly_rightClosed).1
  change 2 ≤ (2^(2-2))^3 at hh
  norm_num at hh

def familyRegistration : Registration arena (type_of% (@right_closed_product_bound)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@right_closed_product_bound,rejected,rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@right_closed_product_bound) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.right_closed_product_bound.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.SetFamilies.CrossUnionDensity.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (realize signature (fun _ _ G => productCard G) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamilies.CrossUnionDensity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamilies.CrossUnionDensity
