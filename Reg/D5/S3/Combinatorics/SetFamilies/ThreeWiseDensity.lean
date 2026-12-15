import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseSlices
import D5.S3.Combinatorics.SetFamilies.ThreeWiseDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family covering)
open _root_.D5.S3.ConceptDynamics.InformationEscape
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseDensity

open Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseSlices.TriangleFamily

abbrev signature : DependentFamily.Signature where
  Params := ℕ
  State := Family
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ F => F.card) (fun e => nomatch e)

private def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ n _ => (2:ℕ)^n) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 4 ≤ n → ∀ {F : Family n}, SubsetClosed F → covering F → CrossOmit 1 (fun _ => F) →
    (HasFourPointHole F ∨ 32 * (show ℕ from R.readout () n F) ≤ 9 * 2^n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hv := h (by decide : 4 ≤ 5) (F := family) subsetClosed_family covering_family cross_family
  have hbad := hv.resolve_left no_four_point_hole
  change 32 * (2:ℕ)^5 ≤ 9 * 2^5 at hbad
  norm_num at hbad

def familyRegistration : DependentFamily.Registration arena (type_of% (@density_or_four_point_hole)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@density_or_four_point_hole,rejected,rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected,?_,rfl,rejected_law⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(1 : ℕ),(∅ : Family 1),({∅} : Family 1),?_⟩
    change (∅ : Family 1).card ≠ ({∅} : Family 1).card
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@density_or_four_point_hole) (DependentFamily.Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.density_or_four_point_hole.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseDensity.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := {stage := .evidence,objectStage := .evidence}
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature (fun _ _ F => F.card) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamilies.ThreeWiseDensity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","arg","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseDensity
