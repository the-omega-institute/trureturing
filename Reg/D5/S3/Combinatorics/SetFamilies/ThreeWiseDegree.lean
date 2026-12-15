import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SetFamilies.ThreeWiseDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseDegree

open LeanInformationAudit Finset
open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit
open _root_.D5.S3.Combinatorics.SetFamilies.ThreeWiseDegree
open _root_.D5.S3.ConceptDynamics.InformationEscape

def signature : DependentFamily.Signature where
  Params := Σ n : ℕ, Family n
  State p := Fin p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ p x => degree p.2 x) (fun e => nomatch e)

private def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ p _ => (2:ℕ)^p.1) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 1 ≤ n → ∀ F : Family n, unionDeficitAtLeast F 3 1 →
    ∃ x : Fin n, 736 * (show ℕ from R.readout () ⟨n,F⟩ x) ≤ 63 * 2^n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hEmpty : unionDeficitAtLeast (∅ : Family 1) 3 1 := by
    intro A hA
    exact (notMem_empty (A 0) (hA 0)).elim
  obtain ⟨x,hbad⟩ := h (by decide : 1 ≤ 1) ∅ hEmpty
  change 736*(2:ℕ)^1≤63*2^1 at hbad
  norm_num at hbad

abbrev sourceScope := type_of% (@three_wise_minimum_degree)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_wise_minimum_degree,rejected,rejected_law⟩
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
    refine ⟨⟨2,{{0}}⟩,(0 : Fin 2),(1 : Fin 2),?_⟩
    change degree ({{0}} : Family 2) 0 ≠ degree ({{0}} : Family 2) 1
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@three_wise_minimum_degree) (DependentFamily.Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.SetFamilies.ThreeWiseDegree.three_wise_minimum_degree.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseDegree.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := {stage := .evidence,objectStage := .evidence}
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature
    (fun _ p x => degree p.2 x) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamilies.ThreeWiseDegree
    definition := none
    coordinates := #[0,2]
    readouts := #[{
      path := #["body","body","body","body","arg","body","fn","arg","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamilies.ThreeWiseDegree
