import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SetFamilies.FourWiseHole

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamilies.FourWiseHole

open LeanInformationAudit Finset
open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit
open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseHole
open _root_.D5.S3.ConceptDynamics.InformationEscape

private def singletonFamily : Family 5 :=
  insert ∅ ((univ : Finset (Fin 5)).image singleton)

private theorem mem_singletonFamily {A : Finset (Fin 5)} :
    A ∈ singletonFamily ↔ A.card≤1 := by
  constructor
  · intro h
    rcases mem_insert.mp h with rfl|h
    · simp
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      simp
  · intro h
    by_cases h0 : A.card=0
    · rw [card_eq_zero.mp h0]
      exact mem_insert_self _ _
    · obtain ⟨x,rfl⟩ := card_eq_one.mp (by omega : A.card=1)
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ x))

private theorem admissible :
    covering singletonFamily ∧ downset singletonFamily ∧
    unionDeficitAtLeast singletonFamily 4 1 ∧
    (∃ H : Finset (Fin 5), H.card=3 ∧ ∀ A∈singletonFamily, (A∩H).card≤1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    exact ⟨{x},mem_singletonFamily.mpr (by simp),mem_singleton_self _⟩
  · intro A hA B hBA
    exact mem_singletonFamily.mpr ((card_le_card hBA).trans (mem_singletonFamily.mp hA))
  · intro A hA
    have h : (univ.biUnion A).card ≤ ∑ _j : Fin 4, 1 :=
      card_biUnion_le.trans (sum_le_sum (fun j _ => mem_singletonFamily.mp (hA j)))
    simp at h
    omega
  · refine ⟨{0,1,2},by decide,fun A hA => ?_⟩
    exact (card_le_card inter_subset_left).trans (mem_singletonFamily.mp hA)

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
  Law R := ∀ {n : ℕ} (F : Family n), covering F → downset F → unionDeficitAtLeast F 4 1 →
    (∃ H : Finset (Fin n), H.card=3 ∧ ∀ A∈F, (A∩H).card≤1) →
    (∃ x : Fin n, 32*(show ℕ from R.readout () ⟨n,F⟩ x)≤2^n) ∧
      (((∃ x : Fin n, 32*degree F x=2^n) ∧ (∀ x : Fin n, 2^n≤32*degree F x)) ↔
        ∃ Z : Finset (Fin n), Z.card=5 ∧ F=braceDaykin Z)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hc,hd,hu,hh⟩ := admissible
  obtain ⟨x,hbad⟩ := (h singletonFamily hc hd hu hh).1
  change 32*(2:ℕ)^5≤2^5 at hbad
  norm_num at hbad

abbrev sourceScope := type_of% (@minimum_degree_of_three_point_hole)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minimum_degree_of_three_point_hole,rejected,rejected_law⟩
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
      (@minimum_degree_of_three_point_hole) (DependentFamily.Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.SetFamilies.FourWiseHole.minimum_degree_of_three_point_hole.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamilies.FourWiseHole.familyRegistration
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
    owner := `D5.S3.Combinatorics.SetFamilies.FourWiseHole
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","arg","arg","body","fn","arg","arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamilies.FourWiseHole
