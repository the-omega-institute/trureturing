import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SetFamilies.FourWiseDeficit
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open Finset

private def family : Family 8 :=
  insert {0,1} (insert {2,3} (insert {4,5}
    (insert ∅ ((univ : Finset (Fin 8)).image fun x => {x}))))

private theorem mem_family {A : Finset (Fin 8)} :
    A ∈ family ↔ A = {0,1} ∨ A = {2,3} ∨ A = {4,5} ∨ A.card ≤ 1 := by
  have hsingleton : A ∈ insert ∅ ((univ : Finset (Fin 8)).image fun x => {x}) ↔ A.card ≤ 1 := by
    constructor
    · intro h
      rcases mem_insert.mp h with rfl | h
      · simp
      · obtain ⟨x,_,rfl⟩ := mem_image.mp h
        simp
    · intro h
      by_cases hz : A.card = 0
      · rw [card_eq_zero.mp hz]
        exact mem_insert_self _ _
      · obtain ⟨x,rfl⟩ := card_eq_one.mp (by omega : A.card = 1)
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ x))
  rw [family,mem_insert,mem_insert,mem_insert,hsingleton]

private theorem member_card {A : Finset (Fin 8)} (hA : A ∈ family) : A.card ≤ 2 := by
  rcases mem_family.mp hA with rfl|rfl|rfl|h <;> first | decide | omega

private theorem large_member_subset {A : Finset (Fin 8)} (hA : A ∈ family) (h : 2 ≤ A.card) :
    A ⊆ {0,1,2,3,4,5} := by
  rcases mem_family.mp hA with rfl|rfl|rfl|h' <;> first | decide | omega

private theorem admissible :
    covering family ∧ downset family ∧ unionDeficitAtLeast family 4 1 ∧
    unionDeficitAtLeast family 3 2 ∧ ¬ unionDeficitAtLeast family 3 3 ∧
    unionDeficitAtLeast family 2 4 := by
  have hsum {r : ℕ} (A : Fin r → Finset (Fin 8)) (hA : ∀ i, A i ∈ family) :
      ((univ : Finset (Fin r)).biUnion A).card ≤ 2*r := by
    calc
      _ ≤ ∑ i : Fin r, (A i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin r, 2 := sum_le_sum (fun i _ => member_card (hA i))
      _ = 2*r := by simp [Nat.mul_comm]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨{i},mem_family.mpr (Or.inr (Or.inr (Or.inr (by simp)))),mem_singleton_self i⟩
  · intro A hA B hBA
    by_cases hB : B.card ≤ 1
    · exact mem_family.mpr (Or.inr (Or.inr (Or.inr hB)))
    · have hc := member_card hA
      have hEq := eq_of_subset_of_card_le hBA (by omega)
      rwa [hEq]
  · intro A hA
    by_cases hlarge : ∀ i, 2 ≤ (A i).card
    · have hsub : univ.biUnion A ⊆ {0,1,2,3,4,5} := by
        intro x hx
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
        exact large_member_subset (hA i) (hlarge i) hi
      have hbound := card_le_card hsub
      have hc : ({0,1,2,3,4,5} : Finset (Fin 8)).card = 6 := by decide
      rw [hc] at hbound
      omega
    · push Not at hlarge
      obtain ⟨i,hi⟩ := hlarge
      have hbound : ∑ j : Fin 4, (A j).card < ∑ _j : Fin 4, 2 := by
        apply sum_lt_sum (fun j _ => member_card (hA j))
        exact ⟨i,mem_univ _,hi⟩
      have hle : (univ.biUnion A).card ≤ ∑ j : Fin 4, (A j).card := card_biUnion_le
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hbound
      omega
  · intro A hA
    have h := hsum A hA
    omega
  · intro h
    let A : Fin 3 → Finset (Fin 8) := ![{0,1},{2,3},{4,5}]
    have hA (i : Fin 3) : A i ∈ family := by fin_cases i <;> decide
    have hbd := h A hA
    have he : (univ.biUnion A).card=6 := by decide
    omega
  · intro A hA
    have h := hsum A hA
    omega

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

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ {n : ℕ} (F : Family n), covering F → downset F →
    unionDeficitAtLeast F 4 1 → unionDeficitAtLeast F 3 2 → ¬ unionDeficitAtLeast F 3 3 →
    unionDeficitAtLeast F 2 4 → ∃ x : Fin n, 32 * (show ℕ from R.readout () ⟨n,F⟩ x) < 2 ^ n

abbrev sourceScope := type_of% (@strict_minimum_degree)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

theorem actual_positive : arena.Law actual := source_bridge.mp (@strict_minimum_degree)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ p _ => (2 : ℕ)^p.1) (fun e => nomatch e)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hc,hd,h₄,h₃,h₃',h₂⟩ := admissible
  obtain ⟨x,hlt⟩ := h family hc hd h₄ h₃ h₃' h₂
  change 32*(2:ℕ)^8 < 2^8 at hlt
  norm_num at hlt

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_positive,rejected,rejected_law⟩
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
      (@strict_minimum_degree) (DependentFamily.Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.SetFamilies.FourWiseDeficit.strict_minimum_degree.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature
    (fun _ p x => degree p.2 x) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamilies.FourWiseDeficit
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body",
        "arg","body","fn","arg","arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit
