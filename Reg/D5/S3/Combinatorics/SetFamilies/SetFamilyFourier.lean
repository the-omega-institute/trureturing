import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SetFamilies.SetFamilyFourier

set_option autoImplicit false

open LeanInformationAudit Finset
open D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family unionDeficitAtLeast degree)
open D5.S3.Combinatorics.SetFamilies.SetFamilyFourier (quartic_degree_inequality)
open D5.S3.ConceptDynamics.InformationEscape

namespace Reg.D5.S3.Combinatorics.SetFamilies.SetFamilyFourier

private def witness : Family 2 := {∅, {0}}

private theorem mem_witness {A : Finset (Fin 2)} : A ∈ witness ↔ A ⊆ {0} := by
  have he : ({0} : Finset (Fin 2)).powerset = witness := by decide
  simpa only [← he,mem_powerset]

private theorem witness_down : ∀ A ∈ witness, ∀ B ⊆ A, B ∈ witness :=
  fun _ hA _ hB => mem_witness.mpr (hB.trans (mem_witness.mp hA))

private theorem witness_union : unionDeficitAtLeast witness 4 1 := by
  intro A hA
  have h := card_le_card (s := (univ : Finset (Fin 4)).biUnion A) (t := ({0} : Finset (Fin 2)))
    (by intro x hx; obtain ⟨i,_,hxi⟩ := mem_biUnion.mp hx; exact mem_witness.mp (hA i) hxi)
  simp only [card_singleton] at h
  omega

private theorem witness_min : ∀ x, degree witness (1 : Fin 2) ≤ degree witness x := by
  decide

private def signature : DependentFamily.Signature where
  Params := Σ n : ℕ, Family n
  State p := Fin p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ p x => degree p.2 x) (fun e => nomatch e)

private def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => (1 : ℕ)) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {F : Family n} {x : Fin n},
    (∀ A ∈ F, ∀ B ⊆ A, B ∈ F) → unionDeficitAtLeast F 4 1 →
    (∀ i, degree F x ≤ degree F i) →
    (F.card : ℝ)^4 ≤ ((2:ℝ)^n * F.card / 2) *
      (F.card - 2*((show ℕ from R.readout () ⟨n,F⟩ x) : ℝ))^2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (n := 2) (F := witness) (x := 1) witness_down witness_union witness_min
  change (2:ℝ)^4 ≤ ((2:ℝ)^2 * (2 : ℕ) / 2) * (2 - 2*(1:ℕ))^2 at bad
  norm_num at bad

abbrev sourceScope := type_of% (@quartic_degree_inequality)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quartic_degree_inequality,rejected,rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected,?_,rfl,rejected_law⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨2,witness⟩,(0 : Fin 2),(1 : Fin 2),?_⟩
    change degree witness 0 ≠ degree witness 1
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@quartic_degree_inequality) (DependentFamily.Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.SetFamilies.SetFamilyFourier.quartic_degree_inequality.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamilies.SetFamilyFourier.familyRegistration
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
    owner := `D5.S3.Combinatorics.SetFamilies.SetFamilyFourier
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","arg","arg","fn","arg","arg","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamilies.SetFamilyFourier
