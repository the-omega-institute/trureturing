import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit

open LeanInformationAudit Finset
open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit
open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit
open _root_.D5.S3.ConceptDynamics.InformationEscape

private def singletonFamily : Family 6 :=
  (univ : Finset (Fin 6)).image singleton

private theorem admissible :
    covering singletonFamily ∧ unionDeficitAtLeast singletonFamily 4 1 ∧
      unionDeficitAtLeast singletonFamily 3 3 := by
  have single_card {A : Finset (Fin 6)} (hA : A ∈ singletonFamily) : A.card = 1 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    simp
  have card_bound {r : ℕ} (A : Fin r → Finset (Fin 6))
      (hA : ∀ j, A j ∈ singletonFamily) : (univ.biUnion A).card ≤ r := by
    calc
      _ ≤ ∑ j : Fin r, (A j).card := card_biUnion_le
      _ = r := by simp [single_card (hA _)]
  refine ⟨?_,?_,?_⟩
  · intro x
    exact ⟨{x},mem_image_of_mem _ (mem_univ x),mem_singleton_self _⟩
  · intro A hA
    have h := card_bound A hA
    omega
  · intro A hA
    have h := card_bound A hA
    omega

@[reducible] def signature : DependentFamily.Signature where
  Params := Σ n : ℕ, Family n
  State p := Fin p.1
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ p x => degree p.2 x) (fun e => nomatch e)

private def rejectedAt (i : Bool) : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun j p x => if j = i then (2 : ℕ)^p.1 else degree p.2 x)
    (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 1 ≤ n → ∀ F : Family n, covering F →
    unionDeficitAtLeast F 4 1 → unionDeficitAtLeast F 3 3 →
    ∃ x : Fin n, ((show ℕ from R.readout false ⟨n,F⟩ x) : ℝ) ≤
        (7/4) * (1 - Real.sqrt (7/32)) * ((2 : ℝ)^n / 32) ∧
      ((show ℕ from R.readout true ⟨n,F⟩ x) : ℝ) < (932/1000) * ((2 : ℝ)^n / 32)

private theorem rejected_law (i : Bool) : ¬ arena.Law (rejectedAt i) := by
  intro h
  obtain ⟨hc,h4,h3⟩ := admissible
  obtain ⟨x,hFirst,hSecond⟩ := h (by decide : 1 ≤ 6) singletonFamily hc h4 h3
  cases i
  · change (Nat.cast ((2 : ℕ)^6) : ℝ) ≤
      (7/4) * (1 - Real.sqrt (7/32)) * ((2 : ℝ)^6/32) at hFirst
    norm_num at hFirst
    have hRoot : 0 ≤ Real.sqrt (7 : ℝ) / Real.sqrt (32 : ℝ) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith only [hFirst,hRoot]
  · change (Nat.cast ((2 : ℕ)^6) : ℝ) < (932/1000) * ((2 : ℝ)^6/32) at hSecond
    norm_num at hSecond

abbrev sourceScope := type_of% (@minimum_degree_of_large_triple_deficit)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minimum_degree_of_large_triple_deficit, rejectedAt false, rejected_law false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejectedAt i, ?_, rfl, rejected_law i⟩
      intro j hji
      funext p x
      simp only [rejectedAt, actual, DependentFamily.realize]
      split
      · contradiction
      · rfl
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨2,{{0}}⟩,(0 : Fin 2),(1 : Fin 2),?_⟩
    change degree ({{0}} : Family 2) 0 ≠ degree ({{0}} : Family 2) 1
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@minimum_degree_of_large_triple_deficit) (DependentFamily.Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit.minimum_degree_of_large_triple_deficit.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit.familyRegistration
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
    owner := `D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit
    definition := none
    coordinates := #[0,2]
    readouts := #[
      { path := #["body","body","body","body","body","body","arg","body","fn","arg","fn","arg","arg"]
        stateBinder := 6, functionOperand := false, stateOperand := none, booleanPredicate := false },
      { path := #["body","body","body","body","body","body","arg","body","arg","fn","arg","arg"]
        stateBinder := 6, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit
