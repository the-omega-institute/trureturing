import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.FairDivision.PMMSSurplusSix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.FairDivision.PMMSSurplusSix

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.FairDivision.PMMSSurplusSix
open private A D part isolate isolate_true weight_pos cut_le_benchmark from
  D5.S3.Combinatorics.FairDivision.PMMSSurplusSix

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Nat Owners (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ k f => @allocationScore k f) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ k : Nat,
    (Fintype.card (Player k) = k + 3 ∧ Fintype.card (Item k) = k + 9) ∧
    (∀ i g, 0 < weight (k := k) i g ∧ weight i g ≤ maxWeight k) ∧
    (∃ i g, weight (k := k) i g = maxWeight k) ∧
    maxWeight k < 226 * (k + 3 - 2) ∧
    (∀ i : Player k, Function.Injective (weight i)) ∧
    (∀ i j : Player k, i ≠ j →
      ∃ g h : Item k, weight i g < weight i h ∧ weight j h < weight j g) ∧
    (realMatrix k).rank = Fintype.card (Player k) ∧
    ((∀ f : Owners k, R.readout () k f ≤ (78 : ℚ) / 79) ∧
      allocationScore (explicit k) = (78 : ℚ) / 79)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 0).2.2.2.2.2.2.2.1 (explicit 0)
  change (1 : ℚ) ≤ 78 / 79 at hbad
  norm_num at hbad

private def concentrated : Owners 0 := fun _ => D

private theorem concentrated_score : allocationScore concentrated ≤ 0 := by
  let first : Item 0 := .inl 0
  let second : Item 0 := .inl 1
  have hfirst : first ∈ bundle concentrated A ∪ bundle concentrated D := by
    simp [bundle, concentrated]
  have hsecond : second ∈ bundle concentrated A ∪ bundle concentrated D := by
    simp [bundle, concentrated]
  have hleft : 0 < part concentrated A D (isolate first) true := by
    rw [isolate_true concentrated A D hfirst]
    exact weight_pos A first
  have hright : 0 < part concentrated A D (isolate first) false := by
    have hmem : second ∈
        (bundle concentrated A ∪ bundle concentrated D).filter
          (fun g => isolate first g = false) := by
      exact Finset.mem_filter.mpr ⟨hsecond, by decide⟩
    exact (weight_pos A second).trans_le (by
      unfold part value
      exact Finset.single_le_sum (fun g _ => Nat.zero_le (weight A g)) hmem)
  have hbpos := (lt_min hleft hright).trans_le (cut_le_benchmark concentrated A D (isolate first))
  have hne : (A : Player 0) ≠ D := by decide
  have hown : value A (bundle concentrated A) = 0 := by
    have hempty : bundle concentrated A = ∅ := by
      ext g
      simp [bundle, concentrated, hne.symm]
    rw [hempty, value, Finset.sum_empty]
  refine (Finset.inf'_le (f := fun p : Player 0 × Player 0 => pairScore concentrated p.1 p.2)
    (Finset.mem_univ (A, D))).trans ?_
  rw [pairScore, ite_eq_right (not_or.mpr ⟨hne, hbpos.ne'⟩), hown]
  rw [Nat.cast_zero, zero_div]
  exact min_le_right _ _

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, concentrated, explicit 0, ?_⟩
  change allocationScore concentrated ≠ allocationScore (explicit 0)
  rw [(surplus_six_family 0).2.2.2.2.2.2.2.2]
  exact ne_of_lt (concentrated_score.trans_lt (by norm_num))

def source_registration : Registration arena (type_of% @surplus_six_family) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨surplus_six_family, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@surplus_six_family) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.surplus_six_family.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k f => @allocationScore k f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FairDivision.PMMSSurplusSix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "fn", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.FairDivision.PMMSSurplusSix
