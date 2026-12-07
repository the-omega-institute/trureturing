import D5.S3.FiniteGroups.NormalSubgroupOrders.NilpotentOrders
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Reg.Support.DependentFamily

/-! The conclusion's order argument must recover the order supplied by the hypothesis. -/

namespace Reg.D5.S3.FiniteGroups.NormalSubgroupOrders.NilpotentOrders

open _root_.D5.S3.FiniteGroups.NormalSubgroupOrders
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 0 < n → DasAntecedent n → DasConclusion (R.readout () () n)

private theorem antecedent_six : DasAntecedent 6 := by
  have horder : Nat.card (DihedralGroup 3) = 6 := DihedralGroup.nat_card
  let : Nontrivial (DihedralGroup 3) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [horder]; decide)
  refine ⟨⟨DihedralGroup 3, inferInstance, inferInstance⟩, horder, fun h => ?_⟩
  let := h
  exact Group.IsNilpotent.center_ne_bot (DihedralGroup 3)
    (DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨G, hcard, hcyclic, _⟩ := h 6 (by decide) antecedent_six
  have : Subsingleton G.Carrier := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact hcyclic isCyclic_of_subsingleton

private theorem rejected_sensitivity (A : Arena) (hA : A.signature = signature)
    (failure : ¬ A.Law (hA.symm ▸ rejected)) :
    Sensitivity A (hA.symm ▸ actual) := by
  cases A
  cases hA
  constructor
  · intro i
    refine ⟨rejected, ?_, rfl, failure⟩
    intro j hj
    exact (hj (Subsingleton.elim j i)).elim
  · intro e
    exact nomatch e

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 1, 6, ?_⟩
  change (1 : ℕ) ≠ 6
  decide

def family : Registration arena (type_of% das_problem_7_1_sufficiency) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨das_problem_7_1_sufficiency, rejected, rejected_law⟩
  sensitivity := rejected_sensitivity arena rfl rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    das_problem_7_1_sufficiency
    (Realization signature) Type Unit where
  unitName := `D5.S3.FiniteGroups.NormalSubgroupOrders.das_problem_7_1_sufficiency.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.NormalSubgroupOrders.NilpotentOrders.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.NormalSubgroupOrders.NilpotentOrders
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev congruenceArena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 0 < n → DasAntecedent n → HasPrimeCongruence (R.readout () () n)

private theorem rejected_congruence_law : ¬ congruenceArena.Law rejected := by
  intro h
  obtain ⟨_, q, _, _, hq, _, hd, _, _, _⟩ := h 6 (by decide) antecedent_six
  exact hq.not_dvd_one hd

def congruenceFamily : Registration congruenceArena (type_of% pakianathan_shankar_bridge) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pakianathan_shankar_bridge, rejected, rejected_congruence_law⟩
  sensitivity := rejected_sensitivity congruenceArena rfl rejected_congruence_law
  dependence := actual_dependence

def congruenceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    pakianathan_shankar_bridge (Realization signature) Type Unit where
  unitName := `D5.S3.FiniteGroups.NormalSubgroupOrders.pakianathan_shankar_bridge.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.NormalSubgroupOrders.NilpotentOrders.congruenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨congruenceArena⟩
  objectArena := .source ⟨congruenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source congruenceArena ⟨congruenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.NormalSubgroupOrders.NilpotentOrders
    definition := some {
      owner := `D5.S3.FiniteGroups.NormalSubgroupOrders.NilpotentOrders
      name := `D5.S3.FiniteGroups.NormalSubgroupOrders.PakianathanShankarBridge
      path := #[] }
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev witnessArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 0 < n → HasPrimeCongruence n →
    Nonempty (PrimeWitness (R.readout () () n))

private theorem rejected_witness_law : ¬ witnessArena.Law rejected := by
  intro h
  have hw := h (n := 6) (by decide)
    (pakianathan_shankar_bridge 6 (by decide) antecedent_six)
  change Nonempty (PrimeWitness 1) at hw
  obtain ⟨w⟩ := hw
  apply w.hq.not_dvd_one
  apply (congrArg (fun m : ℕ => w.q ∣ m) w.order_eq).mpr
  exact Nat.dvd_mul_right_of_dvd
    (Nat.dvd_mul_left_of_dvd (dvd_pow_self w.q w.hb.ne') _) _

def witnessFamily : Registration witnessArena (type_of% @prime_witness_of_congruence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prime_witness_of_congruence, rejected, rejected_witness_law⟩
  sensitivity := rejected_sensitivity witnessArena rfl rejected_witness_law
  dependence := actual_dependence

def witnessRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@prime_witness_of_congruence) (Realization signature) Type Unit where
  unitName := `D5.S3.FiniteGroups.NormalSubgroupOrders.prime_witness_of_congruence.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.NormalSubgroupOrders.NilpotentOrders.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena⟩
  objectArena := .source ⟨witnessArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.NormalSubgroupOrders.NilpotentOrders
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.NormalSubgroupOrders.NilpotentOrders
