import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts
import Reg.Support.DependentFamily

/-! The quotient size in the balanced comparison count is sensitive to the input size. -/

namespace Reg.D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.SubsetProducts
open DicyclicSubsetParityRefutation
open _root_.D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def quotientSize : Realization signature :=
  realize signature (fun _ p m => m / p) (fun e => nomatch e)

def dicyclicSize : Realization signature :=
  realize signature (fun _ r m => m / 2 ^ (r + 1)) (fun e => nomatch e)

def rejectedSize : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev quotientArena.{u} : Arena where
  signature := signature
  Law R := ∀ {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    (C : Subgroup G) (hc : C ≤ Subgroup.center G) {p : ℕ} (_ : p.Prime)
    (_ : Nat.card C = p) (m : ℕ),
    letI : C.Normal := Subgroup.normal_of_le_center hc
    letI : DecidableEq (G ⧸ C) := Classical.decEq _
    (sumDominantCount G m ≡
      (if p ∣ m then sumDominantCount (G ⧸ C) (m / p) else 0) [MOD p]) ∧
    (differenceDominantCount G m ≡
      (if p ∣ m then differenceDominantCount (G ⧸ C) (m / p) else 0) [MOD p]) ∧
    (balancedCount G m ≡
      (if p ∣ m then balancedCount (G ⧸ C) (R.readout () p m) else 0) [MOD p])

abbrev dicyclicArena : Arena where
  signature := signature
  Law R := ∀ (q r m : ℕ) (hq : Odd q),
    letI : NeZero q := ⟨by rw [Nat.odd_iff] at hq; omega⟩
    (sumDominantCount (QuaternionGroup (2 ^ r * q)) m ≡
      (if 2 ^ (r + 1) ∣ m then sumDominantCount (DihedralGroup q) (m / 2 ^ (r + 1))
        else 0) [MOD 2]) ∧
    (differenceDominantCount (QuaternionGroup (2 ^ r * q)) m ≡
      (if 2 ^ (r + 1) ∣ m then differenceDominantCount (DihedralGroup q) (m / 2 ^ (r + 1))
        else 0) [MOD 2]) ∧
    (balancedCount (QuaternionGroup (2 ^ r * q)) m ≡
      (if 2 ^ (r + 1) ∣ m then balancedCount (DihedralGroup q) (R.readout () r m) else 0) [MOD 2])

private theorem balancedCount_zero (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    balancedCount G 0 = 1 := by
  rw [balancedCount, Finset.powersetCard_zero, Finset.filter_singleton]
  simp [productSet, rightQuotientSet]

private theorem balancedCount_of_card_lt (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (m : ℕ) (hm : Fintype.card G < m) : balancedCount G m = 0 := by
  have hempty : (Finset.univ : Finset G).powersetCard m = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hm)
  simp [balancedCount, hempty]

private theorem quotient_rejected.{u} : ¬ quotientArena.{u}.Law rejectedSize := by
  intro h
  let G := ULift.{u} (Multiplicative (ZMod 2))
  let C : Subgroup G := ⊤
  have hc : C ≤ Subgroup.center G := fun _ _ =>
    Subgroup.mem_center_iff.mpr (fun _ => mul_comm _ _)
  have hG : Fintype.card G = 2 := by simp [G, ZMod.card]
  have hC : Nat.card C = 2 := by
    rw [show C = ⊤ from rfl, Subgroup.card_top, Nat.card_eq_fintype_card, hG]
  have hbad := (h C hc Nat.prime_two hC 4).2.2
  have hzero : balancedCount G 4 = 0 := balancedCount_of_card_lt G 4 (by rw [hG]; decide)
  have hdiv : 2 ∣ (4 : ℕ) := by decide
  have hread : rejectedSize.readout () 2 4 = 0 := rfl
  rw [ite_eq_left hdiv, hread, hzero, balancedCount_zero] at hbad
  exact (by decide : ¬ 0 ≡ 1 [MOD 2]) hbad

private theorem dicyclic_rejected : ¬ dicyclicArena.Law rejectedSize := by
  intro h
  have hbad := (h 1 0 6 (by decide)).2.2
  have hzero : balancedCount (QuaternionGroup 1) 6 = 0 :=
    balancedCount_of_card_lt (QuaternionGroup 1) 6 (by rw [QuaternionGroup.card]; decide)
  change balancedCount (QuaternionGroup 1) 6 ≡ balancedCount (DihedralGroup 1) 0 [MOD 2] at hbad
  rw [hzero, balancedCount_zero] at hbad
  exact (by decide : ¬ 0 ≡ 1 [MOD 2]) hbad

def quotientFamily.{u} :
    Registration quotientArena.{u} (type_of% @central_quotient_comparison_counts.{u}) where
  actual := quotientSize
  bridge := Iff.rfl
  variation := ⟨@central_quotient_comparison_counts.{u}, rejectedSize, quotient_rejected.{u}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejectedSize, ?_, rfl, quotient_rejected.{u}⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨2, 0, 2, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def dicyclicFamily :
    Registration dicyclicArena (type_of% @dicyclic_comparison_counts) where
  actual := dicyclicSize
  bridge := Iff.rfl
  variation := ⟨dicyclic_comparison_counts, rejectedSize, dicyclic_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejectedSize, ?_, rfl, dicyclic_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨0, 0, 2, ?_⟩
    norm_num [dicyclicSize, realize]

def quotientRegistration.{u} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@central_quotient_comparison_counts.{u}) (Realization signature) Unit Unit := {
  unitName := `D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts.central_quotient_comparison_counts.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts.quotientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quotientArena.{u}⟩
  objectArena := .source ⟨quotientArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quotientArena.{u} ⟨quotientFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p m => m / p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def dicyclicRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dicyclic_comparison_counts) (Realization signature) Unit Unit := {
  unitName := `D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts.dicyclic_comparison_counts.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts.dicyclicFamily
  realizationSource := none
  generated := false
  arena := .source ⟨dicyclicArena⟩
  objectArena := .source ⟨dicyclicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source dicyclicArena ⟨dicyclicFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r m => m / 2 ^ (r + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts
