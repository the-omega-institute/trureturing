import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source audit of the majority-rounded set in the rank-four rounding bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators symmDiff

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ n : ℕ, Fin 4 → Ambient n)
    (fun p => Finset (Ambient p.1)) (fun p => Finset (Ambient p.1))

def actual : Realization signature :=
  realize signature (fun _ p B => majorityRound (Submodule.span F (Set.range p.2)) B)
    (fun e => nomatch e)

private def singleton : Realization signature :=
  realize signature (fun _ _ _ => {0}) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
      (_hf : LinearIndependent F f),
    let H := Submodule.span F (Set.range f)
    let C := R.readout () ⟨n, f⟩ B
    Nat.card H = 81 ∧ 81 ∣ C.card ∧
      (B ∆ C).card ≤ ∑ i, (B.card - shiftCount B (f i))

private theorem singleton_fails : ¬ arena.Law singleton := by
  intro h
  have hdvd := (h ∅ (Pi.basisFun F (Fin 4)) (Pi.basisFun F (Fin 4)).linearIndependent).2.1
  change 81 ∣ ({0} : Finset (Ambient 4)).card at hdvd
  norm_num at hdvd

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let f : Fin 4 → Ambient 1 := fun _ => 0
  refine ⟨⟨1, f⟩, {0}, ∅, ?_⟩
  have hspan : Submodule.span F (Set.range f) = ⊥ := by simp [f]
  change majorityRound (Submodule.span F (Set.range f)) {0} ≠
    majorityRound (Submodule.span F (Set.range f)) ∅
  rw [hspan]
  intro heq
  have hmem : (0 : Ambient 1) ∈ majorityRound ⊥ {0} := by
    simp [majorityRound, Finset.filter_singleton]
  have hnot : (0 : Ambient 1) ∉ majorityRound ⊥ ∅ := by
    simp [majorityRound]
  exact hnot (heq ▸ hmem)

def family : Registration arena (type_of% (@rankFour_majority_rounding_le_basis_loss)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rankFour_majority_rounding_le_basis_loss, singleton, singleton_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual singleton
    singleton_fails
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rankFour_majority_rounding_le_basis_loss) (Realization signature) Unit Unit where
  unitName :=
    `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.rankFour_majority_rounding_le_basis_loss.__information_unit
  realizationName :=
    `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p B => majorityRound (Submodule.span F (Set.range p.2)) B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def universal : Realization signature :=
  realize signature (fun _ _ _ => Finset.univ) (fun e => nomatch e)

def arenaEditCap : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
      (_hf : LinearIndependent F f) {q : ℕ},
    13 ≤ q → q ≤ 15 → q = min (B.card % 81) (81 - B.card % 81) →
    (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (q - 1) →
    let H := Submodule.span F (Set.range f)
    let C := R.readout () ⟨n, f⟩ B
    max (B \ C).card (C \ B).card ≤ (if q = 13 then 21 else if q = 14 then 24 else 28)

private theorem exists_basis_loss_budget_set {t : ℕ} (ht : 5 ≤ t) (ht' : t ≤ 81) :
    let f : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)
    ∃ B : Finset (Ambient 4), B.card = t ∧
      (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (t - 1) := by
  classical
  let f : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)
  let E : Finset (Ambient 4) := insert 0 (Finset.univ.image f)
  have hE : E.card ≤ t := by
    have hi := Finset.card_insert_le 0 (Finset.univ.image f)
    have hj : (Finset.univ.image f).card ≤ 4 := Finset.card_image_le.trans_eq (by simp)
    exact (hi.trans (Nat.add_le_add_right hj 1)).trans ht
  have hgrid : Fintype.card (Ambient 4) = 81 := by simp [ZMod.card]
  obtain ⟨B, hEB, _, hB⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ E) hE (by simpa only [Finset.card_univ, hgrid] using ht')
  have hcost : (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (t - 1) := by
    calc
      _ ≤ ∑ _ : Fin 4, (t - 1) := Finset.sum_le_sum fun i _ => by
        have hpos : 1 ≤ shiftCount B (f i) := by
          apply Finset.one_le_card.mpr
          refine ⟨0, Finset.mem_filter.mpr ⟨hEB (Finset.mem_insert_self _ _), ?_⟩⟩
          simpa only [add_zero] using
            hEB (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i)))
        omega
      _ = _ := by simp
  exact ⟨B, hB, hcost⟩

private theorem universal_fails_editCap : ¬ arenaEditCap.Law universal := by
  intro h
  let f : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)
  have hf : LinearIndependent F f := (Pi.basisFun F (Fin 4)).linearIndependent
  obtain ⟨B, hB, hcost⟩ := exists_basis_loss_budget_set (t := 13) (by decide) (by decide)
  have hcap := h B f hf (q := 13) (by decide) (by decide) (by rw [hB]; decide) hcost
  change max (B \ Finset.univ).card (Finset.univ \ B).card ≤ 21 at hcap
  have hgrid : Fintype.card (Ambient 4) = 81 := by simp [ZMod.card]
  rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, hgrid, hB] at hcap
  exact (not_le_of_gt (by decide : 21 < 81 - 13)) ((le_max_right _ _).trans hcap)

def familyEditCap : Registration arenaEditCap (type_of% (@rankFour_majority_rounding_edit_cap)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rankFour_majority_rounding_edit_cap, universal, universal_fails_editCap⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaEditCap.Law actual universal
    universal_fails_editCap
  dependence := dependence

def auditEditCap : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rankFour_majority_rounding_edit_cap) (Realization signature) Unit Unit where
  unitName :=
    `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.rankFour_majority_rounding_edit_cap.__information_unit
  realizationName :=
    `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy.familyEditCap
  realizationSource := none
  generated := false
  arena := .source ⟨arenaEditCap⟩
  objectArena := .source ⟨arenaEditCap⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaEditCap ⟨familyEditCap⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p B => majorityRound (Submodule.span F (Set.range p.2)) B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaSixteenToSeventeen : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
      (_hf : LinearIndependent F f) {q : ℕ},
    16 ≤ q → q ≤ 17 → q = min (B.card % 81) (81 - B.card % 81) →
    (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (q - 1) →
    let r := B.card % 81
    let C := R.readout () ⟨n, f⟩ B
    let x := max (B \ C).card (C \ B).card
    let y := min (B \ C).card (C \ B).card
    x = y + q ∧ (if q = 16 then y ≤ 14 else y ≤ 16 ∨ y = 18) ∧
      ((r = q ∧ (B \ C).card = (C \ B).card + q) ∨
       (r = 81 - q ∧ (C \ B).card = (B \ C).card + q))

private theorem universal_fails_sixteen_to_seventeen : ¬ arenaSixteenToSeventeen.Law universal := by
  intro h
  let f : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)
  have hf : LinearIndependent F f := (Pi.basisFun F (Fin 4)).linearIndependent
  obtain ⟨B, hB, hcost⟩ := exists_basis_loss_budget_set (t := 16) (by decide) (by decide)
  have hsign := (h B f hf (q := 16) (by decide) (by decide) (by rw [hB]; decide) hcost).2.2
  change (B.card % 81 = 16 ∧ (B \ Finset.univ).card = (Finset.univ \ B).card + 16) ∨
    (B.card % 81 = 65 ∧ (Finset.univ \ B).card = (B \ Finset.univ).card + 16) at hsign
  simp only [hB, show 16 % 81 = 16 by decide, true_and, show ¬ (16 = 65) by decide,
    false_and, or_false, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ B),
    Finset.card_empty] at hsign
  omega

def familySixteenToSeventeen :
    Registration arenaSixteenToSeventeen (type_of% (@rankFour_majority_rounding_sixteen_to_seventeen)) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@rankFour_majority_rounding_sixteen_to_seventeen, universal, universal_fails_sixteen_to_seventeen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaSixteenToSeventeen.Law
    actual universal universal_fails_sixteen_to_seventeen
  dependence := dependence

def auditSixteenToSeventeen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rankFour_majority_rounding_sixteen_to_seventeen) (Realization signature) Unit Unit where
  unitName :=
    `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.rankFour_majority_rounding_sixteen_to_seventeen.__information_unit
  realizationName :=
    `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy.familySixteenToSeventeen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaSixteenToSeventeen⟩
  objectArena := .source ⟨arenaSixteenToSeventeen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaSixteenToSeventeen ⟨familySixteenToSeventeen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p B => majorityRound (Submodule.span F (Set.range p.2)) B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private noncomputable local instance submoduleFintype {n : ℕ}
    (H : Submodule F (Ambient n)) : Fintype H := Fintype.ofFinite H

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.FiberOccupancy
  (profileFour) in
def arenaEditFiberProfile : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
      (_hf : LinearIndependent F f),
    let H := Submodule.span F (Set.range f)
    let C := R.readout () ⟨n, f⟩ B
    let e := (coordinates H).toAddEquiv
    let x := fun w => (productFiber e (B \ C) w).card
    let y := fun w => (productFiber e (C \ B) w).card
    (∀ w,
      let D := productFiber e B w
      let m := min D.card Dᶜ.card
      ((x w = m ∧ y w = 0) ∨ (x w = 0 ∧ y w = m)) ∧
      x w + y w ≤ 40 ∧
      profileFour (x w) + profileFour (y w) ≤
        ∑ i, (D.card - shiftCount D (⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩ : H))) ∧
    (∑ w, profileFour (x w)) + (∑ w, profileFour (y w)) ≤
      ∑ i, (B.card - shiftCount B (f i))

private theorem universal_fails_editFiberProfile : ¬ arenaEditFiberProfile.Law universal := by
  intro h
  let f : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)
  let H := Submodule.span F (Set.range f)
  let e := (coordinates H).toAddEquiv
  have hf : LinearIndependent F f := (Pi.basisFun F (Fin 4)).linearIndependent
  have hcard : Fintype.card H = 81 := by
    rw [Fintype.card_congr (Module.Basis.span hf).equivFun.toEquiv]
    simp
  have hc := ((h ∅ f hf).1 0).2.1
  change (productFiber e (∅ \ Finset.univ) 0).card +
    (productFiber e (Finset.univ \ ∅) 0).card ≤ 40 at hc
  have hfull : productFiber e (Finset.univ \ ∅) 0 = Finset.univ := by
    ext p
    simp [mem_productFiber]
  rw [hfull, Finset.card_univ, hcard] at hc
  omega

def familyEditFiberProfile :
    Registration arenaEditFiberProfile (type_of% (@rankFour_edit_fiber_profile)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rankFour_edit_fiber_profile, universal, universal_fails_editFiberProfile⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaEditFiberProfile.Law
    actual universal universal_fails_editFiberProfile
  dependence := dependence

def auditEditFiberProfile : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rankFour_edit_fiber_profile) (Realization signature) Unit Unit where
  unitName :=
    `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.rankFour_edit_fiber_profile.__information_unit
  realizationName :=
    `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy.familyEditFiberProfile
  realizationSource := none
  generated := false
  arena := .source ⟨arenaEditFiberProfile⟩
  objectArena := .source ⟨arenaEditFiberProfile⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaEditFiberProfile ⟨familyEditFiberProfile⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p B => majorityRound (Submodule.span F (Set.range p.2)) B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Readout

export FiberOccupancy (dependence)

end Readout

end Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
