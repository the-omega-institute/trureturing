import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThreeWrapped
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThreeWrapped

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset Module
open scoped BigOperators
attribute [local instance] CappedAxes.submoduleFintype

private def height : Ambient 5 →ₗ[F] F := LinearMap.proj 4
private def kernel : Submodule F (Ambient 5) := height.ker
private noncomputable abbrev Complement := (Submodule.exists_isCompl kernel).choose

private theorem height_coordinates (v : Ambient 5) :
    height v = height (coordinates kernel v).2.val := by
  let e := coordinates kernel
  have he : v = (e v).1.val + (e v).2.val := by
    change v = e.symm (e v)
    exact (e.symm_apply_apply v).symm
  have hz : height (e v).1.val = 0 := (e v).1.property
  calc
    height v = height ((e v).1.val + (e v).2.val) := congrArg height he
    _ = height (e v).2.val := by rw [map_add, hz, zero_add]

private noncomputable def complementHeight : Complement ≃ F :=
  Equiv.ofBijective (fun c : Complement => height c.val) (by
    constructor
    · intro c d heq
      change height c.val = height d.val at heq
      have hk : (c - d).val ∈ kernel := by
        change height (c.val - d.val) = 0
        rw [map_sub, heq, sub_self]
      have hm : (c - d).val ∈ kernel ⊓ Complement := ⟨hk, (c - d).property⟩
      rw [(Submodule.exists_isCompl kernel).choose_spec.inf_eq_bot, Submodule.mem_bot] at hm
      exact sub_eq_zero.mp (Subtype.ext hm)
    · intro z
      let v : Ambient 5 := fun _ => z
      exact ⟨(coordinates kernel v).2, (height_coordinates v).symm⟩)

private theorem fiber_card (S : Finset (Ambient 5)) (c : Complement) :
    (productFiber (coordinates kernel).toAddEquiv S c).card =
      (S.filter fun v => height v = complementHeight c).card := by
  classical
  let e := coordinates kernel
  apply Finset.card_bij (fun p _ => e.symm (p, c))
  · intro p hp
    have hmem := (mem_productFiber e.toAddEquiv S c p).mp hp
    have he : e (e.symm (p, c)) = (p, c) := e.apply_symm_apply _
    simp only [mem_filter]
    exact ⟨hmem, (height_coordinates (e.symm (p, c))).trans
      (congrArg (fun x : kernel × Complement => height x.2.val) he)⟩
  · intro p _ q _ h
    exact congrArg Prod.fst (e.symm.injective h)
  · intro v hv
    obtain ⟨hv, hh⟩ := Finset.mem_filter.mp hv
    have hc : (e v).2 = c := complementHeight.injective ((height_coordinates v).symm.trans hh)
    have he : ((e v).1, c) = e v := Prod.ext rfl hc.symm
    refine ⟨(e v).1, (mem_productFiber e.toAddEquiv S c _).mpr ?_, ?_⟩
    · change e.symm ((e v).1, c) ∈ S
      rw [he, e.symm_apply_apply]
      exact hv
    · rw [he, e.symm_apply_apply]

/-- Encode the lines parallel to coordinate zero in each height section. -/
private def lineIndex (v : Ambient 5) : ℕ :=
  (v 1).val + 3 * (v 2).val + 9 * (v 3).val

private def section27 (v : Ambient 5) : Prop :=
  (lineIndex v < 9 ∧ (v 0).val < 2) ∨ (9 ≤ lineIndex v ∧ lineIndex v < 12)

private instance (v : Ambient 5) : Decidable (section27 v) := by
  unfold section27
  infer_instance

private def section4 (v : Ambient 5) : Prop :=
  (lineIndex v = 1 ∧ (v 0).val < 2) ∨
    ((lineIndex v = 2 ∨ lineIndex v = 3) ∧ v 0 = 0)

private instance (v : Ambient 5) : Decidable (section4 v) := by
  unfold section4
  infer_instance

private def cap21Set : Finset (Ambient 5) := univ.filter fun v =>
  if height v = 2 then section4 v else section27 v

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem cap21_card : cap21Set.card = 58 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem cap21_height_card (z : F) :
    (cap21Set.filter fun v => height v = z).card = if z = 2 then 4 else 27 := by
  revert z
  decide +kernel

private theorem empty_fiber_card {n : ℕ} (H : Submodule F (Ambient n))
    (c : (Submodule.exists_isCompl H).choose) :
    (productFiber (coordinates H).toAddEquiv (∅ : Finset (Ambient n)) c).card = 0 := by
  classical
  simp [productFiber]

noncomputable section

namespace Cap21

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ n : ℕ, Submodule F (Ambient n)) (fun p => Ambient p.1) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ p a => @decide (a ∈ p.2) (Classical.propDecidable _))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {H : Submodule F (Ambient n)}
    (X Y : Finset (Ambient n)) (a : Ambient n)
    (_hwrap : X.card = 58 + Y.card) (_hedit : X.card + Y.card ≤ 84)
    (_hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40 ∧
      (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (_hcost : (∑ w, cappedProfile (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, cappedProfile (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 84)
    (_hlow : X.card - shiftCount X a ≤ 22), R.readout () ⟨n, H⟩ a = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hcap : ∀ c : Complement,
      (productFiber (coordinates kernel).toAddEquiv cap21Set c).card ≤ 40 ∧
      (productFiber (coordinates kernel).toAddEquiv ∅ c).card ≤ 40 := by
    intro c
    rw [fiber_card, cap21_height_card, empty_fiber_card]
    split <;> decide
  have hcost : (∑ c : Complement,
      cappedProfile (productFiber (coordinates kernel).toAddEquiv cap21Set c).card) +
      (∑ c : Complement,
        cappedProfile (productFiber (coordinates kernel).toAddEquiv ∅ c).card) = 84 := by
    simp only [fiber_card, cap21_height_card, empty_fiber_card,
      show cappedProfile 0 = 0 by rfl, sum_const_zero, add_zero]
    rw [Fintype.sum_equiv complementHeight _ (fun z => cappedProfile (if z = 2 then 4 else 27))
      (fun _ => rfl)]
    decide +kernel
  have hfalse := @h 5 kernel cap21Set ∅ 0 (by simp [cap21_card])
    (by simp [cap21_card]) hcap hcost.le (by simp)
  exact Bool.noConfusion hfalse

def family : Registration arena (type_of% (@cap21_wrapped_no_transverse)) where
  actual := actual
  bridge := by simp only [arena, actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq]
    using @cap21_wrapped_no_transverse, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    let a : Ambient 5 := fun _ => 1
    have ha : a ∉ kernel := by
      change (1 : F) ≠ 0
      decide
    refine ⟨⟨5, kernel⟩, (0 : Ambient 5), a, ?_⟩
    simp [actual, realize, ha]
    exact fun h => Bool.noConfusion h

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cap21_wrapped_no_transverse) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.cap21_wrapped_no_transverse.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThreeWrapped.Cap21.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p a => @decide (a ∈ p.2) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThreeWrapped
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms Cap21.family
#print axioms Cap21.registration

end Cap21

end

private def section26 (v : Ambient 5) : Prop :=
  section27 v ∧ ¬ (lineIndex v = 0 ∧ v 0 = 1)

private instance (v : Ambient 5) : Decidable (section26 v) := by
  unfold section26
  infer_instance

private def section5 (v : Ambient 5) : Prop :=
  section4 v ∨ (lineIndex v = 0 ∧ v 0 = 0)

private instance (v : Ambient 5) : Decidable (section5 v) := by
  unfold section5
  infer_instance

private def roundSet : Finset (Ambient 5) := univ.filter fun v =>
  if height v = 0 then section27 v else if height v = 1 then section26 v else section5 v

private def markedBasis (i : Fin 4) : Ambient 5 := Pi.single (Fin.castSucc i) 1
private def outsideShift : Ambient 5 := Pi.single 4 1

private def horizontalShifts : Finset (Ambient 5) := univ.filter fun v =>
  height v = 0 ∧ (lineIndex v < 8 ∨ lineIndex v = 9)

private def roundShifts : Finset (Ambient 5) := insert outsideShift horizontalShifts

private theorem markedBasis_eq (i : Fin 4) :
    markedBasis i = Pi.basisFun F (Fin 5) (Fin.castSucc i) :=
  (Pi.basisFun_apply F (Fin 5) _).symm

private theorem markedBasis_independent : LinearIndependent F markedBasis := by
  have he : markedBasis = (Pi.basisFun F (Fin 5)) ∘ Fin.castSucc := funext markedBasis_eq
  rw [he]
  exact (Pi.basisFun F (Fin 5)).linearIndependent.comp Fin.castSucc (Fin.castSucc_injective 4)

private theorem markedBasis_span : Submodule.span F (Set.range markedBasis) = kernel := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change height (markedBasis i) = 0
    fin_cases i <;> decide +kernel
  · intro v hv
    have hlast : v (Fin.last 4) = 0 := hv
    have he : ∑ i : Fin 4, v (Fin.castSucc i) • markedBasis i = v := by
      have h := (Pi.basisFun F (Fin 5)).sum_repr v
      rw [Fin.sum_univ_castSucc] at h
      simpa only [Pi.basisFun_repr, hlast, zero_smul, add_zero, markedBasis_eq] using h
    rw [← he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem round_card : roundSet.card = 58 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem round_height_card (z : F) :
    (roundSet.filter fun v => height v = z).card =
      if z = 0 then 27 else if z = 1 then 26 else 5 := by
  revert z
  decide +kernel

private def retainedAt (a : Ambient 5) (z : F) : ℕ :=
  ((roundSet.filter fun v => a + v ∈ roundSet).filter fun v => height v = z).card

private theorem count_by_height (a : Ambient 5) :
    shiftCount roundSet a = ∑ z : F, retainedAt a z :=
  Finset.card_eq_sum_card_fiberwise (f := height) (fun _ _ => Finset.mem_univ _)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
/-- The axis shift keeps 18, 17 and 1 points, giving losses 9, 9 and 4. -/
private theorem marked_retained (z : F) :
    retainedAt (markedBasis 0) z = if z = 0 then 18 else if z = 1 then 17 else 1 := by
  revert z
  decide +kernel

private theorem marked_loss : roundSet.card - shiftCount roundSet (markedBasis 0) = 22 := by
  rw [round_card, count_by_height]
  simp_rw [marked_retained]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
/-- The nested sections of sizes 27, 26 and 5 intersect their cyclic successors
in 26, 5 and 5 points respectively. -/
private theorem outside_retained (z : F) :
    retainedAt outsideShift z = if z = 0 then 26 else 5 := by
  revert z
  decide +kernel

private theorem outside_loss : roundSet.card - shiftCount roundSet outsideShift = 22 := by
  rw [round_card, count_by_height]
  simp_rw [outside_retained]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem round_shifts_card : roundShifts.card = 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem markedBasis_in_shifts (i : Fin 4) : markedBasis i ∈ roundShifts := by
  revert i
  decide +kernel

private theorem outside_not_in_span :
    outsideShift ∉ Submodule.span F (Set.range markedBasis) := by
  rw [markedBasis_span]
  change (1 : F) ≠ 0
  decide

private theorem marked_minimum (a : Ambient 5) (ha : a ∈ roundShifts)
    (haH : a ∉ Submodule.span F (Set.range markedBasis)) :
    roundSet.card - shiftCount roundSet (markedBasis 0) ≤ roundSet.card - shiftCount roundSet a := by
  rw [markedBasis_span] at haH
  rcases Finset.mem_insert.mp ha with rfl | hhorizontal
  · rw [marked_loss, outside_loss]
  · exact (haH (Finset.mem_filter.mp hhorizontal).2.1).elim

noncomputable section

namespace Transverse

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ n : ℕ, Finset (Ambient n)) (fun p => Finset (Ambient p.1)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p X => shiftTripleCount p.2 X) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p X => shiftTripleCount p.2 X + (35 * p.2.card + 529))
    (fun e => nomatch e)

def law (R : Realization signature) : Prop :=
  ∀ {n : ℕ} (L B B₀ X Y : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (iMax : Fin 4) (_hf : LinearIndependent (ZMod 3) f)
    (_hfL : ∀ i, f i ∈ L)
    (_hmin : ∀ a ∈ L, a ∉ Submodule.span (ZMod 3) (Set.range f) →
      B.card - shiftCount B (f iMax) ≤ B.card - shiftCount B a)
    (_hmark : B.card - shiftCount B (f iMax) = 22)
    (_hround : ∀ a ∈ L, ∀ b, a + b ∈ B₀ ↔ b ∈ B₀)
    (_hedits : (X = B \ B₀ ∧ Y = B₀ \ B) ∨ (X = B₀ \ B ∧ Y = B \ B₀))
    (_hL : 28 ≤ L.card) (_hx : X.card = 58 + Y.card)
    (a : Ambient n) (_haL : a ∈ L) (_haH : a ∉ Submodule.span (ZMod 3) (Set.range f))
    (_halow : B.card - shiftCount B a ≤ 22),
    let H := Submodule.span (ZMod 3) (Set.range f)
    let coord := (coordinates H).toAddEquiv
    let x := fun w => (productFiber coord X w).card
    let y := fun w => (productFiber coord Y w).card
    (∀ w, x w ≤ 40 ∧ y w ≤ 40) →
    ((∑ w, cap22Cost (x w)) + (∑ w, cap22Cost (y w)) ≤ 88) →
    Y.card = 0 ∧ shiftTripleCount L X ≤ 36 * L.card + 442 ∧
        R.readout () ⟨n, L⟩ X < 35 * L.card + 529

def arena : Arena where
  signature := signature
  Law := law

private theorem rejected_not_lt {n : ℕ} (L X : Finset (Ambient n)) :
    ¬ rejected.readout () ⟨n, L⟩ X < 35 * L.card + 529 :=
  Nat.not_lt.mpr (Nat.le_add_left _ _)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hcap : ∀ c : Complement,
      (productFiber (coordinates kernel).toAddEquiv roundSet c).card ≤ 40 ∧
      (productFiber (coordinates kernel).toAddEquiv ∅ c).card ≤ 40 := by
    intro c
    rw [fiber_card, round_height_card, empty_fiber_card]
    split <;> first | decide | (split <;> decide)
  have hcost : (∑ c : Complement,
      cap22Cost (productFiber (coordinates kernel).toAddEquiv roundSet c).card) +
      (∑ c : Complement,
        cap22Cost (productFiber (coordinates kernel).toAddEquiv ∅ c).card) = 87 := by
    simp only [fiber_card, round_height_card, empty_fiber_card,
      show cap22Cost 0 = 0 by rfl, sum_const_zero, add_zero]
    rw [Fintype.sum_equiv complementHeight _
      (fun z => cap22Cost (if z = 0 then 27 else if z = 1 then 26 else 5)) (fun _ => rfl)]
    decide +kernel
  have hb := @h 5 roundShifts roundSet ∅ roundSet ∅ markedBasis 0 markedBasis_independent
    markedBasis_in_shifts marked_minimum marked_loss (by simp) (by simp)
    (by rw [round_shifts_card]) (by simp [round_card])
    outsideShift (Finset.mem_insert_self _ _) outside_not_in_span
    (by rw [outside_loss])
  have profile (H : Submodule F (Ambient 5)) (he : H = kernel) :
      (∀ c, (productFiber (coordinates H).toAddEquiv roundSet c).card ≤ 40 ∧
        (productFiber (coordinates H).toAddEquiv ∅ c).card ≤ 40) ∧
      ((∑ c, cap22Cost (productFiber (coordinates H).toAddEquiv roundSet c).card) +
        (∑ c, cap22Cost (productFiber (coordinates H).toAddEquiv ∅ c).card) ≤ 88) := by
    subst H
    exact ⟨hcap, hcost.le.trans (by decide)⟩
  have hw := profile _ markedBasis_span
  exact rejected_not_lt roundShifts roundSet (hb hw.1 hw.2).2.2

def family : Registration arena (type_of% (@wrapped_transverse_of_live_rounding)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@wrapped_transverse_of_live_rounding, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨⟨5, ({0} : Finset (Ambient 5))⟩, (∅ : Finset (Ambient 5)),
      ({0} : Finset (Ambient 5)), ?_⟩
    change shiftTripleCount ({0} : Finset (Ambient 5)) ∅ ≠
      shiftTripleCount ({0} : Finset (Ambient 5)) {0}
    simp [shiftTripleCount_eq_sum_shiftCount]

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wrapped_transverse_of_live_rounding) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.wrapped_transverse_of_live_rounding.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThreeWrapped.Transverse.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p X => shiftTripleCount p.2 X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThreeWrapped
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms Transverse.family
#print axioms Transverse.registration

end Transverse

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThreeWrapped
