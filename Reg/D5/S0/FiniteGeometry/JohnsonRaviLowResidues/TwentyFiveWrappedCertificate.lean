import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveWrappedCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveWrappedCertificate

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.FiberOccupancy
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Wrapped
open CappedAxes WrappedFibers Finset
open scoped BigOperators Classical
attribute [local instance] submoduleFintype

noncomputable section

namespace CapEditBudget


abbrev Params := Σ n : ℕ, Fin 4 → Ambient n

abbrev Complement (p : Params) :=
  ↥(Submodule.exists_isCompl (Submodule.span F (Set.range p.2))).choose

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Params (fun p => Complement p → ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ charge => ∑ w, charge w) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ charge => (∑ w, charge w) + 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (B : Finset (Ambient n))
      (f : Fin 4 → Ambient n) (_hf : LinearIndependent F f)
      (cap : ℕ)
      (_hbasis : ∀ i, B.card - shiftCount B (f i) ≤ cap),
      let H := Submodule.span F (Set.range f)
      let C := majorityRound H B
      let e := (coordinates H).toAddEquiv
      R.readout () ⟨n, f⟩ (fun w => capCost25 cap (productFiber e (B \ C) w).card) +
        (∑ w, capCost25 cap (productFiber e (C \ B) w).card) ≤
        ∑ i, (B.card - shiftCount B (f i))

private abbrev basis : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)

private theorem basis_independent : LinearIndependent F basis :=
  (Pi.basisFun F (Fin 4)).linearIndependent

private theorem majority_empty (H : Submodule F (Ambient 4)) :
    majorityRound H ∅ = ∅ := by
  simp [majorityRound]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 4 ∅ basis basis_independent 14 (by simp)
  simp [majority_empty, rejected, realize, productFiber,
    show capCost25 14 0 = 0 by decide +kernel] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨4, basis⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change (∑ _ : Complement ⟨4, basis⟩, 0) ≠ ∑ _ : Complement ⟨4, basis⟩, 1
  have hpos : 0 < (univ : Finset (Complement ⟨4, basis⟩)).card :=
    card_pos.mpr ⟨0, mem_univ _⟩
  simpa only [sum_const_zero, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one] using hpos.ne

def family : Registration arena (type_of% (@cap_edit_budget25)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cap_edit_budget25, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cap_edit_budget25) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Wrapped.cap_edit_budget25.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveWrappedCertificate.CapEditBudget.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ charge => ∑ w, charge w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveWrappedCertificate
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms CapEditBudget.family
#print axioms CapEditBudget.registration

end CapEditBudget

namespace WrappedTransverseNumeric

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ _c : ℕ, Σ _a : List ℕ, List ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p h => horizontalCap h p.1 p.2.1 p.2.2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3136) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {c h k : ℕ} {a b : List ℕ}
    (_hc₁ : 14 ≤ c) (_hc₂ : c ≤ 24)
    (_ha : ∀ z ∈ a, 0 < z ∧ z ≤ 40) (_hb : ∀ z ∈ b, 0 < z ∧ z ≤ 40)
    (_hsa : a.Pairwise (fun x y => y ≤ x)) (_hsb : b.Pairwise (fun x y => y ≤ x))
    (_hm : a.sum = 56 + b.sum) (_hp : Distance25.Wrapped.partitionCost c a + Distance25.Wrapped.partitionCost c b ≤ 4*c)
    (_hspread : topSpread a + topSpread b ≤ 24)
    (_hh : 4 ≤ h) (_hk : 1 ≤ k) (_hhk : 27 ≤ h + k),
    min (R.readout () ⟨c,a,b⟩ h + min (k * outsidePerShift c a b) (crossPairs a b))
      (totalPairs a b) ≤ (a.sum + b.sum - 25) * (h + k) + 625

private theorem sample_positive : ∀ z ∈ ([20,18,18] : List ℕ), 0 < z ∧ z ≤ 40 := by
  simp

private theorem sample_sorted : ([20,18,18] : List ℕ).Pairwise (fun x y => y ≤ x) := by
  decide +kernel

private theorem sample_budget : Distance25.Wrapped.partitionCost 24 [20,18,18] + Distance25.Wrapped.partitionCost 24 [] ≤ 4*24 := by
  decide +kernel

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 24 4 23 [20,18,18] [] (by decide) (by decide)
    sample_positive (by simp) sample_sorted (by simp) (by decide) sample_budget
    (by decide +kernel) (by decide) (by decide) (by decide)
  change min (3136 + min (23 * outsidePerShift 24 [20,18,18] [])
    (crossPairs [20,18,18] [])) (totalPairs [20,18,18] []) ≤
    (([20,18,18] : List ℕ).sum + ([] : List ℕ).sum - 25) * (4 + 23) + 625 at bad
  exact (by decide +kernel : ¬ _) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨24,[20,18,18],[]⟩, 4, 5, ?_⟩
  change horizontalCap 4 24 [20,18,18] [] ≠ horizontalCap 5 24 [20,18,18] []
  decide +kernel

def family : Registration arena (type_of% (@wrapped_transverse_numeric25)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@wrapped_transverse_numeric25, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wrapped_transverse_numeric25) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Wrapped.wrapped_transverse_numeric25.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveWrappedCertificate.WrappedTransverseNumeric.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p h => horizontalCap h p.1 p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveWrappedCertificate
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms WrappedTransverseNumeric.family
#print axioms WrappedTransverseNumeric.registration

end WrappedTransverseNumeric

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveWrappedCertificate
