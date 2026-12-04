import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixEditProfile
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixEditProfile

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.FiberOccupancy
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Edit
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
      (_hbasis : ∀ i, B.card - shiftCount B (f i) ≤ 25),
      let H := Submodule.span F (Set.range f)
      let C := majorityRound H B
      let e := (coordinates H).toAddEquiv
      R.readout () ⟨n, f⟩ (fun w => cap25Cost (productFiber e (B \ C) w).card) +
        (∑ w, cap25Cost (productFiber e (C \ B) w).card) ≤
        ∑ i, (B.card - shiftCount B (f i))

private abbrev basis : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)

private theorem basis_independent : LinearIndependent F basis :=
  (Pi.basisFun F (Fin 4)).linearIndependent

private theorem majority_empty (H : Submodule F (Ambient 4)) :
    majorityRound H ∅ = ∅ := by
  simp [majorityRound]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 4 ∅ basis basis_independent (by simp)
  simp [majority_empty, rejected, realize, productFiber,
    show cap25Cost 0 = 0 by decide +kernel] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨4, basis⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change (∑ _ : Complement ⟨4, basis⟩, 0) ≠ ∑ _ : Complement ⟨4, basis⟩, 1
  have hpos : 0 < (univ : Finset (Complement ⟨4, basis⟩)).card :=
    card_pos.mpr ⟨0, mem_univ _⟩
  simpa only [sum_const_zero, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one] using hpos.ne

def family : Registration arena (type_of% (@cap25_edit_budget)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cap25_edit_budget, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cap25_edit_budget) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Edit.cap25_edit_budget.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixEditProfile.CapEditBudget.family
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
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixEditProfile
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CapEditBudget

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixEditProfile
