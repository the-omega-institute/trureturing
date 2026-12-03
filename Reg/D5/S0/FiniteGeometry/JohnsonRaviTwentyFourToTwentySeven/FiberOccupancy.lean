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

end Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
