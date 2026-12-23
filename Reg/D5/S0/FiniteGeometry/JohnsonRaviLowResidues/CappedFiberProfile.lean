import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.CappedFiberProfile
import Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy

/-! Source audit of majority rounding for the capped fiber profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.CappedFiberProfile

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
  (signature actual)
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy.Readout
  (dependence)
open scoped BigOperators Classical

private noncomputable local instance submoduleFintype {n : ℕ}
    (H : Submodule F (Ambient n)) : Fintype H := Fintype.ofFinite H

private def universal : Realization signature :=
  realize signature (fun _ _ _ => Finset.univ) (fun e => nomatch e)

def arenaEditFiberProfile : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (B : Finset (Ambient n)) (f : Fin 4 → Ambient n)
      (hf : LinearIndependent F f),
    let H := Submodule.span F (Set.range f)
    let C := R.readout () ⟨n, f⟩ B
    CappedEditFiberLaw B f hf C

private theorem universal_fails_editFiberProfile : ¬ arenaEditFiberProfile.Law universal := by
  intro h
  let f : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)
  let H := Submodule.span F (Set.range f)
  let e := (coordinates H).toAddEquiv
  have hf : LinearIndependent F f := (Pi.basisFun F (Fin 4)).linearIndependent
  have hcard : Fintype.card H = 81 := by
    rw [Fintype.card_congr (Module.Basis.span hf).equivFun.toEquiv]
    simp
  have h' := h ∅ f hf
  change CappedEditFiberLaw ∅ f hf Finset.univ at h'
  unfold CappedEditFiberLaw at h'
  have hc := (h'.2.1 0).2.1
  change (productFiber e (∅ \ Finset.univ) 0).card +
    (productFiber e (Finset.univ \ ∅) 0).card ≤ 40 at hc
  have hfull : productFiber e (Finset.univ \ ∅) 0 = Finset.univ := by
    ext p
    simp [mem_productFiber]
  rw [hfull, Finset.card_univ, hcard] at hc
  omega

def familyEditFiberProfile :
    Registration arenaEditFiberProfile (type_of% (@capped_edit_fiber_profile)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@capped_edit_fiber_profile, universal, universal_fails_editFiberProfile⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaEditFiberProfile.Law
    actual universal universal_fails_editFiberProfile
  dependence := dependence

def auditEditFiberProfile : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@capped_edit_fiber_profile) (Realization signature) Unit Unit where
  unitName :=
    `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.capped_edit_fiber_profile.__information_unit
  realizationName :=
    `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.CappedFiberProfile.familyEditFiberProfile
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
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.CappedFiberProfile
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

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.CappedFiberProfile
