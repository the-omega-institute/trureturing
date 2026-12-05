import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrapped
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrapped

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Edit
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.FiberOccupancy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CappedAxes WrappedFibers Finset
open scoped BigOperators Classical
attribute [local instance] submoduleFintype

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Ambient n)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => X.card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 55) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (L B X Y : Finset (Ambient n)) (f : Fin 4 → Ambient n) (iMax : Fin 4),
    let loss := fun a => B.card - shiftCount B a
    let c := loss (f iMax)
    let H := Submodule.span F (Set.range f)
    let C := majorityRound H B
    (∀ i, f i ∈ L) →
    LinearIndependent F f →
    (∀ g : Fin 4 → Ambient n, (∀ i, g i ∈ L) → LinearIndependent F g →
      (∑ i, loss (f i)) ≤ ∑ i, loss (g i)) →
    (∀ i, loss (f i) ≤ c) →
    (∀ a ∈ L, loss a ≤ 25) →
    (∀ a ∈ L, ∀ b, a + b ∈ C ↔ b ∈ C) →
    ((X = B \ C ∧ Y = C \ B) ∨ (X = C \ B ∧ Y = B \ C)) →
    28 ≤ L.card →
    (∃ a ∈ L, a ∉ H) →
    R.readout () n X = 55 + Y.card →
    26 * (L.card - 26) ≤
      (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a))

private abbrev basis : Fin 5 → Ambient 5 := Pi.basisFun F (Fin 5)

private abbrev four : Fin 4 → Ambient 5 := fun i => basis i.castSucc

private theorem outside : basis (Fin.last 4) ∉ Submodule.span F (Set.range four) := by
  let last : Ambient 5 →ₗ[F] F :=
    { toFun := fun x => x (Fin.last 4)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hspan : Submodule.span F (Set.range four) ≤ last.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change basis i.castSucc (Fin.last 4) = 0
    simp only [basis, Pi.basisFun_apply, Pi.single_apply]
    split
    next h => exact (Fin.castSucc_ne_last i h.symm).elim
    next => rfl
  intro h
  have hlast := hspan h
  change basis (Fin.last 4) (Fin.last 4) = 0 at hlast
  simp [basis, Pi.basisFun_apply] at hlast

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hfour : LinearIndependent F four :=
    (Pi.basisFun F (Fin 5)).linearIndependent.comp Fin.castSucc (Fin.castSucc_injective 4)
  have hcard : (univ : Finset (Ambient 5)).card = 243 := by simp
  have hround : majorityRound (Submodule.span F (Set.range four)) ∅ = ∅ := by
    simp [majorityRound]
  have bad := @h 5 univ ∅ ∅ ∅ four 0 (by simp) hfour (by simp) (by simp)
    (by simp) (by simp [hround]) (by simp [hround]) (by omega)
    ⟨basis (Fin.last 4), mem_univ _, outside⟩ (by rfl)
  simp [hcard] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, ∅, {0}, ?_⟩
  change (∅ : Finset (Ambient 0)).card ≠ ({0} : Finset (Ambient 0)).card
  simp

def family : Registration arena (type_of% (@wrapped_transverse26)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@wrapped_transverse26, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wrapped_transverse26) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.wrapped_transverse26.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrapped.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrapped
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrapped
