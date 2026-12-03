import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.EighteenNineteen
import Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy

/-! Source audit of the rounded set in the low-shift loss theorem. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.EighteenNineteen

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
  (signature actual)
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy.Readout
  (dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

private noncomputable local instance submoduleFintype {n : ℕ}
    (H : Submodule F (Ambient n)) : Fintype H := Fintype.ofFinite H

def arena : Arena where
  signature := signature
  Law R := ∀ {n q : ℕ} (L B : Finset (Ambient n))
      (f : Fin 4 → Ambient n) (_hf : LinearIndependent F f),
      18 ≤ q → q ≤ 19 → q = min (B.card % 81) (81 - B.card % 81) →
      (∀ a ∈ L, B.card - shiftCount B a < q) →
      (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (q - 1) →
    let C := R.readout () ⟨n, f⟩ B
    let X := B \ C
    let Y := C \ B
    (∀ a ∈ L, (∀ x, a + x ∈ C ↔ x ∈ C) ∧
      B.card - shiftCount B a = (X.card - shiftCount X a) + (Y.card - shiftCount Y a)) ∧
    (∑ a ∈ L, (B.card - shiftCount B a)) =
      (∑ a ∈ L, (X.card - shiftCount X a)) + (∑ a ∈ L, (Y.card - shiftCount Y a)) ∧
    X.card + Y.card ≤ 4 * (q - 1) ∧
    (max X.card Y.card = min X.card Y.card + q ∨
      max X.card Y.card = min X.card Y.card + (81 - q) ∧
      (∀ a ∈ L, a ∈ Submodule.span F (Set.range f)) ∧
      (q = 18 → max X.card Y.card = 63 ∧ min X.card Y.card = 0) ∧
      (28 ≤ L.card → ∀ U : Finset (Ambient n), (U = X ∨ U = Y) →
        U.card = max X.card Y.card →
        let e := (coordinates (Submodule.span F (Set.range f))).toAddEquiv
        let loss := ∑ a ∈ L, (U.card - shiftCount U a)
        deficit 27 (U.card : ZMod 27) +
            (L.card - 27) * (∑ w, min (productFiber e U w).card 27) ≤ loss ∧
          183 + 31 * (L.card - 28) ≤ loss ∧ q * (L.card - q) < loss))

private def complemented : Realization signature :=
  realize signature (fun _ _ B => Bᶜ) (fun e => nomatch e)

private def encode (p : Ambient 4) : ℕ :=
  (p 0).val + 3 * (p 1).val + 9 * (p 2).val + 27 * (p 3).val

private def points : Finset (Ambient 4) :=
  Finset.univ.filter fun p => encode p < 17 ∨ encode p = 27

private def shifts : Finset (Ambient 4) :=
  Finset.univ.filter fun a => points.card - shiftCount points a < 18

set_option maxHeartbeats 1200000 in
-- Check the membership and the shift counts of the finite variation witness.
private theorem complemented_fails : ¬ arena.Law complemented := by
  intro h
  let f : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)
  have hf : LinearIndependent F f := (Pi.basisFun F (Fin 4)).linearIndependent
  have hr : 18 = min (points.card % 81) (81 - points.card % 81) := by decide +kernel
  have hbudget : (∑ i, (points.card - shiftCount points (f i))) ≤ 4 * (18 - 1) := by
    simp_rw [f, Pi.basisFun_apply]
    decide +kernel
  have hc := (h shifts points f hf (by decide) (by decide) hr
    (fun a ha => (Finset.mem_filter.mp ha).2) hbudget).2.2.1
  change (points \ pointsᶜ).card + (pointsᶜ \ points).card ≤ 68 at hc
  have hxy : points \ pointsᶜ = points := by ext a; simp
  have hyx : pointsᶜ \ points = pointsᶜ := by ext a; simp
  rw [hxy, hyx, Finset.card_compl] at hc
  have hgrid : Fintype.card (Ambient 4) = 81 := by simp [ZMod.card]
  have hpoints := points.card_le_univ
  rw [hgrid] at hc hpoints
  omega

def family : Registration arena (type_of% (@rankFour_low_shift_loss)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rankFour_low_shift_loss, complemented, complemented_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual complemented
    complemented_fails
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rankFour_low_shift_loss) (Realization signature) Unit Unit where
  unitName :=
    `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.rankFour_low_shift_loss.__information_unit
  realizationName :=
    `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.EighteenNineteen.family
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
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.EighteenNineteen
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.EighteenNineteen
