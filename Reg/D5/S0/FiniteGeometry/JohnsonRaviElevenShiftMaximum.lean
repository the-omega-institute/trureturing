import D5.S0.FiniteGeometry.JohnsonRaviElevenShiftMaximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! A source-bound audit of the two `B` factors in the eleven-shift ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaEleven : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 11 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (11 * (t - t % 27) + (t % 27) ^ 2 -
        16 * max (t % 27 - 9) (2 * (t % 27) - 27))

theorem emptyB_fails_eleven : ¬ arenaEleven.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyEleven : Registration arenaEleven (type_of% (@result_eleven)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_eleven, emptyB, emptyB_fails_eleven⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaEleven.Law actual emptyB
    emptyB_fails_eleven
  dependence := dependence

def auditEleven : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_eleven) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_eleven.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyEleven
  realizationSource := none
  generated := false
  arena := .source ⟨arenaEleven⟩
  objectArena := .source ⟨arenaEleven⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaEleven ⟨familyEleven⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviElevenShiftMaximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev fiberCardSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset (Cube × F)) (fun _ => ℕ)

private def fiberCard : Realization fiberCardSignature :=
  realize fiberCardSignature (fun _ _ C => C.card) (fun e => nomatch e)

private def fiberZero : Realization fiberCardSignature :=
  realize fiberCardSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem fiberCard_depends :
    ObservationalDependence fiberCardSignature fiberCard := by
  intro i
  cases i
  exact ⟨(), {0}, ∅, by decide⟩

open Finset

def arenaTransverseFiberCap : Arena where
  signature := fiberCardSignature
  Law R := ∀ (D : Finset Cube) (C : Finset (Cube × F)) (s weight : ℕ)
    (localDeficit : ℕ → ℕ) (totalDeficit : ZMod 27 → ℕ),
    (∀ T : Finset Cube, shiftTripleCount D T + localDeficit T.card ≤ s * T.card) →
    ∀ (cap : ℕ → Prop), (∀ {a b : ℕ}, a ≤ b → cap b → cap a) →
    cap (s * C.card - shiftTripleCount (cubeHorizontal D) C) →
    (∀ a b c : Fin 28, cap (localDeficit a.val + localDeficit b.val + localDeficit c.val) →
      totalDeficit ((a.val + b.val + c.val : ℕ) : ZMod 27) ≤
        localDeficit a.val + localDeficit b.val + localDeficit c.val +
          weight * spread a.val b.val c.val) →
    shiftTripleCount (cubeHorizontal D) C + weight * shiftCount C (0, 1) +
      totalDeficit (C.card : ZMod 27) ≤ (s + weight) * R.readout () () C

private theorem fiberZero_fails : ¬ arenaTransverseFiberCap.Law fiberZero := by
  intro h
  have hlocal (T : Finset Cube) : shiftTripleCount {0} T + 0 ≤ 1 * T.card := by
    simp [shiftTripleCount_eq_sum_shiftCount, shiftCount_zero]
  have bad := h {0} {0} 1 0 (fun _ => 0) (fun _ => 0) hlocal
    (fun _ => True) (fun _ _ => trivial) trivial (fun _ _ _ _ => by simp)
  exact (by decide : ¬ shiftTripleCount (cubeHorizontal {0}) {0} + 0 *
    shiftCount {0} (0, 1) + 0 ≤ 0) bad

def familyTransverseFiberCap : Registration arenaTransverseFiberCap (type_of% (@transverse_fiber_upper_of_cap)) where
  actual := fiberCard
  bridge := Iff.rfl
  variation := ⟨@transverse_fiber_upper_of_cap, fiberZero, fiberZero_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaTransverseFiberCap.Law fiberCard
    fiberZero fiberZero_fails
  dependence := fiberCard_depends

def auditTransverseFiberCap : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@transverse_fiber_upper_of_cap) (Realization fiberCardSignature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.transverse_fiber_upper_of_cap.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyTransverseFiberCap
  realizationSource := none
  generated := false
  arena := .source ⟨arenaTransverseFiberCap⟩
  objectArena := .source ⟨arenaTransverseFiberCap⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaTransverseFiberCap ⟨familyTransverseFiberCap⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fiberCardSignature (fun _ _ C => C.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviElevenShiftMaximum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
