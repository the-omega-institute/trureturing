import D5.S0.FiniteGeometry.JohnsonRaviTwelveShiftMaximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
import Mathlib.Algebra.Module.ULift

/-! A source-bound audit of the two `B` factors in the twelve-shift ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaTwelve : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 12 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (12 * (t - t % 27) + (t % 27) ^ 2 -
        15 * max (t % 27 - 9) (2 * (t % 27) - 27))

theorem emptyB_fails_twelve : ¬ arenaTwelve.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyTwelve : Registration arenaTwelve (type_of% (@result_twelve)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_twelve, emptyB, emptyB_fails_twelve⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaTwelve.Law actual emptyB
    emptyB_fails_twelve
  dependence := dependence

def auditTwelve : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_twelve) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_twelve.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyTwelve
  realizationSource := none
  generated := false
  arena := .source ⟨arenaTwelve⟩
  objectArena := .source ⟨arenaTwelve⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaTwelve ⟨familyTwelve⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwelveShiftMaximum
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


private abbrev scoreCardSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Finset (Ambient n)) (fun _ => ℕ)

private def scoreCard : Realization scoreCardSignature :=
  realize scoreCardSignature (fun _ _ C => C.card) (fun e => nomatch e)

private def scoreZero : Realization scoreCardSignature :=
  realize scoreCardSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem scoreCard_depends :
    ObservationalDependence scoreCardSignature scoreCard := by
  intro i
  cases i
  exact ⟨4, {0}, ∅, by decide⟩

open Finset

universe u

def arenaTransverseScoreFibers : Arena where
  signature := scoreCardSignature
  Law R := ∀ {n : ℕ} {W : Type u} [AddCommGroup W] [Module F W] [Fintype W]
    (e : Ambient n ≃ₗ[F] (Cube × F) × W) (S B : Finset (Ambient n))
    (y : Ambient n) (D : Finset Cube),
    (cubeHorizontal D).map (liftProductShift e.toAddEquiv) = S →
    e y = ((0, 1), 0) → ∀ (s weight : ℕ) (deficit : ZMod 27 → ℕ),
    deficit 0 = 0 → (∀ a b, deficit (a + b) ≤ deficit a + deficit b) →
    (∀ i : W, let C := productFiber e.toAddEquiv B i
      shiftTripleCount (cubeHorizontal D) C + weight * shiftCount C (0, 1) +
        deficit (C.card : ZMod 27) ≤ (s + weight) * C.card) →
    shiftTripleCount S B + weight * shiftCount B y + deficit (B.card : ZMod 27) ≤
      (s + weight) * R.readout () n B

private theorem scoreZero_fails : ¬ (arenaTransverseScoreFibers.{0}).Law scoreZero := by
  intro h
  let coord (i : Fin 4) : Ambient 4 := Pi.single i 1
  have hLI : LinearIndependent F ![coord 0, coord 1, coord 2, coord 3] := by
    convert (Pi.basisFun F (Fin 4)).linearIndependent using 1
    funext i
    fin_cases i <;> simp [coord, Pi.basisFun_apply]
  obtain ⟨W, e, _, _, _, hy⟩ := exists_four_coordinates _ _ _ _ hLI
  let : Fintype W := Fintype.ofFinite W
  have hhorizontal : cubeHorizontal ({0} : Finset Cube) = {0} := by decide
  have hmap : (cubeHorizontal ({0} : Finset Cube)).map
      (liftProductShift e.toAddEquiv) = {0} := by
    rw [hhorizontal, Finset.map_singleton]
    change {e.symm (0, 0)} = {0}
    rw [← Prod.zero_eq_mk, map_zero]
  have hlocal (i : W) :
      let C := productFiber e.toAddEquiv ({0} : Finset (Ambient 4)) i
      shiftTripleCount (cubeHorizontal {0}) C + 0 * shiftCount C (0, 1) + 0 ≤
        (1 + 0) * C.card := by
    dsimp only
    simp [hhorizontal, shiftTripleCount_eq_sum_shiftCount, shiftCount_zero]
  have bad := h e {0} {0} (coord 3) {0} hmap hy 1 0 (fun _ => 0) rfl
    (fun _ _ => Nat.zero_le _) hlocal
  change shiftTripleCount ({0} : Finset (Ambient 4)) {0} + 0 *
    shiftCount {0} (coord 3) + 0 ≤ 0 at bad
  simp [shiftTripleCount_eq_sum_shiftCount, shiftCount_zero] at bad

private theorem scoreZero_fails_polymorphic :
    ¬ (arenaTransverseScoreFibers.{u}).Law scoreZero := by
  intro h
  apply scoreZero_fails
  intro n W _ _ _ e S B y D hmap hy s weight deficit hzero hsub hlocal
  let lift : W ≃ₗ[F] ULift.{u} W := ULift.moduleEquiv.symm
  let e' := e.trans ((LinearEquiv.refl F (Cube × F)).prodCongr lift)
  let : Fintype (ULift.{u} W) := Fintype.ofEquiv W Equiv.ulift.symm
  have hmap' : (cubeHorizontal D).map (liftProductShift e'.toAddEquiv) = S := by
    rw [← hmap]
    congr 1
  have hy' : e' y = ((0, 1), 0) := by
    simp [e', hy]
  refine h e' S B y D hmap' hy' s weight deficit hzero hsub ?_
  intro i
  have hC : productFiber e'.toAddEquiv B i = productFiber e.toAddEquiv B i.down := by
    ext p
    classical
    unfold productFiber
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  dsimp only
  rw [hC]
  exact hlocal i.down

def familyTransverseScoreFibers :
    Registration arenaTransverseScoreFibers
      (type_of% (@transverse_score_upper_of_fibers.{u})) where
  actual := scoreCard
  bridge := Iff.rfl
  variation := ⟨@transverse_score_upper_of_fibers.{u}, scoreZero, scoreZero_fails_polymorphic⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arenaTransverseScoreFibers.Law scoreCard scoreZero scoreZero_fails_polymorphic
  dependence := scoreCard_depends

def auditTransverseScoreFibers :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@transverse_score_upper_of_fibers.{u}) (Realization scoreCardSignature) Unit Unit where
  unitName :=
    `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.transverse_score_upper_of_fibers.__information_unit
  realizationName :=
    `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyTransverseScoreFibers
  realizationSource := none
  generated := false
  arena := .source ⟨arenaTransverseScoreFibers⟩
  objectArena := .source ⟨arenaTransverseScoreFibers⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaTransverseScoreFibers ⟨familyTransverseScoreFibers⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreCardSignature (fun _ _ C => C.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwelveShiftMaximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
