import D5.S0.FiniteGeometry.JohnsonRaviFifteenShiftMaximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviFourteenShiftMaximum

/-! A source-bound audit of the two `B` factors in the fifteen-shift ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaFifteen : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 4 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 15 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (15 * (t - t % 27) + (t % 27) ^ 2 -
        12 * max (t % 27 - 9) (2 * (t % 27) - 27))

theorem emptyB_fails_fifteen : ¬ arenaFifteen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 4) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 4 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familyFifteen : Registration arenaFifteen (type_of% (@result_fifteen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_fifteen, emptyB, emptyB_fails_fifteen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaFifteen.Law actual emptyB
    emptyB_fails_fifteen
  dependence := dependence

def auditFifteen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_fifteen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_fifteen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyFifteen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaFifteen⟩
  objectArena := .source ⟨arenaFifteen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaFifteen ⟨familyFifteen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviFifteenShiftMaximum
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


private abbrev cubeCardSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset Cube) (fun _ => ℕ)

private def cubeCard : Realization cubeCardSignature :=
  realize cubeCardSignature (fun _ _ C => C.card) (fun e => nomatch e)

private def cubeZero : Realization cubeCardSignature :=
  realize cubeCardSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem cubeCard_depends :
    ObservationalDependence cubeCardSignature cubeCard := by
  intro i
  cases i
  exact ⟨(), {0}, ∅, by decide⟩

open Finset

def arenaFifteenCubeUpper : Arena where
  signature := cubeCardSignature
  Law R := ∀ (D C : Finset Cube), D.card = 15 →
    shiftTripleCount D C + fifteenDeficit (C.card : ZMod 27) ≤ 15 * R.readout () () C

private theorem fifteenCubeUpperZero_fails : ¬ arenaFifteenCubeUpper.Law cubeZero := by
  intro h
  have bad := h (cubeInitialSegment 15) {0} (by decide)
  change shiftTripleCount (cubeInitialSegment 15) {0} + fifteenDeficit 1 ≤ 0 at bad
  have hd : fifteenDeficit 1 = 14 := by decide
  omega

def familyFifteenCubeUpper : Registration arenaFifteenCubeUpper (type_of% (@fifteen_cube_upper)) where
  actual := cubeCard
  bridge := Iff.rfl
  variation := ⟨@fifteen_cube_upper, cubeZero, fifteenCubeUpperZero_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaFifteenCubeUpper.Law cubeCard
    cubeZero fifteenCubeUpperZero_fails
  dependence := cubeCard_depends

def auditFifteenCubeUpper : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fifteen_cube_upper) (Realization cubeCardSignature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.fifteen_cube_upper.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyFifteenCubeUpper
  realizationSource := none
  generated := false
  arena := .source ⟨arenaFifteenCubeUpper⟩
  objectArena := .source ⟨arenaFifteenCubeUpper⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaFifteenCubeUpper ⟨familyFifteenCubeUpper⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeCardSignature (fun _ _ C => C.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviFifteenShiftMaximum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev upperCardSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Finset (Ambient n)) (fun _ => ℕ)

private def upperCard : Realization upperCardSignature :=
  realize upperCardSignature (fun _ _ C => C.card) (fun e => nomatch e)

private def upperZero : Realization upperCardSignature :=
  realize upperCardSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem upperCard_depends :
    ObservationalDependence upperCardSignature upperCard := by
  intro i
  cases i
  exact ⟨4, {0}, ∅, by decide⟩

def arenaFifteenUpper : Arena where
  signature := upperCardSignature
  Law R := ∀ {n : ℕ} (A B : Finset (Ambient n)), A.card = 15 → 4 ≤ n → B.card < 3 ^ n →
    shiftTripleCount A B + fifteenDeficit (B.card : ZMod 27) ≤ 15 * R.readout () n B

private theorem fifteenUpperZero_fails : ¬ arenaFifteenUpper.Law upperZero := by
  intro h
  classical
  have hsize : 15 ≤ (univ : Finset (Ambient 4)).card := by decide
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq hsize
  have bad := h A {0} hA (by decide) (by decide)
  change shiftTripleCount A {0} + fifteenDeficit 1 ≤ 0 at bad
  have hd : fifteenDeficit 1 = 14 := by decide
  omega

def familyFifteenUpper : Registration arenaFifteenUpper (type_of% (@fifteen_upper)) where
  actual := upperCard
  bridge := Iff.rfl
  variation := ⟨@fifteen_upper, upperZero, fifteenUpperZero_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaFifteenUpper.Law upperCard
    upperZero fifteenUpperZero_fails
  dependence := upperCard_depends

def auditFifteenUpper : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fifteen_upper) (Realization upperCardSignature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.fifteen_upper.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familyFifteenUpper
  realizationSource := none
  generated := false
  arena := .source ⟨arenaFifteenUpper⟩
  objectArena := .source ⟨arenaFifteenUpper⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaFifteenUpper ⟨familyFifteenUpper⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize upperCardSignature (fun _ _ C => C.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviFifteenShiftMaximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg",
        "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
