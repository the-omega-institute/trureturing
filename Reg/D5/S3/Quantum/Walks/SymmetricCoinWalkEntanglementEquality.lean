import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Walks.SymmetricCoinMaximalWalkEntanglement
import D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality
import Reg.Support.DependentFamily

/-! Source-bound audit of exact equality for circular-coin walk entanglement. -/

namespace Reg.D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality

open _root_.D5.S3.Quantum.Walks.SymmetricCoinMaximalWalkEntanglement
open _root_.D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality
open _root_.D5.S3.Quantum.Recovery.FiniteLocalLatitudeGeometry (UnitSpinor)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators ComplexConjugate

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-- Observe equality as a predicate of the initial coin's entanglement. -/
abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ lower upper => lower = upper) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ lower upper => lower < upper) (fun e => nomatch e)

private abbrev equalityStatement : Prop :=
  ∀ (p : ℕ) [NeZero p] (n : ℕ) (c : Fin 2 → ℂ) (hc : UnitSpinor c),
    (geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
      ∀ x : ZMod p, Complex.normSq (walkState p n c (0, x)) =
        Complex.normSq (walkState p n c (1, -x))) ∧
    ((∀ x : ZMod p, Complex.normSq (walkState p n c (0, x)) =
        Complex.normSq (walkState p n c (1, -x))) ↔
      ∀ x : ZMod p, (responseRow p n x).1 * (coinZX c).1 +
        (responseRow p n x).2 * (coinZX c).2 = 0)

/-- Change the entanglement predicate within the full equality criterion. -/
abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p : ℕ) [NeZero p] (n : ℕ) (c : Fin 2 → ℂ) (hc : UnitSpinor c),
    (r.readout () () (geometricEntanglement (walkState p n c))
      (geometricEntanglement (walkState p n cStar)) ↔
      ∀ x : ZMod p, Complex.normSq (walkState p n c (0, x)) =
        Complex.normSq (walkState p n c (1, -x))) ∧
    ((∀ x : ZMod p, Complex.normSq (walkState p n c (0, x)) =
        Complex.normSq (walkState p n c (1, -x))) ↔
      ∀ x : ZMod p, (responseRow p n x).1 * (coinZX c).1 +
        (responseRow p n x).2 * (coinZX c).2 = 0)

private lemma cStar_unit :
    _root_.D5.S3.Quantum.Recovery.FiniteLocalLatitudeGeometry.UnitSpinor cStar := by
  have hs : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  norm_num [D5.S3.Quantum.Recovery.FiniteLocalLatitudeGeometry.UnitSpinor,
    Fin.sum_univ_two, cStar, hs]

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 1 0 cStar cStar_unit).1.mpr
    ((equality_iff 1 0 cStar cStar_unit).1.mp rfl)
  exact (lt_irrefl _) hbad

theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  change (fun upper : ℝ => 0 = upper) = (fun upper : ℝ => 1 = upper) at h
  exact one_ne_zero ((congrFun h 0).mp rfl)

def source_registration : Registration arena equalityStatement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨equality_iff, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality.equality_iff)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ lower upper => lower = upper) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality
