import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.OneWaySchurPhase

noncomputable section
namespace Reg.D5.S3.Quantum.Measurement.OneWaySchurPhase

open Matrix
open scoped ComplexOrder MatrixOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.OneWaySchurPhase

abbrev inputSignature : Signature where
  Params := Type
  State a := Joint a
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ a := Joint a
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization inputSignature :=
  realize inputSignature (fun _ _ X => X) (fun e => nomatch e)

def discarded : Realization inputSignature :=
  realize inputSignature (fun _ _ _ => 0) (fun e => nomatch e)

/-- The input passed to the physical protocol is the selected occurrence. -/
abbrev arena : Arena where
  signature := inputSignature
  Law Q := ∀ {a : Type} [Fintype a] [DecidableEq a] (R : Joint a) (_ : R.PosSemidef)
      (_ : ∀ i, R i i = 1), Semicausal R ↔ ∃ p : Protocol a,
      p.count ≤ 2 * Fintype.card a ∧ ∀ X : Joint a, p.apply (Q.readout () a X) = R.hadamard X

private theorem discarding_fails : ¬ arena.Law discarded := by
  intro h
  have causal : Semicausal (1 : Joint Unit) := by
    intro X Y hXY
    ext i j
    cases i
    cases j
    simpa [aliceMarginal, Matrix.hadamard, Matrix.one_apply, Matrix.toBlocks₁₁,
           Matrix.toBlocks₂₂] using congrFun (congrFun hXY ()) ()
  obtain ⟨p, _, law⟩ := (h (1 : Joint Unit) PosSemidef.one (fun _ => by simp)).mp causal
  have entry := congrFun (congrFun (law 1) (.inl ())) (.inl ())
  simp [discarded, realize, Protocol.apply, Matrix.hadamard, Matrix.one_apply] at entry

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_way_iff_semicausal, discarded, discarding_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨discarded, fun j h => (h (Subsingleton.elim j i)).elim, rfl, discarding_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨Unit, 0, 1, ?_⟩
    intro h
    have entry := congrFun (congrFun h (.inl ())) (.inl ())
    change (0 : ℂ) = (1 : ℂ) at entry
    exact zero_ne_one entry

def sourceRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@one_way_iff_semicausal) (Realization inputSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.OneWaySchurPhase.one_way_iff_semicausal.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.OneWaySchurPhase.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize inputSignature (fun _ _ X => X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.OneWaySchurPhase
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body",
                "arg", "body", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.OneWaySchurPhase
