import D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition.CompositionOnlyReadout

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

universe u
noncomputable section

private abbrev Coordinates := Σ V : Type u, Σ _ : WordTerm V, WordTerm V

private abbrev readoutSignature : Signature where
  Params := Coordinates.{u}
  State p := p.1 → Affine
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Affine
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization readoutSignature.{u} :=
  realize readoutSignature (fun _ p x => (xorTerm p.2.1 p.2.2).eval x) (fun e => nomatch e)

private def erased : Realization readoutSignature.{u} :=
  realize readoutSignature (fun _ _ _ => logicWord false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature.{u}
  Law O := ∀ {V : Type u} (left right : WordTerm V) (input : V → Affine),
    O.readout () ⟨V, left, right⟩ input = wordXor (left.eval input) (right.eval input)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro law
  let v : ULift.{u} Unit := ⟨()⟩
  let input : ULift.{u} Unit → Affine := fun _ => logicWord true
  have bad := law (.variable v) (.constant (logicWord false)) input
  exact (by decide +kernel : logicWord false ≠ wordXor (logicWord true) (logicWord false)) bad

private theorem actual_depends : ObservationalDependence readoutSignature.{u} actual := by
  intro _
  let v : ULift.{u} Unit := ⟨()⟩
  refine ⟨⟨ULift.{u} Unit, .variable v, .constant (logicWord false)⟩,
    fun _ => logicWord false, fun _ => logicWord true, ?_⟩
  change (xorTerm (.variable v) (.constant (logicWord false))).eval (fun _ => logicWord false) ≠
    (xorTerm (.variable v) (.constant (logicWord false))).eval (fun _ => logicWord true)
  rw [xorTerm_eval, xorTerm_eval]
  decide +kernel

def family : Registration arena.{u} (type_of% @xorTerm_eval.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@xorTerm_eval.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨erased, fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩
    · intro e
      exact nomatch e
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@xorTerm_eval.{u}) (Realization readoutSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition.xorTerm_eval.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition.CompositionOnlyReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p x => (xorTerm p.2.1 p.2.2).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition.CompositionOnlyReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition.EliminatedTermReadout

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

universe u
noncomputable section

private abbrev Coordinates := Σ V : Type u, WordTerm V

private abbrev readoutSignature : Signature where
  Params := Coordinates.{u}
  State p := p.1 → Affine
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Affine
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization readoutSignature.{u} :=
  realize readoutSignature (fun _ p x => (eliminateXor p.2).eval x) (fun e => nomatch e)

private def erased : Realization readoutSignature.{u} :=
  realize readoutSignature (fun _ _ _ => logicWord false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature.{u}
  Law O := ∀ {V : Type u} (t : WordTerm V),
    withoutXor (eliminateXor t) ∧ ∀ input, O.readout () ⟨V, t⟩ input = t.eval input

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro law
  let v : ULift.{u} Unit := ⟨()⟩
  let input : ULift.{u} Unit → Affine := fun _ => logicWord true
  have bad := (law (.variable v)).2 input
  exact (by decide : logicWord false ≠ logicWord true) bad

private theorem actual_depends : ObservationalDependence readoutSignature.{u} actual := by
  intro _
  let v : ULift.{u} Unit := ⟨()⟩
  refine ⟨⟨ULift.{u} Unit, .variable v⟩, fun _ => logicWord false, fun _ => logicWord true, ?_⟩
  exact (by decide : logicWord false ≠ logicWord true)

def family : Registration arena.{u} (type_of% @eliminating_xor.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eliminating_xor.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨erased, fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩
    · intro e
      exact nomatch e
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eliminating_xor.{u}) (Realization readoutSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition.eliminating_xor.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition.EliminatedTermReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p x => (eliminateXor p.2).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition.EliminatedTermReadout
