import D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev nandSignature : Signature :=
  signature (Σ _ : Term Bool, Bool) (fun _ => Bool) (fun _ => Affine)

private def nandActual : Realization nandSignature :=
  realize nandSignature (fun _ p y => p.1.word.eval (fun i => logicWord (if i then y else p.2)))
    (fun e => nomatch e)

private def nandReplacement : Realization nandSignature :=
  realize nandSignature (fun _ p y => logicWord (!(p.2 && y))) (fun e => nomatch e)

private abbrev nandArena : Arena where
  signature := nandSignature
  Law O := ∀ t : Term Bool, ¬ ∀ x y : Bool, O.readout () ⟨t, x⟩ y = logicWord (!(x && y))

private theorem nand_rejected : ¬ nandArena.Law nandReplacement :=
  fun law => law (.variable false) (fun _ _ => rfl)

private theorem nand_dependence : ObservationalDependence nandSignature nandActual := by
  intro role
  cases role
  exact ⟨⟨.variable true, false⟩, false, true, by decide +kernel⟩

def nandFamily : Registration nandArena (type_of% @nand_unrepresentable) where
  actual := nandActual
  bridge := Iff.rfl
  variation := ⟨@nand_unrepresentable, nandReplacement, nand_rejected⟩
  sensitivity := sensitivity nandArena.Law nandActual nandReplacement nand_rejected
  dependence := nand_dependence

def nandAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nand_unrepresentable) (Realization nandSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl.nand_unrepresentable.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl.nandFamily
  realizationSource := none
  generated := false
  arena := .source ⟨nandArena⟩
  objectArena := .source ⟨nandArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source nandArena ⟨nandFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize nandSignature
    (fun _ p y => p.1.word.eval (fun i => logicWord (if i then y else p.2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev selectSignature : Signature :=
  signature (Σ _ : Term (Fin 3), Σ _ : Bool, Affine) (fun _ => Affine) (fun _ => Affine)

private def selectActual : Realization selectSignature :=
  realize selectSignature (fun _ p b => p.1.word.eval (fun i => ![logicWord p.2.1, p.2.2, b] i))
    (fun e => nomatch e)

private def selectReplacement : Realization selectSignature :=
  realize selectSignature (fun _ p b => if p.2.1 then b else p.2.2) (fun e => nomatch e)

private abbrev selectArena : Arena where
  signature := selectSignature
  Law O := ∀ t : Term (Fin 3), ¬ ∀ (c : Bool) (a b : Affine),
    O.readout () ⟨t, c, a⟩ b = if c then b else a

private theorem select_rejected : ¬ selectArena.Law selectReplacement :=
  fun law => law (.variable 0) (fun _ _ _ => rfl)

private theorem select_dependence : ObservationalDependence selectSignature selectActual := by
  intro role
  cases role
  exact ⟨⟨.variable 2, false, logicWord false⟩, logicWord false, logicWord true, by decide +kernel⟩

def selectFamily : Registration selectArena (type_of% @select_unrepresentable) where
  actual := selectActual
  bridge := Iff.rfl
  variation := ⟨@select_unrepresentable, selectReplacement, select_rejected⟩
  sensitivity := sensitivity selectArena.Law selectActual selectReplacement select_rejected
  dependence := select_dependence

def selectAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@select_unrepresentable) (Realization selectSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl.select_unrepresentable.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl.selectFamily
  realizationSource := none
  generated := false
  arena := .source ⟨selectArena⟩
  objectArena := .source ⟨selectArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source selectArena ⟨selectFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize selectSignature
    (fun _ p b => p.1.word.eval (fun i => ![logicWord p.2.1, p.2.2, b] i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl.AffineRectangle

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

universe u
noncomputable section

private abbrev Coordinates := Σ V : Type u, Term V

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
  realize readoutSignature (fun _ p x => p.2.word.eval x) (fun e => nomatch e)

private def erased : Realization readoutSignature.{u} :=
  realize readoutSignature (fun _ _ _ => logicWord false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature.{u}
  Law O := ∀ {V : Type u} (t : Term V) (a b c d : V → Affine),
    (∀ i, wordXor (a i) (d i) = wordXor (b i) (c i)) →
    wordXor (O.readout () ⟨V, t⟩ a) (t.word.eval d) = wordXor (t.word.eval b) (t.word.eval c)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro law
  let v : ULift.{u} Unit := ⟨()⟩
  let high : ULift.{u} Unit → Affine := fun _ => logicWord true
  let low : ULift.{u} Unit → Affine := fun _ => logicWord false
  have bad := law (.variable v) high high low low (fun _ => rfl)
  exact (by decide +kernel :
    wordXor (logicWord false) (logicWord false) ≠ wordXor (logicWord true) (logicWord false)) bad

private theorem actual_depends : ObservationalDependence readoutSignature.{u} actual := by
  intro role
  cases role
  let v : ULift.{u} Unit := ⟨()⟩
  exact ⟨⟨ULift.{u} Unit, .variable v⟩, fun _ => logicWord false, fun _ => logicWord true,
    (by decide : logicWord false ≠ logicWord true)⟩

def family : Registration arena.{u} (type_of% @Term.eval_rectangle.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Term.eval_rectangle.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨erased, fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩
    · intro e
      exact nomatch e
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Term.eval_rectangle.{u}) (Realization readoutSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl.Term.eval_rectangle.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl.AffineRectangle.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p x => p.2.word.eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl.AffineRectangle
