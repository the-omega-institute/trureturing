import D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl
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
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl.nand_unrepresentable.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl.nandFamily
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
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl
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
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl.select_unrepresentable.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl.selectFamily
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
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl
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
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl
