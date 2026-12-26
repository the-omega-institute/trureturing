import D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout

/-! These audits observe the evaluations covered by the exchange-free comparison. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev nandSignature : Signature :=
  signature (Σ _ : WordTerm (Fin 2), Bool) (fun _ => Bool) (fun _ => Affine)

private def nandActual : Realization nandSignature :=
  realize nandSignature (fun _ p y => p.1.eval (fun i => ![logicWord p.2, logicWord y] i))
    (fun e => nomatch e)

private def nandReplacement : Realization nandSignature :=
  realize nandSignature (fun _ p y => logicWord (!(p.2 && y))) (fun e => nomatch e)

private abbrev nandArena : Arena where
  signature := nandSignature
  Law O := ∀ (t : WordTerm (Fin 2)), withoutExchange t → ¬ ∀ x y : Bool,
    O.readout () ⟨t, x⟩ y = logicWord (!(x && y))

private theorem nand_rejected : ¬ nandArena.Law nandReplacement :=
  fun law => law (.variable 0) trivial (fun _ _ => rfl)

private theorem nand_dependence : ObservationalDependence nandSignature nandActual := by
  intro role
  cases role
  exact ⟨⟨.variable 1, false⟩, false, true, by decide +kernel⟩

def nandFamily : Registration nandArena (type_of% @nand_unrepresentable) where
  actual := nandActual
  bridge := Iff.rfl
  variation := ⟨@nand_unrepresentable, nandReplacement, nand_rejected⟩
  sensitivity := sensitivity nandArena.Law nandActual nandReplacement nand_rejected
  dependence := nand_dependence

def nandAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nand_unrepresentable) (Realization nandSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl.nand_unrepresentable.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl.nandFamily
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
    (fun _ p y => p.1.eval (fun i => ![logicWord p.2, logicWord y] i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev selectSignature : Signature :=
  signature (Σ _ : WordTerm (Fin 3), Σ _ : Bool, Affine) (fun _ => Affine) (fun _ => Affine)

private def selectActual : Realization selectSignature :=
  realize selectSignature (fun _ p b => p.1.eval (fun i => ![logicWord p.2.1, p.2.2, b] i))
    (fun e => nomatch e)

private def selectReplacement : Realization selectSignature :=
  realize selectSignature (fun _ p b => if p.2.1 then b else p.2.2) (fun e => nomatch e)

private abbrev selectArena : Arena where
  signature := selectSignature
  Law O := ∀ (t : WordTerm (Fin 3)), withoutExchange t → ¬ ∀ (c : Bool) (a b : Affine),
    O.readout () ⟨t, c, a⟩ b = if c then b else a

private theorem select_rejected : ¬ selectArena.Law selectReplacement :=
  fun law => law (.variable 0) trivial (fun _ _ _ => rfl)

private theorem select_dependence : ObservationalDependence selectSignature selectActual := by
  intro role
  cases role
  exact ⟨⟨.variable 2, false, logicWord false⟩, logicWord false, logicWord true,
    by decide +kernel⟩

def selectFamily : Registration selectArena (type_of% @select_unrepresentable) where
  actual := selectActual
  bridge := Iff.rfl
  variation := ⟨@select_unrepresentable, selectReplacement, select_rejected⟩
  sensitivity := sensitivity selectArena.Law selectActual selectReplacement select_rejected
  dependence := select_dependence

def selectAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@select_unrepresentable) (Realization selectSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl.select_unrepresentable.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl.selectFamily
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
    (fun _ p b => p.1.eval (fun i => ![logicWord p.2.1, p.2.2, b] i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl.ReencodedTerm

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

universe u

noncomputable section

private abbrev evalSignature : Signature :=
  signature (Σ V : Type u, WordTerm V) (fun p => p.1 → Affine) (fun _ => Affine)

private def actual : Realization evalSignature.{u} :=
  realize evalSignature (fun _ p input => (ontoAffineTerm p.2).eval input) (fun e => nomatch e)

private def erased : Realization evalSignature.{u} :=
  realize evalSignature (fun _ _ _ => logicWord false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := evalSignature.{u}
  Law O := ∀ {V : Type u} (t : WordTerm V), withoutExchange t → ∀ input : V → Affine,
    O.readout () ⟨V, t⟩ input = t.eval input

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro law
  let v : ULift.{u} Unit := ⟨()⟩
  have bad := law (.variable v) trivial (fun _ => logicWord true)
  exact (by decide : logicWord false ≠ logicWord true) bad

private theorem actual_depends : ObservationalDependence evalSignature.{u} actual := by
  intro role
  cases role
  let v : ULift.{u} Unit := ⟨()⟩
  exact ⟨⟨ULift.{u} Unit, .variable v⟩, fun _ => logicWord false, fun _ => logicWord true,
    (by decide : logicWord false ≠ logicWord true)⟩

def family : Registration arena.{u} (type_of% @eval_ontoAffineTerm.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eval_ontoAffineTerm.{u}, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_ontoAffineTerm.{u}) (Realization evalSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl.eval_ontoAffineTerm.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl.ReencodedTerm.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evalSignature (fun _ p input => (ontoAffineTerm p.2).eval input)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl
    definition := none
    coordinates := #[0, 1]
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
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl.ReencodedTerm
