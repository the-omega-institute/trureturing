import D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

namespace Locality

private abbrev Parameters := Σ _ : WordTerm Bool, Σ _ : Bool, Fin 6

private abbrev readoutSignature : Signature :=
  signature Parameters (fun _ => Fin 4) (fun _ => Affine)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p s => p.1.eval (inputs p.2.2 s)) (fun e => nomatch e)

private def target (tag : Bool) (q : Fin 6) (s : Fin 4) : Affine :=
  affineCode.symm (if tag then
    (((compile biTagReference (by decide)).wordTable.get q).get s).2
  else
    (((compile biTagReference (by decide)).wordTable.get q).get s).1)

private def replacement : Realization readoutSignature :=
  realize readoutSignature (fun _ p s => target p.2.1 p.2.2 s) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (t : WordTerm Bool) (tag : Bool), ¬ ∀ (q : Fin 6) (s : Fin 4),
    O.readout () ⟨t, tag, q⟩ s = target tag q s

private theorem replacement_fails : ¬ arena.Law replacement :=
  fun law => law (.variable false) false (fun _ _ => rfl)

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  exact ⟨⟨.variable true, false, 0⟩, 0, 1, by decide +kernel⟩

def family : Registration arena (type_of% @no_local_output) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@no_local_output, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual replacement replacement_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_local_output) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController.no_local_output.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController.Locality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p s => p.1.eval (inputs p.2.2 s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Locality

namespace Routing

private abbrev readoutSignature : Signature :=
  signature Cell (fun _ => Cell) (fun _ => Affine × Affine)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ q s => routed (constant q) (constant s)) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => (identity, identity)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ q s : Cell, O.readout () q s =
    (⟨(1, 1, 1), s⟩, exchangeFirstTwo (wordXor (swap (constant q)) (constant s)))

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law (0, 0, 0) (1, 0, 0)
  exact (by decide : (0 : Fin 4) ≠ 1) (congrArg (fun p : Affine × Affine => p.1.shift.1) h)

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(0, 0, 0), (0, 0, 0), (1, 0, 0), ?_⟩
  change routed (constant (0, 0, 0)) (constant (0, 0, 0)) ≠
    routed (constant (0, 0, 0)) (constant (1, 0, 0))
  rw [routed_eq, routed_eq]
  decide +kernel

def family : Registration arena (type_of% @routed_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@routed_eq, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@routed_eq) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController.routed_eq.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController.Routing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ q s => routed (constant q) (constant s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Routing

namespace Control

private abbrev readoutSignature : Signature :=
  signature (Fin 6) (fun _ => Fin 4) (fun _ => Word × Word)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ q s => controlWords q s) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ q s, O.readout () q s = ((compile biTagReference (by decide)).wordTable.get q).get s

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have halt : (((compile biTagReference (by decide)).wordTable.get 5).get 0).2 =
      (13 : Word) := by
    decide +kernel
  have conflict : (0 : Word) = 13 := by
    calc
      (0 : Word) = (erased.readout () 5 0).2 := rfl
      _ = _ := congrArg Prod.snd (law 5 0)
      _ = 13 := halt
  exact (by decide : (0 : Word) ≠ 13) conflict

private theorem distinguish (same : controlWords 0 0 = controlWords 0 3) : False := by
  have first : (((compile biTagReference (by decide)).wordTable.get 0).get 0).1 =
      (0 : Word) := by
    decide +kernel
  have last : (((compile biTagReference (by decide)).wordTable.get 0).get 3).1 =
      (1 : Word) := by
    decide +kernel
  have conflict : (0 : Word) = 1 := by
    calc
      (0 : Word) = _ := first.symm
      _ = (controlWords 0 0).1 := (congrArg Prod.fst (controlWords_eq_table 0 0)).symm
      _ = (controlWords 0 3).1 := congrArg Prod.fst same
      _ = _ := congrArg Prod.fst (controlWords_eq_table 0 3)
      _ = 1 := last
  exact (by decide : (0 : Word) ≠ 1) conflict

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨0, 0, 3, ?_⟩
  dsimp only [actual, realize]
  exact distinguish

def family : Registration arena (type_of% @controlWords_eq_table) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@controlWords_eq_table, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@controlWords_eq_table) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController.controlWords_eq_table.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController.Control.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ q s => controlWords q s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Control

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.OneExchangeController
