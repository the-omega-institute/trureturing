import D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality (exchangeFirstTwo)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev binarySignature : Signature :=
  signature (Term (Fin 2)) (fun _ => Fin 2 → Affine) (fun _ => Affine)

private abbrev unarySignature : Signature :=
  signature (Term Unit) (fun _ => Affine) (fun _ => Affine)

private def unaryActual (routing : Affine → Affine) : Realization unarySignature :=
  realize unarySignature (fun _ t a => t.eval routing (fun _ => a)) (fun e => nomatch e)

private def unaryReplacement (target : Affine → Affine) : Realization unarySignature :=
  realize unarySignature (fun _ _ a => target a) (fun e => nomatch e)

private theorem unary_dependence (routing : Affine → Affine) :
    ObservationalDependence unarySignature (unaryActual routing) := by
  intro role
  cases role
  refine ⟨.variable (), affineCode.symm 0, affineCode.symm 1, ?_⟩
  change affineCode.symm 0 ≠ affineCode.symm 1
  decide +kernel

namespace WithoutComposition

private def actual : Realization binarySignature :=
  realize binarySignature (fun _ t a => t.eval cycleAxes a) (fun e => nomatch e)

private def replacement : Realization binarySignature :=
  realize binarySignature (fun _ _ a => wordXor (a 0) (a 1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := binarySignature
  Law O := ∀ (t : Term (Fin 2)), t.omits .comp → ¬ ∀ a : Fin 2 → Affine,
    O.readout () t a = wordXor (a 0) (a 1)

private theorem rejected : ¬ arena.Law replacement :=
  fun law => law (.variable 0) trivial (fun _ => rfl)

private theorem dependence : ObservationalDependence binarySignature actual := by
  intro role
  cases role
  refine ⟨.variable 0, ![affineCode.symm 0, affineCode.symm 0],
    ![affineCode.symm 1, affineCode.symm 0], ?_⟩
  decide +kernel

def family : Registration arena (type_of% xor_not_represented_without_comp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨xor_not_represented_without_comp, replacement, rejected⟩
  sensitivity := sensitivity arena.Law actual replacement rejected
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    xor_not_represented_without_comp (Realization binarySignature) Unit Unit where
  unitName := .str ``xor_not_represented_without_comp "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize binarySignature (fun _ t a => t.eval cycleAxes a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WithoutComposition

namespace WithoutSwap

private abbrev arena : Arena where
  signature := unarySignature
  Law O := ∀ (t : Term Unit), t.omits .swap → ¬ ∀ a : Affine,
    O.readout () t a = swap a

private theorem rejected : ¬ arena.Law (unaryReplacement swap) :=
  fun law => law (.variable ()) trivial (fun _ => rfl)

def family : Registration arena (type_of% swap_not_represented_without_swap) where
  actual := unaryActual cycleAxes
  bridge := Iff.rfl
  variation := ⟨swap_not_represented_without_swap, unaryReplacement swap, rejected⟩
  sensitivity := sensitivity arena.Law (unaryActual cycleAxes) (unaryReplacement swap) rejected
  dependence := unary_dependence cycleAxes

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    swap_not_represented_without_swap (Realization unarySignature) Unit Unit where
  unitName := .str ``swap_not_represented_without_swap "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize unarySignature (fun _ t a => t.eval cycleAxes (fun _ => a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WithoutSwap

namespace WithoutRouting

private abbrev arena : Arena where
  signature := unarySignature
  Law O := ∀ (t : Term Unit), t.omits .route → ¬ ∀ a : Affine,
    O.readout () t a = cycleAxes a

private theorem rejected : ¬ arena.Law (unaryReplacement cycleAxes) :=
  fun law => law (.variable ()) trivial (fun _ => rfl)

def family : Registration arena (type_of% cycle_not_represented_without_route) where
  actual := unaryActual cycleAxes
  bridge := Iff.rfl
  variation := ⟨cycle_not_represented_without_route, unaryReplacement cycleAxes, rejected⟩
  sensitivity := sensitivity arena.Law (unaryActual cycleAxes) (unaryReplacement cycleAxes) rejected
  dependence := unary_dependence cycleAxes

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cycle_not_represented_without_route (Realization unarySignature) Unit Unit where
  unitName := .str ``cycle_not_represented_without_route "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize unarySignature (fun _ t a => t.eval cycleAxes (fun _ => a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WithoutRouting

namespace FirstTwoExchange

private abbrev arena : Arena where
  signature := unarySignature
  Law O := ∀ (t : Term Unit), ¬ ∀ a : Affine,
    O.readout () t a = cycleAxes a

private theorem rejected : ¬ arena.Law (unaryReplacement cycleAxes) :=
  fun law => law (.variable ()) (fun _ => rfl)

def family : Registration arena (type_of% cycle_not_represented_with_first_two_exchange) where
  actual := unaryActual exchangeFirstTwo
  bridge := Iff.rfl
  variation := ⟨cycle_not_represented_with_first_two_exchange, unaryReplacement cycleAxes, rejected⟩
  sensitivity := sensitivity arena.Law (unaryActual exchangeFirstTwo) (unaryReplacement cycleAxes) rejected
  dependence := unary_dependence exchangeFirstTwo

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cycle_not_represented_with_first_two_exchange (Realization unarySignature) Unit Unit where
  unitName := .str ``cycle_not_represented_with_first_two_exchange "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize unarySignature (fun _ t a => t.eval exchangeFirstTwo (fun _ => a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FirstTwoExchange

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm
