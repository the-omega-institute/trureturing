import D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality.Exchange

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev exchangeSignature : Signature :=
  signature (WordTerm Unit) (fun _ => Affine) (fun _ => Affine)

private def actual : Realization exchangeSignature :=
  realize exchangeSignature (fun _ t f => t.eval (fun _ => f)) (fun e => nomatch e)

private def replacement : Realization exchangeSignature :=
  realize exchangeSignature (fun _ _ f => exchangeFirstTwo f) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := exchangeSignature
  Law O := ∀ t : WordTerm Unit, ¬ ∀ f : Affine, O.readout () t f = exchangeFirstTwo f

private theorem replacement_fails : ¬ arena.Law replacement := by
  intro law
  exact law (.variable ()) (fun _ => rfl)

private theorem actual_depends : ObservationalDependence exchangeSignature actual := by
  intro role
  cases role
  exact ⟨.variable (), constant (0, 0, 0), constant (0, 1, 0), by decide +kernel⟩

def family : Registration arena (type_of% @exchange_not_represented) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchange_not_represented, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual replacement replacement_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exchange_not_represented) (Realization exchangeSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality.exchange_not_represented.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality.Exchange.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exchangeSignature (fun _ t f => t.eval (fun _ => f)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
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

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality.Exchange


namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality.Agreement

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

universe u
noncomputable section

private abbrev Coordinates := Σ V : Type u, Σ _ : WordTerm V, Fin 3

private abbrev agreementSignature : Signature where
  Params := Coordinates.{u}
  State p := p.1 → Affine
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Fin 4 × Fin 4
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization agreementSignature.{u} :=
  realize agreementSignature (fun _ p x => axisPair p.2.2 (p.2.1.eval x))
    (fun e => nomatch e)

private def erased : Realization agreementSignature.{u} :=
  realize agreementSignature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := agreementSignature.{u}
  Law O := ∀ {V : Type u} (t : WordTerm V) (i : Fin 3) (a b : V → Affine),
    (∀ x, axisPair i (a x) = axisPair i (b x)) →
    O.readout () ⟨V, t, i⟩ a = axisPair i (t.eval b)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro law
  let input : ULift.{u} Unit → Affine := fun _ => constant (1, 0, 0)
  have h := law (.variable (ULift.up ())) 0 input input (fun _ => rfl)
  exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.snd h)

private theorem actual_depends : ObservationalDependence agreementSignature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Unit, .variable (ULift.up ()), 0⟩, fun _ => constant (0, 0, 0),
    fun _ => constant (1, 0, 0), ?_⟩
  change ((0, 0) : Fin 4 × Fin 4) ≠ (0, 1)
  decide

def family : Registration arena.{u} (type_of% @WordTerm.eval_axis_congr.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@WordTerm.eval_axis_congr.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨erased, fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩
    · intro e
      exact nomatch e
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@WordTerm.eval_axis_congr.{u}) (Realization agreementSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality.WordTerm.eval_axis_congr.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality.Agreement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize agreementSignature (fun _ p x => axisPair p.2.2 (p.2.1.eval x))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality.Agreement
