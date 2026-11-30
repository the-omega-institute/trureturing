import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Interpolation.PortSpacingReciprocal
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of the affine reciprocal and polynomial-numerator laws. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Interpolation.PortSpacingReciprocal

universe u
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.PortSpacingReciprocal
open LeanInformationAudit
open scoped BigOperators Polynomial

private abbrev equalitySignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def equalityActual : Realization equalitySignature :=
  realize equalitySignature (fun _ _ x y => x = y) (fun e => nomatch e)

private def equalityRejected : Realization equalitySignature :=
  realize equalitySignature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem equalityDependence : ObservationalDependence equalitySignature equalityActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hz : (0 : ℝ) = 1 := Eq.mpr (congrFun h (1 : ℝ)) rfl
  exact zero_ne_one hz

private abbrev reciprocalArena : Arena where
  signature := equalitySignature
  Law R := ∀ {ι : Type u} [DecidableEq ι] (s : Finset ι) (offsets : ι → ℝ)
    (_hu : Set.InjOn offsets ↑s) (_hs : s.Nonempty) (b eps : ℝ)
    (_hden : ∀ j ∈ s, b + eps * offsets j ≠ 0),
    R.readout () ()
      (∑ j ∈ s, Lagrange.nodalWeight s offsets j / (b + eps * offsets j))
      ((-eps) ^ (s.card - 1) / (∏ j ∈ s, (b + eps * offsets j)))

private theorem reciprocalRejected : ¬ reciprocalArena.{u}.Law equalityRejected := by
  intro h
  exact @h (ULift.{u} Unit) inferInstance {⟨()⟩} (fun _ => 0)
    (fun x _ y _ _ => Subsingleton.elim x y) ⟨⟨()⟩, by simp⟩ 1 0
    (fun _ _ => by norm_num)

def reciprocalFamily : Registration reciprocalArena.{u} (type_of% @sum_nodalWeight_div_affine.{u}) where
  actual := equalityActual
  bridge := Iff.rfl
  variation := ⟨@sum_nodalWeight_div_affine.{u}, equalityRejected, reciprocalRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    reciprocalArena.Law equalityActual equalityRejected reciprocalRejected
  dependence := equalityDependence

def reciprocalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_nodalWeight_div_affine.{u}) (Realization equalitySignature) Unit Unit where
  unitName := `PortSpacingReciprocal.sum_nodalWeight_div_affine.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.PortSpacingReciprocal.reciprocalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨reciprocalArena⟩
  objectArena := .source ⟨reciprocalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source reciprocalArena ⟨reciprocalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize equalitySignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.PortSpacingReciprocal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev numeratorArena : Arena where
  signature := equalitySignature
  Law R := ∀ {ι : Type u} [DecidableEq ι] (s : Finset ι) (offsets : ι → ℝ)
    (_hu : Set.InjOn offsets ↑s) (_hs : s.Nonempty) (b eps : ℝ)
    (Q : ℝ[X]) (_hQ : Q.degree ≤ ↑(s.card - 1))
    (_hden : ∀ j ∈ s, b + eps * offsets j ≠ 0),
    R.readout () ()
      (∑ j ∈ s, Lagrange.nodalWeight s offsets j * Q.eval (-eps * offsets j) /
        (b + eps * offsets j))
      ((-eps) ^ (s.card - 1) * Q.eval b / (∏ j ∈ s, (b + eps * offsets j)))

private theorem numeratorRejected : ¬ numeratorArena.{u}.Law equalityRejected := by
  intro h
  exact @h (ULift.{u} Unit) inferInstance {⟨()⟩} (fun _ => 0)
    (fun x _ y _ _ => Subsingleton.elim x y) ⟨⟨()⟩, by simp⟩ 1 0 0 (by simp)
    (fun _ _ => by norm_num)

def numeratorFamily : Registration numeratorArena.{u} (type_of% @sum_nodalWeight_mul_eval_div_affine.{u}) where
  actual := equalityActual
  bridge := Iff.rfl
  variation := ⟨@sum_nodalWeight_mul_eval_div_affine.{u}, equalityRejected, numeratorRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    numeratorArena.Law equalityActual equalityRejected numeratorRejected
  dependence := equalityDependence

def numeratorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_nodalWeight_mul_eval_div_affine.{u}) (Realization equalitySignature) Unit Unit where
  unitName := `PortSpacingReciprocal.sum_nodalWeight_mul_eval_div_affine.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.PortSpacingReciprocal.numeratorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨numeratorArena⟩
  objectArena := .source ⟨numeratorArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source numeratorArena ⟨numeratorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize equalitySignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.PortSpacingReciprocal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Interpolation.PortSpacingReciprocal
