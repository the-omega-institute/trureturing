import D5.S3.LinearAlgebra.Matrix.RingGramIdentity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the finite sequence of pairs in the identities for two-vector Gram determinants. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.RingGramIdentity

open _root_.D5.S3.LinearAlgebra.Matrix.RingGramIdentity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (CommRingOps QuadPoly FiniteRatio intRing intRingLaws rationalRing)
open Omega.LagrangeSchur
open Omega.LagrangeSchur.ComplexGram (ComplexPair sumNorm innerSum)

noncomputable section

namespace RingLagrangeGram

private abbrev sig : Signature :=
  signature Type (fun A => Sequence (CoordinatePair A)) (fun A => Sequence (CoordinatePair A))

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- Every sequence is replaced by the empty one. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => .nil) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (xs : Sequence (CoordinatePair A)),
      r.eqv (r.sub (r.mul (sumU2 r xs) (sumV2 r xs)) (r.square (sumUV r xs)))
        (Sequence.sumPairs r.zero r.add
          (fun p q => r.square (r.sub (r.mul p.u q.v) (r.mul q.u p.v))) (R.readout () A xs))

/-- The integer vectors `u = (1, 0)` and `v = (0, 1)`. -/
private def basis : Sequence (CoordinatePair Int) :=
  .cons (.of 1 0) (.cons (.of 0 1) .nil)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (1 : Int) = 0 from h intRing intRingLaws basis) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨Int, .nil, basis, fun h => Sequence.noConfusion rfl (heq_of_eq h)⟩

def source : Registration arena (type_of% @ring_lagrange_gram) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ring_lagrange_gram, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ring_lagrange_gram) (Realization sig) Unit Unit where
  unitName := .str ``ring_lagrange_gram "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RingGramIdentity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RingLagrangeGram

namespace RingHermitianLagrangeGram

private abbrev Params := Σ A : Type, Σ relation : A → A → Prop, CommRingOps A relation

private abbrev sig : Signature :=
  signature Params (fun p => Sequence (ComplexPair p.2.2)) (fun p => Sequence (ComplexPair p.2.2))

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- Every sequence is replaced by the empty one. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => .nil) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (xs : Sequence (ComplexPair r)),
      r.eqv
        (r.sub (r.mul (sumNorm r CoordinatePair.u xs) (sumNorm r CoordinatePair.v xs))
          (QuadPoly.norm r (innerSum r xs)))
        (Sequence.sumPairs r.zero r.add (fun p q => QuadPoly.norm r
          (QuadPoly.sub r (QuadPoly.mul r p.u q.v) (QuadPoly.mul r q.u p.v)))
          (R.readout () ⟨A, relation, r⟩ xs))

/-- The Gaussian integer vectors `u = (1, 0)` and `v = (0, 1)`. -/
private def basis : Sequence (ComplexPair intRing) :=
  .cons (.of (.pair 1 0) (.pair 0 0)) (.cons (.of (.pair 0 0) (.pair 1 0)) .nil)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (1 : Int) = 0 from h intRing intRingLaws basis) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨⟨Int, Eq, intRing⟩, .nil, basis, fun h => Sequence.noConfusion rfl (heq_of_eq h)⟩

def source : Registration arena (type_of% @ring_hermitian_lagrange_gram) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ring_hermitian_lagrange_gram, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ring_hermitian_lagrange_gram) (Realization sig) Unit Unit where
  unitName := .str ``ring_hermitian_lagrange_gram "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RingGramIdentity
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RingHermitianLagrangeGram

namespace RationalHermitianCauchySchwarz

private abbrev sig : Signature :=
  signature Unit (fun _ => Sequence (ComplexPair rationalRing))
    (fun _ => Sequence (ComplexPair rationalRing))

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- The one-entry vectors `u = (1)` and `v = (1)`. -/
private def unit : Sequence (ComplexPair rationalRing) :=
  .cons (.of (.one rationalRing) (.one rationalRing)) .nil

/-- Every sequence is replaced by the one with the single pair `(1, 1)`. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => unit) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ xs : Sequence (ComplexPair rationalRing),
      (QuadPoly.norm rationalRing (innerSum rationalRing (R.readout () () xs))).Le
        ((sumNorm rationalRing CoordinatePair.u xs).mul
          (sumNorm rationalRing CoordinatePair.v xs))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (1 : Int) ≤ 0 from h .nil) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .nil, unit, fun h => Sequence.noConfusion rfl (heq_of_eq h)⟩

def source : Registration arena (type_of% @rational_hermitian_cauchy_schwarz) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rational_hermitian_cauchy_schwarz, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_hermitian_cauchy_schwarz) (Realization sig) Unit Unit where
  unitName := .str ``rational_hermitian_cauchy_schwarz "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RingGramIdentity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RationalHermitianCauchySchwarz

end

end Reg.D5.S3.LinearAlgebra.Matrix.RingGramIdentity
