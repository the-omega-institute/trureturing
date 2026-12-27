import D5.S3.Algebra.FiniteRings.FixedPointAffineSpan
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod

/-! Exact source audits for the affine span, its generators, and its dimension. -/

set_option autoImplicit false

namespace Reg.D5.S3.Algebra.FiniteRings.FixedPointAffineSpan

open _root_.D5.S3.Algebra.AxiswiseAffineIdempotents (act comp)
open _root_.D5.S3.Algebra.FiniteRings.FixedPointAffineSpan
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v w

noncomputable section

private abbrev Point := ULift.{u} Unit
private abbrev Binary := ULift.{v} (ZMod 2)
private abbrev Ternary := ULift.{v} (ZMod 3)
private abbrev Coeff := ULift.{w} ℚ

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

set_option linter.checkUnivs false in
private abbrev mapsSignature := signature (Type u × Type v)
  (fun p => p.1 → p.2 × p.2) (fun p => p.1 → p.2 × p.2)

private def mapActual : Realization mapsSignature.{u,v} :=
  realize _ (fun _ _ P => P) (fun e => nomatch e)

private def mapRejected : Realization mapsSignature.{u,v} :=
  realize _ (fun _ _ P i => ((P i).1, (P i).1)) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev factorArena : Arena where
  signature := mapsSignature.{u,v}
  Law r := ∀ {I : Type u} {K : Type v} [Field K] [Fintype K] (P : I → K × K),
    (∃ A B : I → K × K, hasFixedPoint A ∧ hasFixedPoint B ∧ comp A B = P) ↔
      hasFixedPoint (r.readout () (I,K) P) ∨ 2 < Fintype.card K

set_option linter.checkUnivs false in
private abbrev spanArena : Arena where
  signature := mapsSignature.{u,v}
  Law r := ∀ {I : Type u} {K : Type v} [Field K] {R : Type w} [Field R]
    [Fintype K] [Fintype I] [NeZero (Fintype.card K : R)] (P : I → K × K),
    forward R P ∈ fixedSpan R K I ↔
      hasFixedPoint (r.readout () (I,K) P) ∨ Fintype.card K = 2

private theorem identity_fixed {K : Type v} [Field K] :
    hasFixedPoint (fun _ : Point.{u} => ((1 : K),0)) := by
  exact ⟨0, funext (fun i => by simp [act])⟩

private theorem rejected_identity {K : Type v} [Field K] :
    ¬ hasFixedPoint
      (mapRejected.{u,v}.readout () (Point.{u},K) (fun _ => (1,0))) := by
  rintro ⟨x,hx⟩
  have he := congrFun hx (⟨()⟩ : Point.{u})
  change (1 : K) * x ⟨()⟩ + 1 = x ⟨()⟩ at he
  simp at he

private theorem map_depends : ObservationalDependence mapsSignature.{u,v} mapActual.{u,v} := by
  intro _
  refine ⟨(Point.{u}, Binary.{v}), fun _ => (1,0), fun _ => (1,1), ?_⟩
  intro h
  have he : (0 : Binary.{v}) = 1 := congrArg Prod.snd (congrFun h ⟨()⟩)
  exact zero_ne_one he

private theorem factor_rejected : ¬ factorArena.{u,v}.Law mapRejected.{u,v} := by
  intro h
  let P (_ : Point.{u}) : Binary.{v} × Binary.{v} := (1,0)
  have yes := (factor_iff P).mpr (.inl identity_fixed)
  rcases (h P).mp yes with bad | impossible
  · exact rejected_identity bad
  · simp [Fintype.card_ulift, ZMod.card] at impossible

private theorem nonzero_card {K : Type v} [Field K] [Fintype K] :
    NeZero (Fintype.card K : Coeff.{w}) :=
  ⟨fun h => (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card K : ℚ) ≠ 0)
    (congrArg ULift.down h)⟩

private theorem span_rejected : ¬ spanArena.{u,v,w}.Law mapRejected.{u,v} := by
  intro h
  let _ := nonzero_card (K := Ternary.{v})
  let P (_ : Point.{u}) : Ternary.{v} × Ternary.{v} := (1,0)
  have yes : forward Coeff.{w} P ∈ fixedSpan Coeff.{w} Ternary.{v} Point.{u} :=
    Submodule.subset_span ⟨P, identity_fixed, rfl⟩
  rcases (h P).mp yes with bad | impossible
  · exact rejected_identity bad
  · simp [Fintype.card_ulift, ZMod.card] at impossible

def factorSource.{U,V} : Registration factorArena.{U,V} (type_of% @factor_iff.{U,V}) where
  actual := mapActual
  bridge := Iff.rfl
  variation := ⟨@factor_iff.{U,V}, mapRejected, factor_rejected⟩
  sensitivity := sensitivity factorArena.Law mapActual mapRejected factor_rejected
  dependence := map_depends

def spanSource.{U,V,W} : Registration spanArena.{U,V,W} (type_of% @mem_fixedSpan_iff.{U,V,W}) where
  actual := mapActual
  bridge := Iff.rfl
  variation := ⟨@mem_fixedSpan_iff.{U,V,W}, mapRejected, span_rejected⟩
  sensitivity := sensitivity spanArena.Law mapActual mapRejected span_rejected
  dependence := map_depends

private abbrev CardinalityInput := Σ K : Type v, Fintype K

private abbrev powersSignature :=
  signature CardinalityInput.{v} (fun _ => ℕ) (fun _ => ℕ)

private def cardActual : Realization powersSignature.{v} :=
  realize _ (fun _ p d => ((@Fintype.card p.1 p.2) * ((@Fintype.card p.1 p.2) - 1) + 1)^d)
    (fun e => nomatch e)

private def rankActual : Realization powersSignature.{v} :=
  realize _ (fun _ p d => ((@Fintype.card p.1 p.2 - 1)^2 + 2)^d) (fun e => nomatch e)

private def powerRejected : Realization powersSignature.{v} :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev cardArena : Arena where
  signature := powersSignature.{v}
  Law r := ∀ {I : Type u} {K : Type v} [Field K] [Fintype I] [hK : Fintype K],
    Nat.card {P : I → K × K // hasFixedPoint P} = r.readout () ⟨K,hK⟩ (Fintype.card I)

private abbrev rankArena : Arena where
  signature := powersSignature.{v}
  Law r := ∀ {I : Type u} {K : Type v} [Field K] {R : Type w} [Field R]
    [hK : Fintype K] [Fintype I] [NeZero (Fintype.card K : R)],
    Module.finrank R (fixedSpan R K I) = r.readout () ⟨K,hK⟩ (Fintype.card I)

private theorem card_rejected : ¬ cardArena.{u,v}.Law powerRejected.{v} := by
  intro h
  have bad := @h (ULift.{u} (Fin 0)) Binary.{v} inferInstance inferInstance inferInstance
  change Nat.card {P : ULift.{u} (Fin 0) → Binary.{v} × Binary.{v} // hasFixedPoint P} = 0 at bad
  rw [card_fixedPoint] at bad
  simp at bad

private theorem rank_rejected : ¬ rankArena.{u,v,w}.Law powerRejected.{v} := by
  intro h
  let _ := nonzero_card (K := Binary.{v})
  have bad := @h (ULift.{u} (Fin 0)) Binary.{v} inferInstance Coeff.{w}
    inferInstance inferInstance inferInstance inferInstance
  change Module.finrank Coeff.{w} (fixedSpan Coeff.{w} Binary.{v} (ULift.{u} (Fin 0))) = 0 at bad
  rw [finrank_fixedSpan] at bad
  simp at bad

private theorem card_depends : ObservationalDependence powersSignature.{v} cardActual.{v} := by
  intro _
  refine ⟨⟨Binary.{v},inferInstance⟩, 0, 1, ?_⟩
  change (Fintype.card Binary.{v} * (Fintype.card Binary.{v} - 1) + 1)^0 ≠
    (Fintype.card Binary.{v} * (Fintype.card Binary.{v} - 1) + 1)^1
  simp [Fintype.card_ulift, ZMod.card]

private theorem rank_depends : ObservationalDependence powersSignature.{v} rankActual.{v} := by
  intro _
  refine ⟨⟨Binary.{v},inferInstance⟩, 0, 1, ?_⟩
  change ((Fintype.card Binary.{v} - 1)^2 + 2)^0 ≠
    ((Fintype.card Binary.{v} - 1)^2 + 2)^1
  simp [Fintype.card_ulift, ZMod.card]

def cardSource.{U,V} : Registration cardArena.{U,V} (type_of% @card_fixedPoint.{U,V}) where
  actual := cardActual
  bridge := Iff.rfl
  variation := ⟨@card_fixedPoint.{U,V}, powerRejected, card_rejected⟩
  sensitivity := sensitivity cardArena.Law cardActual powerRejected card_rejected
  dependence := card_depends

def rankSource.{U,V,W} : Registration rankArena.{U,V,W} (type_of% @finrank_fixedSpan.{U,V,W}) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@finrank_fixedSpan.{U,V,W}, powerRejected, rank_rejected⟩
  sensitivity := sensitivity rankArena.Law rankActual powerRejected rank_rejected
  dependence := rank_depends

def factorAudit.{U,V} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@factor_iff.{U,V}) (Realization mapsSignature.{U,V}) Unit Unit where
  unitName := .str ``factor_iff "audit"
  realizationName := ``factorSource
  realizationSource := none
  generated := false
  arena := .source ⟨factorArena.{U,V}⟩
  objectArena := .source ⟨factorArena.{U,V}⟩
  catalog := .anonymous
  localNames := false
  realization := .source factorArena.{U,V} ⟨factorSource.{U,V}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some mapActual.{U,V}
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.FiniteRings.FixedPointAffineSpan
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def spanAudit.{U,V,W} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mem_fixedSpan_iff.{U,V,W}) (Realization mapsSignature.{U,V}) Unit Unit where
  unitName := .str ``mem_fixedSpan_iff "audit"
  realizationName := ``spanSource
  realizationSource := none
  generated := false
  arena := .source ⟨spanArena.{U,V,W}⟩
  objectArena := .source ⟨spanArena.{U,V,W}⟩
  catalog := .anonymous
  localNames := false
  realization := .source spanArena.{U,V,W} ⟨spanSource.{U,V,W}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some mapActual.{U,V}
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.FiniteRings.FixedPointAffineSpan
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def cardAudit.{U,V} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@card_fixedPoint.{U,V}) (Realization powersSignature.{V}) Unit Unit where
  unitName := .str ``card_fixedPoint "audit"
  realizationName := ``cardSource
  realizationSource := none
  generated := false
  arena := .source ⟨cardArena.{U,V}⟩
  objectArena := .source ⟨cardArena.{U,V}⟩
  catalog := .anonymous
  localNames := false
  realization := .source cardArena.{U,V} ⟨cardSource.{U,V}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some cardActual.{V}
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.FiniteRings.FixedPointAffineSpan
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rankAudit.{U,V,W} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@finrank_fixedSpan.{U,V,W}) (Realization powersSignature.{V}) Unit Unit where
  unitName := .str ``finrank_fixedSpan "audit"
  realizationName := ``rankSource
  realizationSource := none
  generated := false
  arena := .source ⟨rankArena.{U,V,W}⟩
  objectArena := .source ⟨rankArena.{U,V,W}⟩
  catalog := .anonymous
  localNames := false
  realization := .source rankArena.{U,V,W} ⟨rankSource.{U,V,W}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some rankActual.{V}
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.FiniteRings.FixedPointAffineSpan
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.FiniteRings.FixedPointAffineSpan
