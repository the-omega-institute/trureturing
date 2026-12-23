import D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.Rat
import Mathlib.FieldTheory.Finite.GaloisField

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
  (shear diagonalMaps shear_closure)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

open private triangularMaps from D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators

universe u v
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false

private abbrev Coordinates := Σ _ : Type u, Σ K : Type v, Field K
private abbrev State (ι : Type u) (K : Type v) := K × K × (ι → K)

private abbrev closureSignature : Signature where
  Params := Coordinates.{u,v}
  State p := Set (Function.End (State p.1 p.2.1))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Submonoid (Function.End (State p.1 p.2.1))
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization closureSignature.{u,v} :=
  realize closureSignature (fun _ _ generators => Submonoid.closure generators) (fun e => nomatch e)

private def rejected : Realization closureSignature.{u,v} :=
  realize closureSignature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := closureSignature.{u,v}
  Law R := ∀ {ι : Type u} {K : Type v} [Field K],
    R.readout () ⟨ι, K, ‹Field K›⟩ (insert (shear : Function.End (State ι K)) diagonalMaps) =
      triangularMaps

private theorem closure_not_bot {ι : Type u} {K : Type v} [Field K] :
    Submonoid.closure (insert (shear : Function.End (State ι K)) diagonalMaps) ≠ ⊥ := by
  intro eq
  have member : (shear : Function.End (State ι K)) ∈
      Submonoid.closure (insert shear diagonalMaps) :=
    Submonoid.subset_closure (Set.mem_insert _ _)
  rw [eq, Submonoid.mem_bot] at member
  have e := congrArg (fun f : Function.End (State ι K) => (f (0, 1, fun _ => 0)).1) member
  change (0 : K) + 1 = 0 at e
  simp at e

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have bad : (⊥ : Submonoid (Function.End (State (ULift.{u} Unit) (ULift.{v} ℚ)))) =
      triangularMaps := law
  exact (closure_not_bot (ι := ULift.{u} Unit) (K := ULift.{v} ℚ))
    (shear_closure.trans bad.symm)

private theorem actual_dependence : ObservationalDependence closureSignature.{u,v} actual := by
  intro role
  cases role
  refine ⟨⟨ULift.{u} Unit, ULift.{v} ℚ, inferInstance⟩,
    insert shear diagonalMaps, ∅, ?_⟩
  change Submonoid.closure (insert (shear : Function.End (State (ULift.{u} Unit) (ULift.{v} ℚ)))
    diagonalMaps) ≠ Submonoid.closure ∅
  rw [Submonoid.closure_empty]
  exact closure_not_bot

def family : Registration arena (type_of% @shear_closure.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shear_closure.{u,v}, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro other different
      exact False.elim (different (Subsingleton.elim _ _))
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shear_closure.{u,v}) (Realization closureSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.shear_closure.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize closureSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
    definition := none
    -- The original inserted generator also captures the Field dictionary.
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]


universe t s o

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators (exchange exchange_closure ncard_exchange_closure
  evaluate evaluate_injective Parameters)
open private diagonalThenExchange from D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators

private theorem sensitivity_of_rejection {S : Signature.{t,s,0,o,0}}
    (law : Realization S → Prop) (actual rejected : Realization S)
    (oneRole : ∀ i j : S.Role, i = j) (noAnchors : IsEmpty S.Anchor) (h : ¬ law rejected) :
    Sensitivity ⟨S, law⟩ actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, ?_, h⟩
    · intro j hne
      exact (hne (oneRole j i)).elim
    · funext e
      exact (noAnchors.false e).elim
  · intro e
    exact (noAnchors.false e).elim

private abbrev exchangeArena : Arena where
  signature := closureSignature.{u,v}
  Law R := ∀ {ι : Type u} {K : Type v} [Field K],
    R.readout () ⟨ι, K, ‹Field K›⟩ (insert (exchange : Function.End (State ι K)) diagonalMaps) =
      diagonalThenExchange

private theorem exchange_closure_not_bot {ι : Type u} {K : Type v} [Field K] :
    Submonoid.closure (insert (exchange : Function.End (State ι K)) diagonalMaps) ≠ ⊥ := by
  intro eq
  have member : (exchange : Function.End (State ι K)) ∈
      Submonoid.closure (insert exchange diagonalMaps) :=
    Submonoid.subset_closure (Set.mem_insert _ _)
  rw [eq, Submonoid.mem_bot] at member
  have e := congrArg (fun f : Function.End (State ι K) => (f (0, 1, fun _ => 0)).1) member
  change (1 : K) = 0 at e
  exact one_ne_zero e

private theorem exchange_rejected_fails : ¬ exchangeArena.{u,v}.Law rejected := by
  intro law
  have bad : (⊥ : Submonoid (Function.End (State (ULift.{u} Unit) (ULift.{v} ℚ)))) =
      diagonalThenExchange := law
  exact (exchange_closure_not_bot (ι := ULift.{u} Unit) (K := ULift.{v} ℚ))
    (exchange_closure.trans bad.symm)

private theorem exchange_dependence : ObservationalDependence closureSignature.{u,v} actual := by
  intro role
  refine ⟨⟨ULift.{u} Unit, ULift.{v} ℚ, inferInstance⟩, insert exchange diagonalMaps, ∅, ?_⟩
  change Submonoid.closure (insert
    (exchange : Function.End (State (ULift.{u} Unit) (ULift.{v} ℚ))) diagonalMaps) ≠
    Submonoid.closure ∅
  rw [Submonoid.closure_empty]
  exact exchange_closure_not_bot

def exchangeFamily : Registration exchangeArena.{u,v} (type_of% @exchange_closure.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchange_closure.{u,v}, rejected, exchange_rejected_fails⟩
  sensitivity := sensitivity_of_rejection exchangeArena.Law actual rejected
    (fun _ _ => Subsingleton.elim _ _) inferInstance exchange_rejected_fails
  dependence := exchange_dependence

def exchangeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exchange_closure.{u,v}) (Realization closureSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.exchange_closure.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.exchangeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exchangeArena.{u,v}⟩
  objectArena := .source ⟨exchangeArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source exchangeArena.{u,v} ⟨exchangeFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize closureSignature.{u,v} actual.{u,v}.readout actual.{u,v}.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

private abbrev evaluateSignature : Signature where
  Params := Coordinates.{u,v}
  State p := Parameters p.1 p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Function.End (State p.1 p.2.1)
  Anchor := Empty
  finiteAnchor := inferInstance

private def evaluateActual : Realization evaluateSignature.{u,v} :=
  realize evaluateSignature (fun _ p x =>
    letI := p.2.2
    evaluate x) (fun e => nomatch e)

private def evaluateErased : Realization evaluateSignature.{u,v} :=
  realize evaluateSignature (fun _ _ _ => id) (fun e => nomatch e)

private abbrev evaluateArena : Arena where
  signature := evaluateSignature.{u,v}
  Law R := ∀ {ι : Type u} {K : Type v} [Field K],
    Function.Injective (R.readout () ⟨ι, K, ‹Field K›⟩)

private def zeroParameters {ι : Type u} {K : Type v} [Field K] : Parameters ι K :=
  ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0⟩

private def shiftedParameters {ι : Type u} {K : Type v} [Field K] : Parameters ι K :=
  ⟨0, 0, 1, 0, 0, fun _ => 0, fun _ => 0⟩

private theorem parameters_distinct {ι : Type u} {K : Type v} [Field K] :
    (zeroParameters : Parameters ι K) ≠ shiftedParameters := by
  intro h
  exact zero_ne_one (congrArg Parameters.firstShift h)

private theorem evaluate_rejected_fails : ¬ evaluateArena.{u,v}.Law evaluateErased := by
  intro law
  have bad : Function.Injective (fun _ : Parameters (ULift.{u} Unit) (ULift.{v} ℚ) =>
    (id : Function.End (State (ULift.{u} Unit) (ULift.{v} ℚ)))) := law
  exact parameters_distinct (bad (a₁ := zeroParameters) (a₂ := shiftedParameters) rfl)

private theorem evaluate_dependence : ObservationalDependence evaluateSignature.{u,v}
    evaluateActual := by
  intro role
  refine ⟨⟨ULift.{u} Unit, ULift.{v} ℚ, inferInstance⟩, zeroParameters, shiftedParameters, ?_⟩
  intro h
  exact parameters_distinct (evaluate_injective h)

def evaluateFamily : Registration evaluateArena.{u,v} (type_of% @evaluate_injective.{u,v}) where
  actual := evaluateActual
  bridge := Iff.rfl
  variation := ⟨@evaluate_injective.{u,v}, evaluateErased, evaluate_rejected_fails⟩
  sensitivity := sensitivity_of_rejection evaluateArena.Law evaluateActual evaluateErased
    (fun _ _ => Subsingleton.elim _ _) inferInstance evaluate_rejected_fails
  dependence := evaluate_dependence

def evaluateAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evaluate_injective.{u,v}) (Realization evaluateSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.evaluate_injective.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.evaluateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨evaluateArena.{u,v}⟩
  objectArena := .source ⟨evaluateArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source evaluateArena.{u,v} ⟨evaluateFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evaluateSignature.{u,v} evaluateActual.{u,v}.readout evaluateActual.{u,v}.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]


open _root_.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators (shearConjugate shearConjugate_has_cross_lane_map
  card_shearConjugate card_shear_closure)


private abbrev setCountSignature : Signature where
  Params := Coordinates.{u,v}
  State p := Set (Function.End (State p.1 p.2.1))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def setCountActual : Realization setCountSignature.{u,v} :=
  realize setCountSignature (fun _ _ S => S.ncard) (fun e => nomatch e)

private def setCountErased : Realization setCountSignature.{u,v} :=
  realize setCountSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev exchangeCountArena : Arena where
  signature := setCountSignature.{u,v}
  Law R := ∀ {ι : Type u} {K : Type v} [Field K] [Fintype K] [Fintype ι],
    R.readout () ⟨ι, K, ‹Field K›⟩
      (↑(Submonoid.closure (insert (exchange : Function.End (State ι K)) diagonalMaps)) :
        Set (Function.End (State ι K))) =
      (2 * Fintype.card K ^ 2 - 1) * Fintype.card K ^ (2 + 2 * Fintype.card ι)

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private abbrev GF4 := GaloisField 2 2
private noncomputable instance : Fintype (ULift.{v} GF4) := Fintype.ofFinite _

private theorem field_card : Fintype.card (ULift.{v} GF4) = 4 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr Equiv.ulift]
  exact GaloisField.card 2 2 (by decide)

private theorem set_count_erasure_rejected : ¬ exchangeCountArena.{u,v}.Law setCountErased := by
  intro law
  have bad := @law (ULift.{u} Unit) (ULift.{v} GF4) inferInstance inferInstance inferInstance
  change 0 = (2 * Fintype.card (ULift.{v} GF4) ^ 2 - 1) *
    Fintype.card (ULift.{v} GF4) ^ (2 + 2 * Fintype.card (ULift.{u} Unit)) at bad
  rw [field_card, Fintype.card_ulift, Fintype.card_unit] at bad
  exact (by decide : (0 : Nat) ≠ 7936) bad

private theorem set_count_dependence :
    ObservationalDependence setCountSignature.{u,v} setCountActual := by
  intro role
  let I := ULift.{u} Unit
  let K := ULift.{v} GF4
  let M := Function.End (State I K)
  refine ⟨⟨I, K, inferInstance⟩, (∅ : Set M), ({1} : Set M), ?_⟩
  change (∅ : Set M).ncard ≠ ({1} : Set M).ncard
  simp

noncomputable def exchangeCountFamily :
    Registration exchangeCountArena.{u,v} (type_of% @ncard_exchange_closure.{u,v}) where
  actual := setCountActual
  bridge := Iff.rfl
  variation := ⟨@ncard_exchange_closure.{u,v}, setCountErased, set_count_erasure_rejected⟩
  sensitivity := sensitivity_of_rejection exchangeCountArena.Law setCountActual setCountErased
    (fun _ _ => Subsingleton.elim _ _) inferInstance set_count_erasure_rejected
  dependence := set_count_dependence

noncomputable def exchangeCountAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ncard_exchange_closure.{u,v}) (Realization setCountSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.ncard_exchange_closure.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.exchangeCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exchangeCountArena.{u,v}⟩
  objectArena := .source ⟨exchangeCountArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source exchangeCountArena.{u,v} ⟨exchangeCountFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setCountSignature.{u,v} setCountActual.{u,v}.readout setCountActual.{u,v}.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

private abbrev exponentSignature : Signature where
  Params := Σ I : Type u, Fintype I
  State _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

private def exponentActual : Realization exponentSignature.{u} :=
  realize exponentSignature.{u} (fun _ _ n => 4 + 2 * n) (fun e => nomatch e)

private def exponentErased : Realization exponentSignature.{u} :=
  realize exponentSignature.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev conjugationCountArena : Arena where
  signature := exponentSignature.{u}
  Law R := ∀ {ι : Type u} {K : Type v} [Field K] [Fintype K] [Fintype ι],
    Nat.card (shearConjugate (ι := ι) (K := K)) =
      Fintype.card K ^ R.readout () ⟨ι, inferInstance⟩ (Fintype.card ι)

private theorem exponent_erasure_rejected :
    ¬ conjugationCountArena.{u,v}.Law exponentErased := by
  intro law
  have bad := @law (ULift.{u} Unit) (ULift.{v} GF4) inferInstance inferInstance inferInstance
  rw [card_shearConjugate] at bad
  change Fintype.card (ULift.{v} GF4) ^ (4 + 2 * Fintype.card (ULift.{u} Unit)) = 1 at bad
  rw [field_card, Fintype.card_ulift, Fintype.card_unit] at bad
  exact (by decide : (4096 : Nat) ≠ 1) bad

private theorem exponent_dependence :
    ObservationalDependence exponentSignature.{u} exponentActual := by
  intro role
  exact ⟨⟨ULift.{u} Unit, inferInstance⟩, 0, 1, by decide +revert⟩

def conjugationCountFamily :
    Registration conjugationCountArena.{u,v} (type_of% @card_shearConjugate.{u,v}) where
  actual := exponentActual
  bridge := Iff.rfl
  variation := ⟨@card_shearConjugate.{u,v}, exponentErased, exponent_erasure_rejected⟩
  sensitivity := sensitivity_of_rejection conjugationCountArena.Law exponentActual
    exponentErased (fun _ _ => Subsingleton.elim _ _) inferInstance exponent_erasure_rejected
  dependence := exponent_dependence

def conjugationCountAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_shearConjugate.{u,v}) (Realization exponentSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.card_shearConjugate.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.conjugationCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨conjugationCountArena.{u,v}⟩
  objectArena := .source ⟨conjugationCountArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source conjugationCountArena.{u,v} ⟨conjugationCountFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exponentSignature.{u} exponentActual.readout exponentActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

private abbrev shearExponentActual : Realization exponentSignature.{u} :=
  realize exponentSignature.{u} (fun _ _ n => 5 + 2 * n) (fun e => nomatch e)

private abbrev shearCountArena : Arena where
  signature := exponentSignature.{u}
  Law R := ∀ {ι : Type u} {K : Type v} [Field K] [Fintype K] [Fintype ι]
    [Fintype (Submonoid.closure (insert (shear : Function.End (State ι K)) diagonalMaps))],
    Fintype.card (Submonoid.closure (insert (shear : Function.End (State ι K)) diagonalMaps)) =
      Fintype.card K ^ R.readout () ⟨ι, inferInstance⟩ (Fintype.card ι)

private theorem shear_exponent_erasure_rejected :
    ¬ shearCountArena.{u,v}.Law exponentErased := by
  intro law
  classical
  let I := ULift.{u} Unit
  let K := ULift.{v} GF4
  let _ : Finite (Function.End (State I K)) := inferInstanceAs (Finite (State I K → State I K))
  let _ : Fintype (Submonoid.closure (insert (shear : Function.End (State I K)) diagonalMaps)) :=
    Fintype.ofFinite _
  have bad := @law I K inferInstance inferInstance inferInstance inferInstance
  rw [card_shear_closure] at bad
  change Fintype.card (ULift.{v} GF4) ^ (5 + 2 * Fintype.card (ULift.{u} Unit)) = 1 at bad
  rw [field_card, Fintype.card_ulift, Fintype.card_unit] at bad
  exact (by decide : (16384 : Nat) ≠ 1) bad

private theorem shear_exponent_dependence :
    ObservationalDependence exponentSignature.{u} shearExponentActual := by
  intro role
  exact ⟨⟨ULift.{u} Unit, inferInstance⟩, 0, 1, by decide +revert⟩

def shearCountFamily :
    Registration shearCountArena.{u,v} (type_of% @card_shear_closure.{u,v}) where
  actual := shearExponentActual
  bridge := Iff.rfl
  variation := ⟨@card_shear_closure.{u,v}, exponentErased, shear_exponent_erasure_rejected⟩
  sensitivity := sensitivity_of_rejection shearCountArena.Law shearExponentActual exponentErased
    (fun _ _ => Subsingleton.elim _ _) inferInstance shear_exponent_erasure_rejected
  dependence := shear_exponent_dependence

def shearCountAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_shear_closure.{u,v}) (Realization exponentSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.card_shear_closure.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.shearCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨shearCountArena.{u,v}⟩
  objectArena := .source ⟨shearCountArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source shearCountArena.{u,v} ⟨shearCountFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exponentSignature.{u} shearExponentActual.readout shearExponentActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]


private abbrev membershipSignature : Signature where
  Params := Σ _ : Type u, Type v
  State p := Submonoid (Function.End (State p.1 p.2))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Function.End (State p.1 p.2) → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

private def membershipActual : Realization membershipSignature.{u,v} :=
  realize membershipSignature (fun _ _ M f => f ∈ M) (fun e => nomatch e)

private def membershipErased : Realization membershipSignature.{u,v} :=
  realize membershipSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev crossLaneArena : Arena where
  signature := membershipSignature.{u,v}
  Law R := ∀ {ι : Type u} {K : Type v} [Field K],
    ∃ f : Function.End (State ι K),
      R.readout () ⟨ι, K⟩ (shearConjugate (ι := ι) (K := K)) f ∧ f ∉ diagonalMaps

private theorem membership_erasure_rejected : ¬ crossLaneArena.{u,v}.Law membershipErased := by
  intro law
  obtain ⟨_, no, _⟩ := @law (ULift.{u} Unit) (ULift.{v} ℚ) inferInstance
  exact no

private theorem membership_dependence :
    ObservationalDependence membershipSignature.{u,v} membershipActual := by
  intro role
  let I := ULift.{u} Unit
  let K := ULift.{v} ℚ
  let M := Function.End (State I K)
  refine ⟨⟨I, K⟩, (⊤ : Submonoid M), ⊥, ?_⟩
  intro h
  have hTop : (exchange : M) ∈ (⊤ : Submonoid M) := trivial
  change (fun f : M => f ∈ (⊤ : Submonoid M)) = (fun f : M => f ∈ (⊥ : Submonoid M)) at h
  have hBot : (exchange : M) ∈ (⊥ : Submonoid M) := (congrFun h exchange).mp hTop
  rw [Submonoid.mem_bot] at hBot
  have bad := congrArg (fun f : M => (f (0, 1, fun _ => 0)).1) hBot
  change (1 : K) = 0 at bad
  exact one_ne_zero bad

def crossLaneFamily :
    Registration crossLaneArena.{u,v} (type_of% @shearConjugate_has_cross_lane_map.{u,v}) where
  actual := membershipActual
  bridge := Iff.rfl
  variation := ⟨@shearConjugate_has_cross_lane_map.{u,v}, membershipErased, membership_erasure_rejected⟩
  sensitivity := sensitivity_of_rejection crossLaneArena.Law membershipActual membershipErased
    (fun _ _ => Subsingleton.elim _ _) inferInstance membership_erasure_rejected
  dependence := membership_dependence

def crossLaneAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shearConjugate_has_cross_lane_map.{u,v}) (Realization membershipSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.shearConjugate_has_cross_lane_map.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.crossLaneFamily
  realizationSource := none
  generated := false
  arena := .source ⟨crossLaneArena.{u,v}⟩
  objectArena := .source ⟨crossLaneArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source crossLaneArena.{u,v} ⟨crossLaneFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize membershipSignature.{u,v}
    membershipActual.{u,v}.readout membershipActual.{u,v}.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
