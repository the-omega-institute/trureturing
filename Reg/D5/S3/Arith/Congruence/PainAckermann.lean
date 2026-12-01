import D5.S3.Arith.Congruence.PainAckermann
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! A source-bound audit of Pain's universal threshold absorption theorem. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Congruence.PainAckermann

open _root_.D5.S3.Arith.Congruence.PainAckermann
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

-- Use the same core power instance as the theorem's Mathlib-free source.
local notation "twoPow" => @HPow.hPow Nat Nat Nat
  (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2

private abbrev Params := (_k : Nat) × Nat

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => Nat) (fun _ => Nat)

private def actual : Realization signature :=
  realize signature (fun _ p n => row (twoPow p.1) p.2 n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : Nat) (_hk : 3 ≤ k), ∀ m ≥ 3, ∃ τ ≤ k,
    ∀ n ≥ τ, R.readout () ⟨k, m⟩ n = twoPow k - 3

private theorem rejected_law : ¬ arena.Law rejected := by
  intro holds
  obtain ⟨τ, _, absorb⟩ := holds 3 (by decide) 3 (by decide)
  have impossible : (0 : Nat) = 5 := absorb τ (Nat.le_refl τ)
  exact (by decide : (0 : Nat) ≠ 5) impossible

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  refine ⟨⟨4, 3⟩, 0, 1, ?_⟩
  change row (twoPow 4) 3 0 ≠ row (twoPow 4) 3 1
  rw [row_three, row_three]
  decide

def sourceRegistration : Registration arena (type_of% @pain_conjecture_2_5) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pain_conjecture_2_5, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@pain_conjecture_2_5) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Congruence.PainAckermann.pain_conjecture_2_5.informationUnit
  realizationName := `Reg.D5.S3.Arith.Congruence.PainAckermann.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => row (twoPow p.1) p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Congruence.PainAckermann
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/- The depth-three source ranges over all moduli, including zero. -/
private abbrev rowThreeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Nat (fun _ => Nat) (fun _ => Nat)

private def rowThreeActual : Realization rowThreeSignature :=
  realize rowThreeSignature (fun _ N n => row N 3 n) (fun e => nomatch e)

private def rowThreeRejected : Realization rowThreeSignature :=
  realize rowThreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev rowThreeArena : Arena where
  signature := rowThreeSignature
  Law R := ∀ N n, R.readout () N n = (twoPow (n + 3) - 3) % N

private theorem rowThreeRejectedLaw : ¬ rowThreeArena.Law rowThreeRejected := by
  intro holds
  have impossible : (0 : Nat) = 5 := holds 16 0
  exact (by decide : (0 : Nat) ≠ 5) impossible

def rowThreeRegistration : Registration rowThreeArena (type_of% @row_three) where
  actual := rowThreeActual
  bridge := Iff.rfl
  variation := ⟨row_three, rowThreeRejected, rowThreeRejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity rowThreeArena.Law
    rowThreeActual rowThreeRejected rowThreeRejectedLaw
  dependence := by
    intro ⟨⟩
    refine ⟨16, 0, 1, ?_⟩
    change row 16 3 0 ≠ row 16 3 1
    rw [row_three, row_three]
    decide

def rowThreeAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@row_three) (Realization rowThreeSignature) Unit Unit where
  unitName := `D5.S3.Arith.Congruence.PainAckermann.row_three.informationUnit
  realizationName := `Reg.D5.S3.Arith.Congruence.PainAckermann.rowThreeRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨rowThreeArena⟩
  objectArena := .source ⟨rowThreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowThreeArena ⟨rowThreeRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowThreeSignature (fun _ N n => row N 3 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Congruence.PainAckermann
    definition := none
    coordinates := #[0]
    readouts := #[
    {
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/- The two roles intervene separately on growth and absorption. -/
private abbrev rowThresholdSignature : Signature where
  Params := Params
  State _ := Nat
  Role := Bool
  finiteRole := ⟨⟨([false, true] : List Bool), by decide⟩, by decide⟩
  nonemptyRole := ⟨false⟩
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

private def rowThresholdActual : Realization rowThresholdSignature :=
  realize rowThresholdSignature (fun _ p n => row (twoPow p.1) p.2 n) (fun e => nomatch e)

private def rowThresholdRejected (role : Bool) : Realization rowThresholdSignature :=
  realize rowThresholdSignature (fun i p n =>
    if i = role then 0 else rowThresholdActual.readout i p n) (fun e => nomatch e)

private abbrev rowThresholdArena : Arena where
  signature := rowThresholdSignature
  Law R := ∀ (k m : Nat) (_hk : 3 ≤ k) (_hm : 3 ≤ m),
    (∀ n < k - 3, n < R.readout false ⟨k, m⟩ n) ∧
    (∀ n ≥ k - 3, R.readout true ⟨k, m⟩ n = twoPow k - 3)

private theorem rowThresholdRejectedLaw (role : Bool) :
    ¬ rowThresholdArena.Law (rowThresholdRejected role) := by
  intro holds
  cases role
  · have impossible : (0 : Nat) < 0 := (holds 4 3 (by decide) (by decide)).1 0 (by decide)
    exact Nat.lt_irrefl 0 impossible
  · have impossible : (0 : Nat) = 5 := (holds 3 3 (by decide) (by decide)).2 0 (by decide)
    exact (by decide : (0 : Nat) ≠ 5) impossible

def rowThresholdRegistration : Registration rowThresholdArena (type_of% @row_threshold) where
  actual := rowThresholdActual
  bridge := Iff.rfl
  variation := ⟨row_threshold, rowThresholdRejected false, rowThresholdRejectedLaw false⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rowThresholdRejected role, ?_, rfl, rowThresholdRejectedLaw role⟩
      intro other different
      funext p n
      change rowThresholdActual.readout other p n =
        (if other = role then 0 else rowThresholdActual.readout other p n)
      rw [ite_eq_right different]
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨4, 3⟩, 0, 1, ?_⟩
    change row (twoPow 4) 3 0 ≠ row (twoPow 4) 3 1
    rw [row_three, row_three]
    decide

def rowThresholdAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@row_threshold) (Realization rowThresholdSignature) Unit Unit where
  unitName := `D5.S3.Arith.Congruence.PainAckermann.row_threshold.informationUnit
  realizationName := `Reg.D5.S3.Arith.Congruence.PainAckermann.rowThresholdRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨rowThresholdArena⟩
  objectArena := .source ⟨rowThresholdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowThresholdArena ⟨rowThresholdRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowThresholdSignature (fun _ p n => row (twoPow p.1) p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Congruence.PainAckermann
    definition := none
    coordinates := #[0, 1]
    readouts := #[
    {
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false },
    {
      path := #["body", "body", "body", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev leastThresholdArena : Arena where
  signature := signature
  Law R := ∀ (k τ : Nat) (_hk : 3 ≤ k),
    (∀ m ≥ 3, ∀ n ≥ τ, R.readout () ⟨k, m⟩ n = twoPow k - 3) ↔ k - 3 ≤ τ

private theorem leastThresholdRejectedLaw : ¬ leastThresholdArena.Law rejected := by
  intro holds
  have impossible : (0 : Nat) = 5 :=
    ((holds 3 0 (by decide)).2 (by decide)) 3 (by decide) 0 (by decide)
  exact (by decide : (0 : Nat) ≠ 5) impossible

def leastThresholdRegistration : Registration leastThresholdArena (type_of% @least_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨least_threshold, rejected, leastThresholdRejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity leastThresholdArena.Law
    actual rejected leastThresholdRejectedLaw
  dependence := actual_dependence

def leastThresholdAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@least_threshold) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Congruence.PainAckermann.least_threshold.informationUnit
  realizationName := `Reg.D5.S3.Arith.Congruence.PainAckermann.leastThresholdRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨leastThresholdArena⟩
  objectArena := .source ⟨leastThresholdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leastThresholdArena ⟨leastThresholdRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => row (twoPow p.1) p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Congruence.PainAckermann
    definition := none
    coordinates := #[0, 3]
    readouts := #[
    {
      path := #["body", "body", "body", "fn", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Congruence.PainAckermann
