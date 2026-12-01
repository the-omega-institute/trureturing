import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Ring.ULift
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
import Reg.Support.SingleDependentReadout

/-! Evaluation of the common polynomial on the stationary parameter interval. -/

set_option autoImplicit false

namespace Reg.D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator

open Finset Polynomial LeanInformationAudit
open _root_.D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open private embed exists_stationary
  from D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator

noncomputable section
universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℚ[X] (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ D α => eval₂ (Rat.castHom ℝ) α D) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law Z := ∀ (R : Type u) [CommRing R] [Fintype R] [DecidableEq R],
    ∃ (D : ℚ[X]) (N : R → ℚ[X]),
      (∀ α : ℝ, 0 < α → 0 < Z.readout () D α) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 → ∃! π : R → ℝ, Stationary α π) ∧
      (∀ (α : ℝ) (π : R → ℝ), 0 < α → α ≤ 1 → Stationary α π →
        ∀ x, π x = eval₂ (Rat.castHom ℝ) α (N x) / eval₂ (Rat.castHom ℝ) α D) ∧
      (univ.lcm fun x => (embed (N x) / embed D).denom).Splits

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let R : Type u := ULift (ZMod 2)
  obtain ⟨D, _, hD, _⟩ := h R
  exact (lt_irrefl (0 : ℝ)) (hD 1 zero_lt_one)

def family : Registration arena.{u} (type_of% @result.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, rejected, rejected_law.{u}⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.{u}.Law actual rejected rejected_law.{u}
  dependence := by
    intro i
    refine ⟨X, 0, 1, ?_⟩
    change eval₂ (Rat.castHom ℝ) 0 X ≠ eval₂ (Rat.castHom ℝ) 1 X
    simp

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator.result.audit
  realizationName := `Reg.D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg",
        "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace ProductMoment

private abbrev signature : Signature where
  Params := Σ ι : Type u, ι → ℕ
  State P := Finset P.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ P S =>
    (∏ i ∈ S, (P.2 i - 1)) / ((∏ i ∈ S, P.2 i) : ℕ)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law Z := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (p : ι → ℕ) [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i)]
      (α : ℝ) (π : (∀ i, ZMod (p i)) → ℝ) (_hπ : Stationary α π) (S : Finset ι),
    let c : ℝ := Z.readout () ⟨ι, p⟩ S
    let μ := ∑ x : (∀ i, ZMod (p i)), π x * (if ∀ i ∈ S, x i ≠ 0 then 1 else 0)
    (1 - (1 - α) * c) * μ = α * c

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let I : Type u := ULift Unit
  let p : I → ℕ := fun _ => 2
  let (i : I) : Fact (p i).Prime := ⟨Nat.prime_two⟩
  let (i : I) : NeZero (p i) := ⟨by decide⟩
  obtain ⟨π, hπ⟩ := exists_stationary (R := ∀ i, ZMod (p i)) 1 zero_lt_one le_rfl
  have he := h p 1 π hπ ∅
  simp [rejected, realize, hπ.2.1] at he

def family : Registration arena.{u} (type_of% @product_support_moment.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@product_support_moment.{u}, rejected, rejected_law.{u}⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨ULift.{u} Unit, fun _ => 2⟩, ∅, {ULift.up ()}, ?_⟩
    simp only [actual, realize, Finset.prod_empty, Finset.prod_singleton]
    norm_num

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_support_moment.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator.product_support_moment.audit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator.ProductMoment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductMoment

end
end Reg.D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
