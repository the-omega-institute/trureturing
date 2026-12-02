import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.QuasiMetric.AgyingiGaba82

/-! The readout observes the real value of an orbit coordinate at a specified stage. -/

open LeanInformationAudit
open _root_.D5.S3.Topology.QuasiMetric.AgyingiGaba82
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Topology.QuasiMetric.AgyingiGaba82

noncomputable section

universe u v

local instance : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

abbrev signature : Signature where
  Params := Σ _ : Ordinal.{u}, Ordinal.{u}
  State p := Index p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p β => (orbit p.1 p.2 β : ℝ)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law readout := ∀ (α : Ordinal.{u}),
    (∀ x y : Cube (Index α), 0 ≤ d x y ∧ d x y ≤ 1 ∧ (d x y = 0 ↔ x ≤ y)) ∧
    (∀ x : Cube (Index α), d x x = 0) ∧
    (∀ x y z : Cube (Index α), d x z ≤ d x y + d y z) ∧
    (∀ x y : Cube (Index α), d x y = 0 → d y x = 0 → x = y) ∧
    (∀ (J : Type v) (x : J → Cube (Index α)) (r s : J → ℝ),
      (∀ j, 0 ≤ r j) → (∀ j, 0 ≤ s j) → (∀ j k, d (x j) (x k) ≤ r j + s k) →
        ∃ z : Cube (Index α), ∀ j, d (x j) z ≤ r j ∧ d z (x j) ≤ s j) ∧
    (∀ x y : Cube (Index α), d (step α x) (step α y) ≤ d x y) ∧
    orbit α 0 = ⊥ ∧
    (∀ j : Ordinal.{u}, orbit α (Order.succ j) = step α (orbit α j)) ∧
    (∀ j : Ordinal.{u}, Order.IsSuccLimit j → orbit α j = ⨆ k : Set.Iio j, orbit α k.val) ∧
    (∀ j : Ordinal.{u}, (step α (orbit α j) = orbit α j ↔ α ≤ j)) ∧
    (∀ (j : Ordinal.{u}) (β : Index α),
      readout.readout () ⟨α, j⟩ β = if β.val < j then 1 else 0)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected.{u} := by
  intro law
  obtain ⟨_, _, _, _, _, _, _, _, _, _, coordinates⟩ := law 1
  have h := coordinates 1 ⟨0, (show (0 : Ordinal.{u}) < 1 from zero_lt_one)⟩
  change (0 : ℝ) = if (0 : Ordinal.{u}) < 1 then 1 else 0 at h
  rw [ite_eq_left zero_lt_one] at h
  exact zero_ne_one h

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  let α : Ordinal.{u} := Order.succ 1
  have one_lt_α : (1 : Ordinal.{u}) < α := Order.lt_succ 1
  let β₀ : Index α := ⟨0, zero_lt_one.trans one_lt_α⟩
  let β₁ : Index α := ⟨1, one_lt_α⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, coordinates⟩ := problem8_2.{u,0} α
  have h₀ := coordinates 1 β₀
  have h₁ := coordinates 1 β₁
  change (orbit α 1 β₀ : ℝ) = (if (0 : Ordinal.{u}) < 1 then 1 else 0) at h₀
  change (orbit α 1 β₁ : ℝ) = (if (1 : Ordinal.{u}) < 1 then 1 else 0) at h₁
  rw [ite_eq_left zero_lt_one] at h₀
  rw [ite_eq_right (lt_irrefl _)] at h₁
  refine ⟨⟨α, 1⟩, β₀, β₁, ?_⟩
  change (orbit α 1 β₀ : ℝ) ≠ (orbit α 1 β₁ : ℝ)
  rw [h₀, h₁]
  exact one_ne_zero

def family : Registration arena.{u,v} (type_of% (@problem8_2.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem8_2.{u,v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro other hne
      exact (hne (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@problem8_2.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := .str
    `D5.S3.Topology.QuasiMetric.AgyingiGaba82.problem8_2 "__information_unit"
  realizationName := `Reg.D5.S3.Topology.QuasiMetric.AgyingiGaba82.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p β => (orbit p.1 p.2 β : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuasiMetric.AgyingiGaba82
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Topology.QuasiMetric.AgyingiGaba82
