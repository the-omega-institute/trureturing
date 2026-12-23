import D5.S3.HilbertOperators.WeightedFiniteReturn
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Source registration for the weighted return inequality. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.HilbertOperators.WeightedFiniteReturn
open LeanInformationAudit BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.HilbertOperators.WeightedFiniteReturn

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ d : ℕ, Fin d → ℝ) (fun p => Fin p.1) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p j => p.2 j) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private def returnLaw (R : Realization signature) : Prop :=
  ∀ {d k : ℕ} (qin qout : Fin d → ℝ)
    (F : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (S : Submodule ℂ (Fin d → ℂ)) (C : ℝ),
    Monotone qin → Monotone qout → (∀ i, 0 < qin i) → (∀ i, 0 < qout i) →
    k ≤ Module.finrank ℂ S →
    (∀ x ∈ S, (∑ i, Complex.normSq (F x i)) = ∑ i, Complex.normSq (x i)) →
    (∀ x, (∑ i, qout i * Complex.normSq (F x i)) ≤
      C * ∑ i, (qin i)⁻¹ * Complex.normSq (x i)) →
    ∀ i j : Fin d, i.val + j.val < k → qin i * R.readout () ⟨d, qout⟩ j ≤ C

private abbrev arena : Arena := ⟨signature, returnLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let q : Fin 1 → ℝ := fun _ => 1
  let F : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := LinearMap.id
  let S : Submodule ℂ (Fin 1 → ℂ) := ⊤
  have hm : Monotone q := fun _ _ _ => le_rfl
  have hp : ∀ i, 0 < q i := fun _ => by simp [q]
  have hS : 1 ≤ Module.finrank ℂ S := by simp [S]
  have hi : ∀ x ∈ S, (∑ i, Complex.normSq (F x i)) = ∑ i, Complex.normSq (x i) := by
    simp [F]
  have hc : ∀ x, (∑ i, q i * Complex.normSq (F x i)) ≤
      (1 : ℝ) * ∑ i, (q i)⁻¹ * Complex.normSq (x i) := by simp [q, F]
  have bad := @law 1 1 q q F S 1 hm hm hp hp hS hi hc 0 0 (by decide)
  change (1 : ℝ) * 2 ≤ 1 at bad
  norm_num at bad

def source : Registration arena (type_of% @weighted_return_lower_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_return_lower_bound, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨⟨2, fun i => (i.val : ℝ)⟩, 0, 1, ?_⟩
    norm_num [actual, realize]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_return_lower_bound) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.HilbertOperators.WeightedFiniteReturn.weighted_return_lower_bound.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.WeightedFiniteReturn.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p j => p.2 j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.WeightedFiniteReturn
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.HilbertOperators.WeightedFiniteReturn
