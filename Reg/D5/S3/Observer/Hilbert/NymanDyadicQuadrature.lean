import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanDyadicQuadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The exact weighted prefix is the observation in the dyadic error estimate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanDyadicQuadrature
open LeanInformationAudit
open Finset Set MeasureTheory

namespace Reg.D5.S3.Observer.Hilbert.NymanDyadicQuadrature

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℕ → ℝ → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ L w => weightedPrefix L w) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (L : ℕ) (w : ℕ → ℝ → ℝ),
    (∀ j ∈ Finset.Ico 1 (2^L), IntervalIntegrable (w j) volume 0 1) →
    (∀ j ∈ Finset.Ico 1 (2^L), ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 → |w j t| ≤ 1) →
    |R.readout () L w - dyadicQuadrature L w| ≤
      (8 / 9 : ℝ) * (1 - (1 / 2 : ℝ)^L) * (1 / 2 : ℝ)^L

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 0 (fun _ _ => 0) (fun _ _ => intervalIntegrable_const)
    (fun _ _ => Filter.Eventually.of_forall (fun _ _ => by norm_num))
  change |(2 : ℝ) - dyadicQuadrature 0 (fun _ _ => 0)| ≤ _ at h0
  norm_num [dyadicQuadrature] at h0

private theorem observed_difference : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, fun _ _ => 0, fun _ _ => 1, ?_⟩
  change weightedPrefix 1 (fun _ _ => 0) ≠ weightedPrefix 1 (fun _ _ => 1)
  have hzero : weightedPrefix 1 (fun _ _ => 0) = 0 := by simp [weightedPrefix]
  have hsum : weightedPrefix 1 (fun _ _ => 1) =
      ∫ t in (0 : ℝ)..1, 1 / (1 + t)^2 := by
    norm_num [weightedPrefix, Nat.Ico_succ_singleton]
  rw [hzero, hsum]
  apply ne_of_lt
  apply intervalIntegral.integral_pos (by norm_num)
  · refine continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn ?_
    intro t ht
    exact pow_ne_zero 2 (by linarith [ht.1])
  · intro t ht
    positivity
  · exact ⟨0, by simp, by norm_num⟩

def family : Registration arena (type_of% @dyadic_weighted_prefix_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨dyadic_weighted_prefix_error, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed_difference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dyadic_weighted_prefix_error) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanDyadicQuadrature.dyadic_weighted_prefix_error.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanDyadicQuadrature.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ L w => weightedPrefix L w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanDyadicQuadrature
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanDyadicQuadrature
