import D5.S3.HilbertOperators.MonotonePositiveOperator
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.ULift

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped InnerProductSpace Topology

namespace Reg.D5.S3.HilbertOperators.MonotonePositiveOperator

open _root_.D5.S3.HilbertOperators.MonotonePositiveOperator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v

noncomputable section

set_option linter.checkUnivs false in
private abbrev signature : Signature.{max (u+1) (v+1),max u v,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem.{u,v}
    (fun p => p.ι × p.H) (fun _ => ℝ)

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ p input => readout p input) (fun e => nomatch e)

private def erased : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena.{max (u+1) (v+1),max u v,0,0,0} where
  signature := signature
  Law R :=
    ∀ p : Problem.{u,v},
      let observe := R.readout () p
      Monotone p.A → (∀ i, 0 ≤ p.A i) → (∀ i, p.A i ≤ 1) →
      ∃ S : p.H →L[ℂ] p.H, 0 ≤ S ∧ S ≤ 1 ∧ IsLUB (range p.A) S ∧
        (∀ x, Tendsto (fun i => p.A i x) atTop (𝓝 (S x))) ∧
        (∀ x, (⟪S x, x⟫_ℂ).re = ⨆ i, observe (i, x)) ∧
        ∀ i x, ‖(S - p.A i) x‖ ^ 2 ≤ (⟪(S - p.A i) x, x⟫_ℂ).re

private abbrev E := EuclideanSpace ℂ (ULift.{u} Unit)
private abbrev I := ULift.{v} ℕ

private def step (i : I.{v}) : E.{u} →L[ℂ] E.{u} :=
  if i.down = 0 then 0 else 1

private abbrev sample : Problem.{u,v} where
  H := E.{u}
  ι := I.{v}
  A := step

private theorem step_nonneg (i : I.{v}) : 0 ≤ step.{u,v} i := by
  by_cases h : i.down = 0
  · simp [step, h]
  · simp [step, h]

private theorem step_le_one (i : I.{v}) : step.{u,v} i ≤ 1 := by
  by_cases h : i.down = 0
  · simp [step, h]
  · simp [step, h]

private theorem step_monotone : Monotone (step.{u,v}) := by
  intro i j hij
  by_cases hi : i.down = 0
  · simpa [step, hi] using step_nonneg.{u,v} j
  · have hj : j.down ≠ 0 := fun hz =>
      hi (Nat.eq_zero_of_le_zero (hz ▸ hij : i.down ≤ 0))
    simp [step, hi, hj]

private def initial : E.{u} := WithLp.toLp 2 (fun _ : ULift.{u} Unit => (1 : ℂ))

private theorem initial_ne_zero : initial.{u} ≠ 0 := by
  intro h
  have hz := congrArg (fun z : E.{u} => z (ULift.up ())) h
  simp [initial] at hz

private theorem erased_fails : ¬ arena.{u,v}.Law erased.{u,v} := by
  intro h
  obtain ⟨S, _, hS1, hS, _, hdiag, _⟩ :=
    h sample.{u,v} step_monotone.{u,v} step_nonneg.{u,v} step_le_one.{u,v}
  have hl := hS.1 (mem_range_self (ULift.up 1))
  change step.{u,v} (ULift.up 1) ≤ S at hl
  have hle : 1 ≤ S := by simpa [step] using hl
  have heq := le_antisymm hS1 hle
  have hz := hdiag initial.{u}
  change (⟪S initial.{u}, initial.{u}⟫_ℂ).re = ⨆ _ : I.{v}, (0 : ℝ) at hz
  subst S
  change RCLike.re (inner ℂ initial.{u} initial.{u}) = _ at hz
  have hs : ‖initial.{u}‖ ^ 2 = 0 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) initial.{u}).trans (hz.trans (by simp))
  exact initial_ne_zero (norm_eq_zero.mp (by nlinarith [norm_nonneg initial.{u}]))

private theorem dependence : ObservationalDependence signature.{u,v} actual.{u,v} := by
  intro _
  refine ⟨sample.{u,v}, (ULift.up 0, initial.{u}), (ULift.up 1, initial.{u}), ?_⟩
  change readout sample.{u,v} (ULift.up 0, initial.{u}) ≠
    readout sample.{u,v} (ULift.up 1, initial.{u})
  have h0 : readout sample.{u,v} (ULift.up 0, initial.{u}) = 0 := by
    simp [readout, sample, step]
  have h1 : readout sample.{u,v} (ULift.up 1, initial.{u}) = ‖initial.{u}‖ ^ 2 := by
    change (⟪step.{u,v} (ULift.up 1) initial.{u}, initial.{u}⟫_ℂ).re = _
    rw [show step.{u,v} (ULift.up 1) = 1 by simp [step]]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) initial.{u}).symm
  rw [h0, h1]
  exact ne_of_lt (pow_pos (norm_pos_iff.mpr initial_ne_zero) 2)

def source : Registration arena.{u,v} (type_of% @exists_strong_lub.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_strong_lub.{u,v}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_strong_lub.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S3.HilbertOperators.MonotonePositiveOperator.exists_strong_lub.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.MonotonePositiveOperator.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p input => readout p input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.MonotonePositiveOperator
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.HilbertOperators.MonotonePositiveOperator
