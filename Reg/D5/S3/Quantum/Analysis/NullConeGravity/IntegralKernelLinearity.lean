import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernelLinearity
import Reg.Support.DependentFamily

/-! Source-bound observation of the scalar action on each integral operator in the sum. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernelLinearity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory _root_.NullConeGravity

universe u

local notation "μ" => (volume : Measure ℝ)
local notation "Position" => Lp ℂ 2 μ
local notation "Operator" => Position →L[ℂ] Position

abbrev signature : Signature where
  Params := Σ ι : Type u, Σ _ : ι → ℂ, ι
  State _ := Operator
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Operator
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p T => p.2.1 p.2.2 • T) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law V := ∀ {ι : Type u} [Fintype ι]
    (K : ι → ℝ × ℝ → ℂ) (hK : ∀ i, MemLp (K i) 2 ((μ).prod μ)) (c : ι → ℂ)
    (hS : MemLp (fun xy => ∑ i, c i * K i xy) 2 ((μ).prod μ)),
    integralKernelOp μ _ hS =
      ∑ i, V.readout () ⟨ι, c, i⟩ (integralKernelOp μ (K i) (hK i))

private theorem position_nontrivial : Nontrivial Position := by
  let v : Position := indicatorConstLp 2
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
    (by simp [Real.volume_Icc]) (1 : ℂ)
  refine nontrivial_of_ne v 0 ?_
  intro h
  have hv : ‖v‖ = 1 := by
    simp [v, norm_indicatorConstLp]
  rw [h, norm_zero] at hv
  exact zero_ne_one hv

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  let := position_nontrivial
  let K : ULift.{u} Unit → ℝ × ℝ → ℂ := fun _ _ => 0
  let c : ULift.{u} Unit → ℂ := fun _ => 0
  have hK (i : ULift.{u} Unit) : MemLp (K i) 2 ((μ).prod μ) := by simp [K]
  have hS : MemLp (fun xy => ∑ i, c i * K i xy) 2 ((μ).prod μ) := by simp [c]
  have hz : integralKernelOp μ _ hS = 0 := by
    calc
      _ = ∑ i, c i • integralKernelOp μ (K i) (hK i) :=
        kernelOp_weighted_sum K hK c hS
      _ = 0 := by
        apply ContinuousLinearMap.ext
        intro f
        simp [c]
  intro h
  have hOne : integralKernelOp μ _ hS = 1 := by
    simpa [rejected, realize] using h K hK c hS
  exact zero_ne_one (hz.symm.trans hOne)

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  let := position_nontrivial
  intro i
  cases i
  refine ⟨⟨ULift.{u} Unit, fun _ => 1, ⟨()⟩⟩, 0, 1, ?_⟩
  change (1 : ℂ) • (0 : Operator) ≠ (1 : ℂ) • (1 : Operator)
  simpa only [one_smul] using (zero_ne_one : (0 : Operator) ≠ 1)

def family : Registration arena.{u} (type_of% @kernelOp_weighted_sum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernelOp_weighted_sum.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · rintro ⟨⟩
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim _ _)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernelOp_weighted_sum.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernelLinearity.unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernelLinearity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p T => p.2.1 p.2.2 • T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernelLinearity
    definition := none
    coordinates := #[0, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernelLinearity
