import D5.S3.Geometry.Convex.ChainlinkCriterion
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.NormNum
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.Convex.ChainlinkCriterion

open _root_.D5.S3.Geometry.Convex.ChainlinkCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private theorem unit_polytope_nonempty :
    (polytope (s := 1) (fun _ => 1) 1).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  intro i
  change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) - 0 ≤ 1 - 1
  norm_num

private abbrev cycleSignature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def cycleActual : Realization cycleSignature :=
  realize cycleSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e)

private def cycleRejected : Realization cycleSignature :=
  realize cycleSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev cycleArena : Arena where
  signature := cycleSignature
  Law R := ∀ {s : ℕ} [NeZero s] (a : Fin s → ℝ) (ℓ : ℝ),
    (polytope a ℓ).Nonempty ↔
      R.readout () () s * ℓ ≤ (∑ i : Fin s, a i) ∧
      ∀ (i : Fin s) (k : ℕ), k < s →
        (k : ℝ) * ℓ ≤ (∑ r ∈ Finset.range (k + 1), a (i - Fin.ofNat s r))

private theorem cycle_rejected_law : ¬ cycleArena.Law cycleRejected := by
  intro h
  have bad := ((@h 1 inferInstance (fun _ => 1) 1).mp unit_polytope_nonempty).1
  change (2 : ℝ) * 1 ≤ (∑ i : Fin 1, (1 : ℝ)) at bad
  norm_num [Fin.sum_univ_one] at bad

def nonempty_iff_source : Registration cycleArena (type_of% (@nonempty_iff)) where
  actual := cycleActual
  bridge := Iff.rfl
  variation := ⟨@nonempty_iff, cycleRejected, cycle_rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity
    cycleArena.Law cycleActual cycleRejected cycle_rejected_law
  dependence := by
    intro _
    refine ⟨(), 1, 2, ?_⟩
    change ((1 : ℕ) : ℝ) ≠ ((2 : ℕ) : ℝ)
    norm_num

def nonempty_iff_registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nonempty_iff) (Realization cycleSignature) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.ChainlinkCriterion.nonempty_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.ChainlinkCriterion.nonempty_iff_source
  realizationSource := none
  generated := false
  arena := .source ⟨cycleArena⟩
  objectArena := .source ⟨cycleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cycleArena ⟨nonempty_iff_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cycleSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.ChainlinkCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev leastPointSignature : Signature :=
  SingleDependentReadout.signature ℕ (fun s => Set (Fin s → ℝ)) (fun s => (Fin s → ℝ) → Prop)

private def leastPointActual : Realization leastPointSignature :=
  realize leastPointSignature (fun _ _ S => IsLeast S) (fun e => nomatch e)

private def leastPointRejected : Realization leastPointSignature :=
  realize leastPointSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev leastPointArena : Arena where
  signature := leastPointSignature
  Law R := ∀ {s : ℕ} [NeZero s] (a : Fin s → ℝ) (ℓ : ℝ) (_h : (polytope a ℓ).Nonempty),
    R.readout () s (polytope a ℓ) (leastPoint a ℓ)

private theorem least_point_rejected_law : ¬ leastPointArena.Law leastPointRejected := by
  intro h
  exact @h 1 inferInstance (fun _ => 1) 1 unit_polytope_nonempty

def isLeast_leastPoint_source :
    Registration leastPointArena (type_of% (@isLeast_leastPoint)) where
  actual := leastPointActual
  bridge := Iff.rfl
  variation := ⟨@isLeast_leastPoint, leastPointRejected, least_point_rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity
    leastPointArena.Law leastPointActual leastPointRejected least_point_rejected_law
  dependence := by
    intro _
    let x : Fin 1 → ℝ := 0
    refine ⟨1, {x}, ∅, ?_⟩
    intro he
    change IsLeast ({x} : Set (Fin 1 → ℝ)) = IsLeast (∅ : Set (Fin 1 → ℝ)) at he
    have hSingleton : IsLeast ({x} : Set (Fin 1 → ℝ)) x := by
      refine ⟨Set.mem_singleton x, ?_⟩
      intro y hy
      have hyx : y = x := Set.eq_of_mem_singleton hy
      subst y
      exact le_rfl
    have hEmpty : IsLeast (∅ : Set (Fin 1 → ℝ)) x := Eq.mp (congrFun he x) hSingleton
    exact Set.notMem_empty x hEmpty.1

def isLeast_leastPoint_registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isLeast_leastPoint) (Realization leastPointSignature) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.ChainlinkCriterion.isLeast_leastPoint.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.ChainlinkCriterion.isLeast_leastPoint_source
  realizationSource := none
  generated := false
  arena := .source ⟨leastPointArena⟩
  objectArena := .source ⟨leastPointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leastPointArena ⟨isLeast_leastPoint_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leastPointSignature (fun _ _ S => IsLeast S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.ChainlinkCriterion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Convex.ChainlinkCriterion
