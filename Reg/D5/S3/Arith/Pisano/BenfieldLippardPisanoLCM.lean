import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM
import Reg.Support.DependentFamily

/-! Source-bound observations of the rank of apparition in the recurrence laws. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM

open _root_.D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM
open _root_.D5.S3.Arith.Pisano.BenfieldLippardPisanoInfiniteRangeRefutation
  (fib TailPeriod)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := ℤ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ K m => rank K m) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev specificationArena : Arena where
  signature := signature
  Law R := ∀ (K : ℤ) {m : ℕ} (_hm : 0 < m),
    IsLeast {j : ℕ | 0 < j ∧ (fib K 1 j : ZMod m) = 0} (R.readout () K m) ∧
      IsLeast {t : ℕ | 0 < t ∧ TailPeriod K 1 m 0 t} (period K m)

abbrev lcmArena : Arena where
  signature := signature
  Law R := ∀ (K : ℤ) (m n : ℕ),
    rank K (m.lcm n) = (R.readout () K m).lcm (rank K n) ∧
      period K (m.lcm n) = (period K m).lcm (period K n)

abbrev countArena : Arena where
  signature := signature
  Law R := ∀ (K : ℤ) {m : ℕ} (_hm : 0 < m),
    omegaCount K m = period K m / R.readout () K m

private theorem rank_one (K : ℤ) : rank K 1 = 1 := by
  have hs := (rank_period_spec K (by decide : 0 < 1)).1
  exact Nat.le_antisymm (hs.2 (show 0 < (1 : ℕ) ∧ (fib K 1 1 : ZMod 1) = 0
    from ⟨by decide, Subsingleton.elim _ _⟩)) hs.1.1

private theorem period_one (K : ℤ) : period K 1 = 1 := by
  have hs := (rank_period_spec K (by decide : 0 < 1)).2
  exact Nat.le_antisymm (hs.2 (show 0 < (1 : ℕ) ∧ TailPeriod K 1 1 0 1
    from ⟨by decide, fun _ _ => Subsingleton.elim _ _⟩)) hs.1.1

private theorem rejected_specification : ¬ specificationArena.Law rejected := by
  intro h
  have hle := (h 2 (by decide : 0 < 1)).1.2
    (show 0 < (1 : ℕ) ∧ (fib 2 1 1 : ZMod 1) = 0 from ⟨by decide, Subsingleton.elim _ _⟩)
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hle

private theorem rejected_lcm : ¬ lcmArena.Law rejected := by
  intro h
  have hr := (h 2 1 1).1
  norm_num [rejected, realize, rank_one] at hr

private theorem rejected_count : ¬ countArena.Law rejected := by
  intro h
  have hr := h 2 (by decide : 0 < 1)
  rw [omegaCount_eq_div 2 (by decide : 0 < 1), rank_one, period_one] at hr
  exact (by decide : (1 : ℕ) ≠ 0) hr

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨2, 1, 2, ?_⟩
  change rank 2 1 ≠ rank 2 2
  rw [rank_one]
  intro h
  have hz := (rank_period_spec 2 (by decide : 0 < 2)).1.1.2
  rw [← h] at hz
  exact (by decide : (fib 2 1 1 : ZMod 2) ≠ 0) hz

private theorem rank_sensitivity (law : Realization signature → Prop)
    (hbad : ¬ law rejected) : Sensitivity ⟨signature, law⟩ actual := by
  constructor
  · intro role
    exact ⟨rejected, fun other hne => (hne (Subsingleton.elim other role)).elim, rfl, hbad⟩
  · intro anchor
    exact nomatch anchor

def specification : Registration specificationArena (type_of% @rank_period_spec) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_period_spec, rejected, rejected_specification⟩
  sensitivity := rank_sensitivity _ rejected_specification
  dependence := actual_dependence

def lcm : Registration lcmArena (type_of% @rank_period_lcm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_period_lcm, rejected, rejected_lcm⟩
  sensitivity := rank_sensitivity _ rejected_lcm
  dependence := actual_dependence

def count : Registration countArena (type_of% @omegaCount_eq_div) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@omegaCount_eq_div, rejected, rejected_count⟩
  sensitivity := rank_sensitivity _ rejected_count
  dependence := actual_dependence

def specificationAudit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@rank_period_spec) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM.rank_period_spec.__information_unit
  realizationName := `Reg.D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM.specification
  realizationSource := none
  generated := false
  arena := .source ⟨specificationArena⟩
  objectArena := .source ⟨specificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source specificationArena ⟨specification⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ K m => rank K m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lcmAudit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@rank_period_lcm) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM.rank_period_lcm.__information_unit
  realizationName := `Reg.D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM.lcm
  realizationSource := none
  generated := false
  arena := .source ⟨lcmArena⟩
  objectArena := .source ⟨lcmArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lcmArena ⟨lcm⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ K m => rank K m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def countAudit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@omegaCount_eq_div) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM.omegaCount_eq_div.__information_unit
  realizationName := `Reg.D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM.count
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨count⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ K m => rank K m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM
