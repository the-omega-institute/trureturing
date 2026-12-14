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
open _root_.D5.S1.Recurrence.LucasEvenDescent (companion)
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

abbrev combinedCountArena : Arena where
  signature := signature
  Law R := ∀ (K : ℤ) {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n)
    (_hOne : omegaCount K m = 1),
    omegaCount K (m.lcm n) =
      (rank K m).lcm (omegaCount K n * rank K n) /
        (R.readout () K m).lcm (rank K n)

abbrev singleZeroArena : Arena where
  signature := signature
  Law R := ∀ (K : ℤ) {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n)
    (_hOne : omegaCount K m = 1) (_hw : omegaCount K n = 2 ∨ omegaCount K n = 4),
    omegaCount K (m.lcm n) = 1 ↔
      (rank K n).factorization 2 + (omegaCount K n).factorization 2 ≤
        (R.readout () K m).factorization 2

private theorem rank_eq_of_residue_checks {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hz : (fib 2 1 r : ZMod m) = 0)
    (hsmall : ∀ i : Fin r, 0 < i.val → (fib 2 1 i.val : ZMod m) ≠ 0) :
    rank 2 m = r := by
  have spec := (rank_period_spec 2 hm).1
  apply le_antisymm (spec.2 (show 0 < r ∧ (fib 2 1 r : ZMod m) = 0 from ⟨hr, hz⟩))
  exact Nat.le_of_not_gt fun hlt => hsmall ⟨rank 2 m, hlt⟩ spec.1.1 spec.1.2

private theorem period_eq_of_companion_checks {m p : ℕ} (hp : 0 < p)
    (hone : companion ((2 : ℤ) : ZMod m) (-1) ^ p = 1)
    (hsmall : ∀ i : Fin p, 0 < i.val → companion ((2 : ℤ) : ZMod m) (-1) ^ i.val ≠ 1) :
    period 2 m = p :=
  (orderOf_eq_iff hp).mpr ⟨hone, fun i hi hip => hsmall ⟨i, hi⟩ hip⟩

private theorem rank_four : rank 2 4 = 4 :=
  rank_eq_of_residue_checks (by decide) (by decide) (by decide) (by decide)

private theorem rank_ten : rank 2 10 = 6 :=
  rank_eq_of_residue_checks (by decide) (by decide) (by decide) (by decide)

private theorem count_four : omegaCount 2 4 = 1 := by
  have hp : period 2 4 = 4 :=
    period_eq_of_companion_checks (by decide) (by decide) (by decide)
  rw [omegaCount_eq_div 2 (by decide), rank_four, hp]

private theorem count_ten : omegaCount 2 10 = 2 := by
  have hp : period 2 10 = 12 :=
    period_eq_of_companion_checks (by decide) (by decide) (by decide)
  rw [omegaCount_eq_div 2 (by decide), rank_ten, hp]

private theorem count_lcm_four_ten : omegaCount 2 (Nat.lcm 4 10) = 1 := by
  rw [omegaCount_lcm_eq 2 (by decide) (by decide) count_four, rank_four, rank_ten, count_ten]
  decide

private theorem rejected_combined_count : ¬ combinedCountArena.Law rejected := by
  intro h
  have hbad := h 2 (m := 4) (n := 10) (by decide) (by decide) count_four
  change omegaCount 2 (Nat.lcm 4 10) =
    (rank 2 4).lcm (omegaCount 2 10 * rank 2 10) / (2 : ℕ).lcm (rank 2 10) at hbad
  rw [count_lcm_four_ten, count_ten, rank_four, rank_ten] at hbad
  exact (by decide : (1 : ℕ) ≠ 2) hbad

private theorem rejected_single_zero : ¬ singleZeroArena.Law rejected := by
  intro h
  have hbad := (h 2 (m := 4) (n := 10) (by decide) (by decide) count_four
    (Or.inl count_ten)).mp count_lcm_four_ten
  change (rank 2 10).factorization 2 + (omegaCount 2 10).factorization 2 ≤
    (2 : ℕ).factorization 2 at hbad
  have hSix : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide)]
    simp [Nat.prime_two.factorization_self, Nat.prime_three.factorization]
  rw [rank_ten, count_ten, hSix, Nat.prime_two.factorization_self] at hbad
  exact (by decide : ¬ (1 + 1 : ℕ) ≤ 1) hbad

def combinedCount : Registration combinedCountArena (type_of% @omegaCount_lcm_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@omegaCount_lcm_eq, rejected, rejected_combined_count⟩
  sensitivity := rank_sensitivity _ rejected_combined_count
  dependence := actual_dependence

def singleZero : Registration singleZeroArena (type_of% @omegaCount_lcm_eq_one_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@omegaCount_lcm_eq_one_iff, rejected, rejected_single_zero⟩
  sensitivity := rank_sensitivity _ rejected_single_zero
  dependence := actual_dependence

def combinedCountAudit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@omegaCount_lcm_eq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM.omegaCount_lcm_eq.__information_unit
  realizationName := `Reg.D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM.combinedCount
  realizationSource := none
  generated := false
  arena := .source ⟨combinedCountArena⟩
  objectArena := .source ⟨combinedCountArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source combinedCountArena ⟨combinedCount⟩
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
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def singleZeroAudit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@omegaCount_lcm_eq_one_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM.omegaCount_lcm_eq_one_iff.__information_unit
  realizationName := `Reg.D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM.singleZero
  realizationSource := none
  generated := false
  arena := .source ⟨singleZeroArena⟩
  objectArena := .source ⟨singleZeroArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source singleZeroArena ⟨singleZero⟩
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
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Pisano.BenfieldLippardPisanoLCM
