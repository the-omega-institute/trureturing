import D5.S3.Topology.Quandles.AlternatingThreeBraidColorings
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.ZMod.Basic

/-! The readout is the closed-coloring count at a varying power of the alternating braid. -/

namespace Reg.D5.S3.Topology.Quandles.AlternatingThreeBraidColorings

open LeanInformationAudit Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.QuandleMarkovColoring
open _root_.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum (affineQuandle)
open _root_.D5.S3.Topology.Quandles.AlternatingThreeBraidColorings

noncomputable section

universe u v

structure Inputs where
  K : Type u
  fieldK : Field K
  t : letI := fieldK; Kˣ

attribute [instance] Inputs.fieldK

abbrev signature : Signature where
  Params := Inputs.{u}
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ P n =>
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := P.K) P.t)
    Nat.card (ClosedColorings P.K (alternatingWord ^ n))) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [fieldK : Field K] [Finite K] (t : Kˣ) (n : ℕ),
    R.readout () ⟨K, fieldK, t⟩ n =
      Nat.card K ^ (1 + (IsBezout.gcd (differencePolynomial t)
        (∑ j ∈ Finset.range n, X ^ j)).natDegree)

private theorem bridge : (type_of% (@coloring_count_eq.{u})) ↔ arena.{u}.Law actual.{u} :=
  Iff.rfl

private def sample : Inputs.{u} :=
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  { K := ULift.{u} (ZMod 2), fieldK := inferInstance, t := 1 }

private instance sampleFinite : Finite sample.{u}.K :=
  inferInstanceAs (Finite (ULift.{u} (ZMod 2)))

private theorem rejection : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hzero := @h sample.{u}.K sample.{u}.fieldK sampleFinite sample.{u}.t 1
  exact (Nat.ne_of_gt (pow_pos (Finite.card_pos (α := sample.{u}.K)) _)) hzero.symm

private theorem actual_zero (P : Inputs.{u}) : actual.readout () P 0 = Nat.card P.K ^ 3 := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := P.K) P.t)
  change Nat.card (ClosedColorings P.K (alternatingWord ^ (0 : ℕ))) = _
  let e : ClosedColorings P.K (alternatingWord ^ (0 : ℕ)) ≃ (Fin 3 → P.K) := {
    toFun := Subtype.val
    invFun := fun c => ⟨c, by simp⟩ }
  rw [Nat.card_congr e]
  simp [Nat.card_fun]

private theorem actual_one (P : Inputs.{u}) [Finite P.K] : actual.readout () P 1 = Nat.card P.K := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := P.K) P.t)
  change Nat.card (ClosedColorings P.K (alternatingWord ^ (1 : ℕ))) = _
  rw [@coloring_count_eq P.K P.fieldK _ P.t 1]
  simp only [Finset.sum_range_one, pow_zero]
  have h : IsUnit (IsBezout.gcd (differencePolynomial P.t) (1 : P.K[X])) :=
    isUnit_iff_dvd_one.mpr (IsBezout.gcd_dvd_right _ _)
  rw [natDegree_eq_zero_of_isUnit h, add_zero, pow_one]

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro i
  refine ⟨sample.{u}, 0, 1, fun h => ?_⟩
  change actual.readout () sample.{u} 0 = actual.readout () sample.{u} 1 at h
  rw [actual_zero, actual_one] at h
  have hq : 1 < Nat.card sample.{u}.K := Finite.one_lt_card
  exact (by decide : (3 : ℕ) ≠ 1)
    (Nat.pow_right_injective (Nat.succ_le_iff.mpr hq) (h.trans (pow_one _).symm))

def family : Registration arena.{u} (type_of% (@coloring_count_eq.{u})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp coloring_count_eq, rejected, rejection⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejection⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coloring_count_eq.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.Quandles.AlternatingThreeBraidColorings.coloring_count_eq.__information_unit
  realizationName := `Reg.D5.S3.Topology.Quandles.AlternatingThreeBraidColorings.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P n =>
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := P.K) P.t)
    Nat.card (ClosedColorings P.K (alternatingWord ^ n))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Quandles.AlternatingThreeBraidColorings
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev periodArena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [fieldK : Field K] [Finite K] (t : Kˣ) (k : ℕ),
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := K) t)
    (∀ n > 0, Nat.card (ClosedColorings K (alternatingWord ^ (n + k))) =
      R.readout () ⟨K, fieldK, t⟩ n) ↔ orderOf (braidAction K 3 alternatingWord) ∣ k

private theorem period_bridge :
    (type_of% (@coloring_count_period_iff.{u})) ↔ periodArena.{u}.Law actual.{u} :=
  Iff.rfl

private theorem period_rejection : ¬ periodArena.{u}.Law rejected.{u} := by
  intro h
  have hzero := ((@h sample.{u}.K sample.{u}.fieldK sampleFinite sample.{u}.t 0).mpr (dvd_zero _)) 1 (by decide)
  change actual.readout () sample.{u} 1 = 0 at hzero
  rw [actual_one] at hzero
  exact (Nat.ne_of_gt (Finite.card_pos (α := sample.{u}.K))) hzero

def periodFamily : Registration periodArena.{u} (type_of% (@coloring_count_period_iff.{u})) where
  actual := actual
  bridge := period_bridge
  variation := ⟨period_bridge.mp coloring_count_period_iff, rejected, period_rejection⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, period_rejection⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def periodRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coloring_count_period_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.Quandles.AlternatingThreeBraidColorings.coloring_count_period_iff.__information_unit
  realizationName := `Reg.D5.S3.Topology.Quandles.AlternatingThreeBraidColorings.periodFamily
  realizationSource := none
  generated := false
  arena := .source ⟨periodArena.{u}⟩
  objectArena := .source ⟨periodArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source periodArena.{u} ⟨periodFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P n =>
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := P.K) P.t)
    Nat.card (ClosedColorings P.K (alternatingWord ^ n))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Quandles.AlternatingThreeBraidColorings
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev traceTwoArena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [fieldK : Field K] [Finite K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (t : Kˣ) (_ht : 1 - (t : K) - (↑t⁻¹ : K) = 2) (n : ℕ),
    R.readout () ⟨K, fieldK, t⟩ n =
      if p = 2 then
        if 4 ∣ n then Nat.card K ^ 3 else if 2 ∣ n then Nat.card K ^ 2 else Nat.card K
      else if p ∣ n then Nat.card K ^ 3 else Nat.card K

private theorem trace_two_rejection : ¬ traceTwoArena.{u}.Law rejected.{u} := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := ULift.{u} (ZMod 3)
  have hh := h (K := K) (p := 3) (1 : Kˣ) (by decide) 1
  change 0 = (if 3 = 2 then _ else if 3 ∣ 1 then _ else Nat.card K) at hh
  simp only [ite_eq_right (by decide : (3 : ℕ) ≠ 2), ite_eq_right (by decide : ¬ (3 : ℕ) ∣ 1)] at hh
  exact (Nat.ne_of_gt (Finite.card_pos (α := K))) hh.symm

abbrev traceNegTwoArena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [fieldK : Field K] [Finite K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (_hp : p ≠ 2) (t : Kˣ)
    (_ht : 1 - (t : K) - (↑t⁻¹ : K) = -2) (n : ℕ),
    R.readout () ⟨K, fieldK, t⟩ n =
      if 2 ∣ n then if p ∣ n then Nat.card K ^ 3 else Nat.card K ^ 2 else Nat.card K

private theorem trace_neg_two_rejection : ¬ traceNegTwoArena.{u}.Law rejected.{u} := by
  intro h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let K := ULift.{u} (ZMod 5)
  have hh := h (K := K) (p := 5) (by decide) (-1 : Kˣ) (by decide) 1
  change 0 = (if 2 ∣ 1 then _ else Nat.card K) at hh
  simp only [ite_eq_right (by decide : ¬ (2 : ℕ) ∣ 1)] at hh
  exact (Nat.ne_of_gt (Finite.card_pos (α := K))) hh.symm

abbrev separableArena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [fieldK : Field K] {L : Type v} [Field L]
    [Algebra K L] [Finite K] (t : Kˣ) (n : ℕ) (a : L)
    (_hsep : (differencePolynomial t).Separable)
    (_ha : ((differencePolynomial t).map (algebraMap K L)).IsRoot a),
    R.readout () ⟨K, fieldK, t⟩ n =
      if orderOf a ∣ n then Nat.card K ^ 3 else Nat.card K

private theorem separable_rejection : ¬ separableArena.{u,v}.Law rejected.{u} := by
  intro h
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let K := ULift.{u} (ZMod 13)
  let L := ULift.{v} (ZMod 13)
  let t : Kˣ := Units.mk0 4 (by decide)
  -- The polynomial at this unit is X² + 1 over the field of thirteen elements.
  have htrace : 1 - (t : K) - (↑t⁻¹ : K) = 0 := by
    have hi : (↑t⁻¹ : K) = 10 := Units.inv_eq_of_mul_eq_one_right (by
      change (4 : K) * 10 = 1
      decide)
    rw [hi]
    change 1 - (4 : K) - 10 = 0
    decide
  have hpoly : differencePolynomial t = X ^ 2 - C (-1 : K) := by
    rw [differencePolynomial]
    change X ^ 2 - C (1 - (t : K) - (↑t⁻¹ : K)) * X + 1 = _
    rw [htrace, map_zero, zero_mul, sub_zero, map_neg, map_one, sub_neg_eq_add]
  have hsep : (differencePolynomial t).Separable := by
    rw [hpoly]
    exact separable_X_pow_sub_C (-1 : K) (by decide) (by decide)
  let : Algebra K L := RingHom.toAlgebra
    ((ULift.ringEquiv : L ≃+* ZMod 13).symm.toRingHom.comp
      (ULift.ringEquiv : K ≃+* ZMod 13).toRingHom)
  have ha : ((differencePolynomial t).map (algebraMap K L)).IsRoot (5 : L) := by
    rw [hpoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_neg, map_one, IsRoot, eval_sub, eval_pow, eval_X, eval_C]
    decide
  have hh := h (K := K) (L := L) t 0 (5 : L) hsep ha
  change 0 = (if orderOf (5 : L) ∣ 0 then Nat.card K ^ 3 else Nat.card K) at hh
  simp only [dvd_zero, ite_eq_left] at hh
  exact (Nat.ne_of_gt (pow_pos (Finite.card_pos (α := K)) _)) hh.symm

def traceTwoFamily : Registration traceTwoArena.{u} (type_of% (@coloring_count_trace_two.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coloring_count_trace_two.{u}, rejected, trace_two_rejection⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, trace_two_rejection⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def traceTwoRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coloring_count_trace_two.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.Quandles.AlternatingThreeBraidColorings.coloring_count_trace_two.__information_unit
  realizationName := `Reg.D5.S3.Topology.Quandles.AlternatingThreeBraidColorings.traceTwoFamily
  realizationSource := none
  generated := false
  arena := .source ⟨traceTwoArena.{u}⟩
  objectArena := .source ⟨traceTwoArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceTwoArena.{u} ⟨traceTwoFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P n =>
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := P.K) P.t)
    Nat.card (ClosedColorings P.K (alternatingWord ^ n))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Quandles.AlternatingThreeBraidColorings
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def traceNegTwoFamily : Registration traceNegTwoArena.{u} (type_of% (@coloring_count_trace_neg_two.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coloring_count_trace_neg_two.{u}, rejected, trace_neg_two_rejection⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, trace_neg_two_rejection⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def traceNegTwoRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coloring_count_trace_neg_two.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.Quandles.AlternatingThreeBraidColorings.coloring_count_trace_neg_two.__information_unit
  realizationName := `Reg.D5.S3.Topology.Quandles.AlternatingThreeBraidColorings.traceNegTwoFamily
  realizationSource := none
  generated := false
  arena := .source ⟨traceNegTwoArena.{u}⟩
  objectArena := .source ⟨traceNegTwoArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceNegTwoArena.{u} ⟨traceNegTwoFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P n =>
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := P.K) P.t)
    Nat.card (ClosedColorings P.K (alternatingWord ^ n))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Quandles.AlternatingThreeBraidColorings
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def separableFamily : Registration separableArena.{u,v} (type_of% (@coloring_count_separable.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coloring_count_separable.{u,v}, rejected, separable_rejection⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, separable_rejection⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def separableRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coloring_count_separable.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.Quandles.AlternatingThreeBraidColorings.coloring_count_separable.__information_unit
  realizationName := `Reg.D5.S3.Topology.Quandles.AlternatingThreeBraidColorings.separableFamily
  realizationSource := none
  generated := false
  arena := .source ⟨separableArena.{u,v}⟩
  objectArena := .source ⟨separableArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source separableArena.{u,v} ⟨separableFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P n =>
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := P.K) P.t)
    Nat.card (ClosedColorings P.K (alternatingWord ^ n))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Quandles.AlternatingThreeBraidColorings
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Topology.Quandles.AlternatingThreeBraidColorings
