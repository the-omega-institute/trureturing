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

universe u

structure Inputs where
  K : Type u
  fieldK : Field K
  finiteK : Finite K
  t : letI := fieldK; Kˣ

attribute [instance] Inputs.fieldK Inputs.finiteK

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
    coloringCount P.K ⟨⟨3, by decide⟩, alternatingWord ^ n⟩) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ (P : Inputs.{u}) n, R.readout () P n =
    Nat.card P.K ^ (1 + (IsBezout.gcd (differencePolynomial P.t)
      (∑ j ∈ Finset.range n, X ^ j)).natDegree)

private theorem bridge : (type_of% (@coloring_count_eq.{u})) ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h P n
    exact h P.t n
  · intro h K fieldK finiteK t n
    exact h ⟨K, fieldK, finiteK, t⟩ n

private def sample : Inputs.{u} :=
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  { K := ULift.{u} (ZMod 2), fieldK := inferInstance, finiteK := inferInstance, t := 1 }

private theorem rejection : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hzero := h sample.{u} 1
  exact (Nat.ne_of_gt (pow_pos (Finite.card_pos (α := sample.{u}.K)) _)) hzero.symm

private theorem actual_zero (P : Inputs.{u}) : actual.readout () P 0 = Nat.card P.K ^ 3 := by
  let := affineQuandle (LinearEquiv.smulOfUnit (M := P.K) P.t)
  change Nat.card (ClosedColorings P.K (alternatingWord ^ (0 : ℕ))) = _
  let e : ClosedColorings P.K (alternatingWord ^ (0 : ℕ)) ≃ (Fin 3 → P.K) := {
    toFun := Subtype.val
    invFun := fun c => ⟨c, by simp⟩ }
  rw [Nat.card_congr e]
  simp [Nat.card_fun]

private theorem actual_one (P : Inputs.{u}) : actual.readout () P 1 = Nat.card P.K := by
  rw [bridge.mp coloring_count_eq P 1]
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
    coloringCount P.K ⟨⟨3, by decide⟩, alternatingWord ^ n⟩) (fun e => nomatch e))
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
  Law R := ∀ (P : Inputs.{u}) k,
    letI := affineQuandle (LinearEquiv.smulOfUnit (M := P.K) P.t)
    (∀ n > 0, coloringCount P.K ⟨⟨3, by decide⟩, alternatingWord ^ (n + k)⟩ =
      R.readout () P n) ↔ orderOf (braidAction P.K 3 alternatingWord) ∣ k

private theorem period_bridge :
    (type_of% (@coloring_count_period_iff.{u})) ↔ periodArena.{u}.Law actual.{u} := by
  constructor
  · intro h P k
    exact h P.t k
  · intro h K fieldK finiteK t k
    exact h ⟨K, fieldK, finiteK, t⟩ k

private theorem period_rejection : ¬ periodArena.{u}.Law rejected.{u} := by
  intro h
  have hzero := ((h sample.{u} 0).mpr (dvd_zero _)) 1 (by decide)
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
    coloringCount P.K ⟨⟨3, by decide⟩, alternatingWord ^ n⟩) (fun e => nomatch e))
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

end
end Reg.D5.S3.Topology.Quandles.AlternatingThreeBraidColorings
