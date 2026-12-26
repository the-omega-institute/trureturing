import D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the rational ranks and the number of nonsingular blocks. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices

open _root_.D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices
open _root_.D5.S3.Algebra.CayleyDicksonNullity.PairNullity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

open _root_.D5.S3.Algebra.CayleyDicksonCrossHalfRank (Half pivot lowerRight upperRight lowerLeft)

namespace Rank

private abbrev sig : Signature :=
  signature (Σ n : ℕ, CayleyDicksonRank.Index n)
    (fun p => CayleyDicksonRank.Index p.1) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p b => (CayleyDicksonRank.left p.2 b).rank) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {n : ℕ} (a b : CayleyDicksonRank.Index n),
    r.readout () ⟨n, a⟩ b + nu n a b = 2 ^ n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h (n := 1) 0 1
  change 0 + nu 1 0 1 = 2 ^ 1 at h0
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨4, 1⟩, 10, 0, ?_⟩
  have h1 := left_rank_add_nu (n := 4) 1 10
  have h2 := left_rank_add_nu (n := 4) 1 0
  change _ + nu 4 1 10 = _ at h1
  change _ + nu 4 1 0 = _ at h2
  rw [show nu 4 1 10 = 4 by decide] at h1
  rw [show nu 4 1 0 = 0 by decide] at h2
  change (CayleyDicksonRank.left (n := 4) 1 10).rank ≠ (CayleyDicksonRank.left (n := 4) 1 0).rank
  omega

def source : Registration arena (type_of% @left_rank_add_nu) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@left_rank_add_nu, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@left_rank_add_nu) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices.left_rank_add_nu.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices.Rank.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p b => (CayleyDicksonRank.left p.2 b).rank)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rank

namespace Blocks

private abbrev sig : Signature :=
  signature (Σ n : ℕ, Half n)
    (fun p => Half p.1) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ q j => (Finset.univ.filter fun p : Half q.1 =>
      pivot q.2 p * lowerRight q.2 j p ≠ upperRight q.2 j p * lowerLeft j p).card)
          (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {n : ℕ} (i j : Half n), r.readout () ⟨n, i⟩ j + nu (n + 1) i (2 ^ n + j) = 2 ^ n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h (n := 0) 0 0
  change 0 + nu 1 0 1 = 2 ^ 0 at h0
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨3, 1⟩, 2, 0, ?_⟩
  have h1 := card_nonsingular_blocks (n := 3) 1 2
  have h2 := card_nonsingular_blocks (n := 3) 1 0
  change _ + nu 4 1 10 = _ at h1
  change _ + nu 4 1 8 = _ at h2
  rw [show nu 4 1 10 = 4 by decide] at h1
  rw [show nu 4 1 8 = 0 by decide] at h2
  intro h
  replace h : (Finset.univ.filter fun p : Half 3 =>
      pivot 1 p * lowerRight 1 2 p ≠ upperRight 1 2 p * lowerLeft 2 p).card =
    (Finset.univ.filter fun p : Half 3 =>
      pivot 1 p * lowerRight 1 0 p ≠ upperRight 1 0 p * lowerLeft 0 p).card := h
  omega

def source : Registration arena (type_of% @card_nonsingular_blocks) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_nonsingular_blocks, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_nonsingular_blocks) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices.card_nonsingular_blocks.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices.Blocks.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ q j => (Finset.univ.filter fun p : Half q.1 =>
      pivot q.2 p * lowerRight q.2 j p ≠ upperRight q.2 j p * lowerLeft j p).card)
          (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Blocks

end Reg.D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices
