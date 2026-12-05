import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-!
# Registration of the least Klein64 preparation rank

Each public theorem is registered against the channel iterate as its readout. The erased
readout, which forgets its input, falsifies every registered law.
-/

namespace Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank

open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev Parameters := Σ _ : ℚ, ℕ

private abbrev orbitSignature :=
  Reg.Support.SingleDependentReadout.signature Parameters (fun _ => State) (fun _ => State)

private def actual : Realization orbitSignature :=
  realize orbitSignature (fun _ p M => (step p.1)^[p.2 + 1] M) (fun e => nomatch e)

/-- The readout that forgets its input. -/
private def erased : Realization orbitSignature :=
  realize orbitSignature (fun _ _ _ => 0) (fun e => nomatch e)

/-- The ranks reached through an arbitrary readout. -/
private abbrev ranksVia (R : Realization orbitSignature) (r : ℚ) (k : ℕ) (N : State) :
    Set ℕ :=
  {i | ∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank = i ∧ R.readout () ⟨r, k⟩ M = N}

private theorem output_ne_zero (X Z : ℚ) : output X Z ≠ 0 := by
  intro h
  have a := congrArg (fun M : State => M (false, 0) (false, 0)) h
  have b := congrArg (fun M : State => M (true, 0) (true, 0)) h
  norm_num [output, sheet] at a b
  linarith

private theorem erased_empty (r : ℚ) (k : ℕ) (X Z : ℚ) :
    sInf (ranksVia erased r k (output X Z)) = 0 := by
  have e : ranksVia erased r k (output X Z) = ∅ := by
    ext i
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _, _, h⟩
    exact output_ne_zero X Z h.symm
  rw [e, Nat.sInf_empty]

private theorem center_ne_pole : output 0 0 ≠ output 0 1 := by
  intro h
  have entry := congrArg (fun M : State => M (false, 0) (false, 0)) h
  norm_num [output, sheet] at entry

private theorem input_dependence (r : ℚ) :
    ∃ M N : State, (step r)^[0 + 1] M ≠ (step r)^[0 + 1] N := by
  obtain ⟨M, _, _, _, hM⟩ :=
    (rank_one_reachability r 0 (output 0 0)).mpr ⟨0, 0, ⟨1, 0, 0, by norm_num⟩, by simp⟩
  obtain ⟨N, _, _, _, hN⟩ :=
    (rank_one_reachability r 0 (output 0 1)).mpr
      ⟨0, -1, ⟨0, 0, 0, by norm_num⟩, by norm_num⟩
  exact ⟨M, N, by rw [hM, hN]; exact center_ne_pole⟩

private theorem dependence : ObservationalDependence orbitSignature actual := by
  intro i
  obtain ⟨M, N, h⟩ := input_dependence 0
  exact ⟨⟨0, 0⟩, M, N, h⟩

/-- The mixed state `I/8`, of rank eight. -/
private def maximallyMixed : State := (1 / 8 : ℚ) • (1 : State)

private theorem maximallyMixed_valid :
    maximallyMixed.PosSemidef ∧ maximallyMixed.trace = 1 ∧ maximallyMixed.rank = 8 := by
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num), ?_, ?_⟩
  · simp [maximallyMixed, Matrix.trace_smul, Matrix.trace_one]
  · rw [maximallyMixed, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num)), Matrix.rank_one]
    simp

namespace OneOrTwo

/-- A readout that sends exactly the inputs of rank at least three to zero. -/
private noncomputable def bad : Realization orbitSignature :=
  realize orbitSignature (fun _ _ M => if 3 ≤ M.rank then 0 else output 0 0)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := orbitSignature
  Law R := ∀ (r : ℚ) (k : ℕ) (N : State), (ranksVia R r k N).Nonempty →
    sInf (ranksVia R r k N) = 1 ∨ sInf (ranksVia R r k N) = 2

private theorem bad_fails : ¬ arena.Law bad := by
  intro h
  obtain ⟨hp, ht, hr⟩ := maximallyMixed_valid
  have ne : (ranksVia bad 0 0 0).Nonempty := by
    refine ⟨8, maximallyMixed, hp, ht, hr, ?_⟩
    change (if 3 ≤ maximallyMixed.rank then (0 : State) else output 0 0) = 0
    rw [hr]
    rfl
  obtain ⟨M, _, _, hM, he⟩ := Nat.sInf_mem ne
  change (if 3 ≤ M.rank then (0 : State) else output 0 0) = 0 at he
  have big : 3 ≤ M.rank := by
    by_contra hn
    simp only [hn, ↓reduceIte] at he
    exact output_ne_zero 0 0 he
  rcases h 0 0 0 ne with e | e <;> omega

def source : Registration arena (type_of% @leastPreparationRank_one_or_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨leastPreparationRank_one_or_two, bad, bad_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual bad bad_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@leastPreparationRank_one_or_two) (Realization orbitSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank.leastPreparationRank_one_or_two.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitSignature (fun _ p M => (step p.1)^[p.2 + 1] M)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end OneOrTwo

namespace EqOne

private abbrev arena : Arena where
  signature := orbitSignature
  Law R := ∀ (r : ℚ) (k : ℕ) (X Z : ℚ), r ≠ 0 →
    (sInf (ranksVia R r k (output X Z)) = 1 ↔
      ∃ a b c : ℚ, (X / r^(k + 1))^2 + Z^2 + a^2 + b^2 + c^2 = 1)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := (h 1 0 0 0 one_ne_zero).mpr ⟨1, 0, 0, by norm_num⟩
  rw [erased_empty] at e
  omega

def source : Registration arena (type_of% @leastPreparationRank_eq_one_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨leastPreparationRank_eq_one_iff, erased, erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@leastPreparationRank_eq_one_iff) (Realization orbitSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank.leastPreparationRank_eq_one_iff.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitSignature (fun _ p M => (step p.1)^[p.2 + 1] M)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end EqOne

namespace EqTwo

private abbrev arena : Arena where
  signature := orbitSignature
  Law R := ∀ (r : ℚ) (k : ℕ) (X Z : ℚ), r ≠ 0 →
    (sInf (ranksVia R r k (output X Z)) = 2 ↔
      (X / r^(k + 1))^2 + Z^2 ≤ 1 ∧
        ¬ ∃ a b c : ℚ, (X / r^(k + 1))^2 + Z^2 + a^2 + b^2 + c^2 = 1)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := (h 1 0 (3 / 4) 0 one_ne_zero).mpr ⟨by norm_num, ?_⟩
  · rw [erased_empty] at e
    omega
  rintro ⟨a, b, c, hs⟩
  have := (D5.S3.QuadraticForms.LegendreThreeSquares.rational_ternary_iff 7).mp
    ⟨4 * a, 4 * b, 4 * c, by norm_num at hs ⊢; linear_combination 16 * hs⟩
  exact this ⟨0, 0, rfl⟩

def source : Registration arena (type_of% @leastPreparationRank_eq_two_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨leastPreparationRank_eq_two_iff, erased, erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@leastPreparationRank_eq_two_iff) (Realization orbitSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank.leastPreparationRank_eq_two_iff.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitSignature (fun _ p M => (step p.1)^[p.2 + 1] M)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end EqTwo

namespace Opposite

private abbrev arena : Arena where
  signature := orbitSignature
  Law R := ∀ (r : ℚ) (k : ℕ), r ≠ 0 → (r^(k + 1))^2 ≠ 1 →
    ∃ ρ : ℚ, 0 < ρ ∧ (ρ / r^(k + 1))^2 < 1 ∧ ρ^2 < 1 ∧
      (output ρ 0 * output ρ 0).trace = (output 0 ρ * output 0 ρ).trace ∧
      ((sInf (ranksVia R r k (output ρ 0)) = 1 ∧ sInf (ranksVia R r k (output 0 ρ)) = 2) ∨
        (sInf (ranksVia R r k (output ρ 0)) = 2 ∧ sInf (ranksVia R r k (output 0 ρ)) = 1))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨ρ, _, _, _, _, hl⟩ := h (1 / 2) 0 (by norm_num) (by norm_num)
  rw [erased_empty, erased_empty] at hl
  omega

def source : Registration arena (type_of% @opposite_axis_least_ranks) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨opposite_axis_least_ranks, erased, erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@opposite_axis_least_ranks) (Realization orbitSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank.opposite_axis_least_ranks.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitSignature (fun _ p M => (step p.1)^[p.2 + 1] M)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Opposite

namespace Determines

/-- With the erased readout every reachable target is zero, so purity trivially
determines the least rank at every retention. -/
private theorem erased_determines (r : ℚ) (k : ℕ) :
    ∀ N₁ N₂ : State, (ranksVia erased r k N₁).Nonempty →
      (ranksVia erased r k N₂).Nonempty → (N₁ * N₁).trace = (N₂ * N₂).trace →
        sInf (ranksVia erased r k N₁) = sInf (ranksVia erased r k N₂) := by
  rintro N₁ N₂ ⟨_, _, _, _, _, h₁⟩ ⟨_, _, _, _, _, h₂⟩ _
  change (0 : State) = N₁ at h₁
  change (0 : State) = N₂ at h₂
  subst h₁ h₂
  rfl

private abbrev arena : Arena where
  signature := orbitSignature
  Law R := ∀ (r : ℚ) (k : ℕ),
    (∀ N₁ N₂ : State, (ranksVia R r k N₁).Nonempty → (ranksVia R r k N₂).Nonempty →
        (N₁ * N₁).trace = (N₂ * N₂).trace →
          sInf (ranksVia R r k N₁) = sInf (ranksVia R r k N₂)) ↔
      r = 0 ∨ r = 1 ∨ r = -1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := (h (1 / 2) 0).mp (erased_determines (1 / 2) 0)
  norm_num at e

def source : Registration arena (type_of% @purity_determines_least_rank_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨purity_determines_least_rank_iff, erased, erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@purity_determines_least_rank_iff) (Realization orbitSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank.purity_determines_least_rank_iff.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitSignature (fun _ p M => (step p.1)^[p.2 + 1] M)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Determines

end Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank
