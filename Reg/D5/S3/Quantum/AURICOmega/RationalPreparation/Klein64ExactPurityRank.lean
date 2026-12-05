import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-!
# Registration of the least Klein64 preparation rank

Both public theorems are registered against the channel iterate as their readout. The erased
readout, which forgets its input, falsifies both registered laws.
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
