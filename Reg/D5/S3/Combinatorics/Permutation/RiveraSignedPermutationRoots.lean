import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.RiveraSignedPermutationRoots

/-! The signed permutation-root sum is the observation in the vanishing hypothesis. -/

namespace Reg.D5.S3.Combinatorics.Permutation.RiveraSignedPermutationRoots

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.RiveraSignedPermutationRoots

noncomputable section

open Equiv Finset
private theorem roots_empty (k : ℕ) : signedRoots k 0 = 1 := by
  classical
  simp [signedRoots, filter_singleton]

private theorem roots_transposition : signedRoots 2 2 = 0 := by
  classical
  let s : Perm (Fin 2) := swap 0 1
  have hs : s ≠ 1 := by
    intro h
    have h0 := congrArg (fun e : Perm (Fin 2) => e 0) h
    simp [s, swap_apply_left] at h0
  have hset : (univ : Finset (Perm (Fin 2))) = {1, s} := by
    symm
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    simp [Fintype.card_perm, Ne.symm hs]
  have hpow : s ^ 2 = 1 := by
    simp [s, pow_two]
  have hsign : Perm.sign s = -1 := Perm.sign_swap (by decide)
  unfold signedRoots
  rw [hset, filter_eq_self.mpr]
  · rw [sum_insert (by simpa only [mem_singleton] using Ne.symm hs), sum_singleton]
    simp [hsign]
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · obtain rfl := mem_singleton.mp hx
      exact hpow

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ k c => signedRoots k c) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ k c : ℕ, 0 < k → Even k → 2 ≤ c →
    R.readout () k c = 0 → c * (c - 1) ∣ k

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hd : 3 * (3 - 1) ∣ 2 := h 2 3 (by decide) (by decide) (by decide) rfl
  exact (by decide : ¬ 3 * (3 - 1) ∣ 2) hd

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 0, 2, ?_⟩
  change signedRoots 2 0 ≠ signedRoots 2 2
  rw [roots_empty, roots_transposition]
  decide

def evidence : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Permutation.RiveraSignedPermutationRoots.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.RiveraSignedPermutationRoots.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k c => signedRoots k c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.RiveraSignedPermutationRoots
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.RiveraSignedPermutationRoots
