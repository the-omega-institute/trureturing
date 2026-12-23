import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TwoTonedTilings.Runs
import Reg.Support.SingleDependentReadout

/-! Audit of the marked-run count as the total of the source composition varies. -/

namespace Reg.D5.S3.Combinatorics.TwoTonedTilings.Runs

open _root_.D5.S3.Combinatorics.TwoTonedTilings
open _root_.D5.S3.Combinatorics.TwoTonedTilings.Runs
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℕ × ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p n => R n p.1 p.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n k l : ℕ, 0 < k → 0 < l →
    (r.readout () (k, l) n : ℤ) =
      aOne ((n : ℤ) - (k : ℤ) * (l : ℤ)) -
      2 * (aOne ((n : ℤ) - ((l : ℤ) + 1) * (k : ℤ)) : ℤ) +
      aOne ((n : ℤ) - ((l : ℤ) + 2) * (k : ℤ))

private theorem sum_zero_list (xs : List ℕ) (pos : ∀ a ∈ xs, 0 < a)
    (hz : xs.sum = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hp := pos x (by simp)
    simp at hz
    omega

private theorem aOne_zero : aOne 0 = 1 := by
  change Nat.card (Tiling 0 1 0) = 1
  rw [Nat.card_congr (oneRedTilingEquivSplit 0)]
  let : Unique (WhiteSplit 0) := {
    default := ⟨[], [], by simp, by simp, by simp⟩
    uniq := fun x => by
      have h := x.weight
      exact WhiteSplit.ext
        (sum_zero_list _ x.before_pos (by omega))
        (sum_zero_list _ x.after_pos (by omega)) }
  exact Nat.card_unique

private theorem aOne_neg {m : ℤ} (h : m < 0) : aOne m = 0 := ite_eq_left h

private theorem count_zero : (R 0 1 1 : ℤ) = 0 := by
  have h := conjecture_3_44 0 1 1 (by decide) (by decide)
  norm_num [aOne_neg (show (-1 : ℤ) < 0 by decide),
    aOne_neg (show (-2 : ℤ) < 0 by decide),
    aOne_neg (show (-3 : ℤ) < 0 by decide)] at h
  exact_mod_cast h

private theorem count_one : (R 1 1 1 : ℤ) = 1 := by
  have h := conjecture_3_44 1 1 1 (by decide) (by decide)
  norm_num [aOne_zero, aOne_neg (show (-1 : ℤ) < 0 by decide),
    aOne_neg (show (-2 : ℤ) < 0 by decide)] at h
  exact_mod_cast h

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h 1 1 1 (by decide) (by decide)
  rw [← conjecture_3_44 1 1 1 (by decide) (by decide), count_one] at bad
  exact (by decide : (0 : ℤ) ≠ 1) bad

def evidence : Registration arena (type_of% @conjecture_3_44) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨conjecture_3_44, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨(1, 1), 0, 1, ?_⟩
    intro h
    change R 0 1 1 = R 1 1 1 at h
    have he := congrArg (fun x : ℕ => (x : ℤ)) h
    rw [count_zero, count_one] at he
    exact (by decide : (0 : ℤ) ≠ 1) he

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@conjecture_3_44) (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.TwoTonedTilings.Runs.conjecture_3_44.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TwoTonedTilings.Runs.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => R n p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TwoTonedTilings.Runs
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.TwoTonedTilings.Runs
