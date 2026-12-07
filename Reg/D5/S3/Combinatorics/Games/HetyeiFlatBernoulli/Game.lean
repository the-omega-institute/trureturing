import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Game
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

/-! Source-bound registration of the losing-count observations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Game

open _root_.Hetyei
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

theorem rank_one : kappa 1 = 1 := by
  simpa using (kappa_recurrence 0).symm

theorem rank_two : kappa 2 = 0 := by
  have h := kappa_recurrence 1
  norm_num [Fin.sum_univ_succ, rank_one, Nat.factorial, Nat.choose] at h ⊢
  omega

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => kappa n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, (n + 1).factorial = R.readout () () (n + 1) +
      ∑ j : Fin n, kappa (j.val + 1) * ((n - (j.val + 1)).factorial *
        (n + 1).choose (n - j.val))

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law 0
  change Nat.factorial 1 = 0 + ∑ j : Fin 0, kappa (j.val + 1) * _ at h
  simp at h

noncomputable def family : Registration arena (type_of% kappa_recurrence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨kappa_recurrence, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 1, 2, ?_⟩
    change kappa 1 ≠ kappa 2
    simp [rank_one, rank_two]

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    kappa_recurrence (Realization signature) Unit Unit where
  unitName := `Hetyei.kappa_recurrence.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Game.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => kappa n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Game
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "arg", "fn", "arg", "fn"]
        stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Game
