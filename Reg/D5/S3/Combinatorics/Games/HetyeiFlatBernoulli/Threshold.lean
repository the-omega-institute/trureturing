import D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Threshold
import Reg.D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Game

/-! Source-bound registration of the losing-count observations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Threshold

open _root_.Hetyei
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature := Game.signature

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => kappa n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := (∀ n : ℕ, 12 ≤ n → R.readout () () n < n * kappa (n - 1)) ∧
      11 * kappa 10 < kappa 11

noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ n => n * kappa (n - 1)) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law.1 12 (by decide)
  dsimp only [rejected, realize] at h
  exact (Nat.lt_irrefl _) h

noncomputable def family : Registration arena (type_of% flatBernoulli_sharp_threshold) where
  actual := actual
  bridge := by
    dsimp only [arena, actual, realize]
    rfl
  variation := by
    refine ⟨?_, rejected, rejected_law⟩
    dsimp only [arena, actual, realize]
    exact flatBernoulli_sharp_threshold
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 1, 2, ?_⟩
    change kappa 1 ≠ kappa 2
    simp [Game.rank_one, Game.rank_two]

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    flatBernoulli_sharp_threshold (Realization signature) Unit Unit where
  unitName := `Hetyei.flatBernoulli_sharp_threshold.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Threshold.family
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
    owner := `D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Threshold
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["fn", "arg", "body", "body", "fn", "arg", "fn"]
        stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Threshold
