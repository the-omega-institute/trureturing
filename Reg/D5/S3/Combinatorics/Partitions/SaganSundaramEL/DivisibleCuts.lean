import D5.S3.Combinatorics.Partitions.SaganSundaramEL.DivisibleCuts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The forgetful image observation for the exact rank restriction. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Partitions.SaganSundaramEL.DivisibleCuts

open _root_.Rossi _root_.Rossi.SaganDivisible
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

open Finset

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun p => DivisibleFace p.2 p.1) (fun p => Face p.1)

private def observe (_ : Unit) (p : Σ _ : ℕ, ℕ) (x : DivisibleFace p.2 p.1) : Face p.1 :=
  forget x

private def actual : Realization signature := realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n d : ℕ} (y : Face n),
    (∃ x : DivisibleFace d n, R.readout () ⟨n, d⟩ x = y) ↔
      y = ⊥ ∨ ∃ z : CutChain n, y = (z : Face n) ∧ 0 < n ∧ CutDivisible d z

private def oneBlock : CutChain 1 where
  cuts := ∅
  proper := by simp
  comparable := by simp

private theorem oneBlock_retained : CutDivisible 1 oneBlock :=
  ⟨one_dvd _, fun _ _ => one_dvd _⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, h⟩ := (law (n := 1) (d := 1) (oneBlock : Face 1)).mpr
    (Or.inr ⟨oneBlock, rfl, by decide, oneBlock_retained⟩)
  exact WithBot.bot_ne_coe h

noncomputable def evidence : Registration arena (type_of% (@forget_range_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@forget_range_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    let z : DivisibleChain 1 1 := ⟨oneBlock, by decide, oneBlock_retained⟩
    exact ⟨⟨1, 1⟩, ⊥, (z : DivisibleFace 1 1), WithBot.bot_ne_coe⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.SaganDivisible.forget_range_iff) (Realization signature) Unit Unit where
  unitName := `Rossi.SaganDivisible.forget_range_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.SaganSundaramEL.DivisibleCuts.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => forget x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.SaganSundaramEL.DivisibleCuts
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Partitions.SaganSundaramEL.DivisibleCuts
