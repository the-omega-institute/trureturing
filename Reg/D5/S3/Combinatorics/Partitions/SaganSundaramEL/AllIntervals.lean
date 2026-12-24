import D5.S3.Combinatorics.Partitions.SaganSundaramEL.AllIntervals
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The strict bottom-cover observation for the exact all-interval labeling law. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Partitions.SaganSundaramEL.AllIntervals

open _root_.Rossi _root_.Rossi.SaganDivisible
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun p => DivisibleChain p.1 (p.1 * p.2)) (fun _ => ℕ)

private noncomputable def observe (_ : Unit) (p : Σ _ : ℕ, ℕ) (a : DivisibleChain p.1 (p.1 * p.2)) : ℕ :=
  bottomEdgeLabel a

private noncomputable def actual : Realization signature := realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => (p.1 * p.2).choose 2 + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ d m : ℕ,
      ∃ strict weak : CoverEdge d (d * m) → Fin ((d * m).choose 2 + 1),
        (∀ (a : DivisibleChain d (d * m)) (h : (⊥ : DivisibleFace d (d * m)) ⋖
            (a : DivisibleFace d (d * m))),
          (strict ⟨(⊥, a), h⟩).val = R.readout () ⟨d, m⟩ a ∧
          (weak ⟨(⊥, a), h⟩).val = bottomEdgeLabel a) ∧
        (∀ (a b : DivisibleChain d (d * m))
            (h : (a : DivisibleFace d (d * m)) ⋖ (b : DivisibleFace d (d * m))),
          (strict ⟨(a, b), h⟩).val = registeredEdgeLabel m a b ∧
          (weak ⟨(a, b), h⟩).val = registeredWeakEdgeLabel m a b) ∧
        ∀ {x y : DivisibleFace d (d * m)} (hxy : x ≤ y), ∃ c : IntervalMaxChain x y,
          (∀ t : IntervalMaxChain x y,
            (intervalMaxChainWord strict hxy t).IsChain (· < ·) ↔ t = c) ∧
          (∀ t : IntervalMaxChain x y,
            (intervalMaxChainWord weak hxy t).IsChain (· ≤ ·) ↔ t = c) ∧
          (∀ t : IntervalMaxChain x y, t ≠ c →
            List.Lex (· < ·) (intervalMaxChainWord strict hxy c) (intervalMaxChainWord strict hxy t) ∧
            List.Lex (· < ·) (intervalMaxChainWord weak hxy c) (intervalMaxChainWord weak hxy t))

private def samplePartition (σ : Equiv.Perm (Fin 2)) : DivisiblePartition 1 2 :=
  ⟨BottomIntervals.atomPartition (by decide) σ, fun _ => one_dvd _⟩

private noncomputable def sample (σ : Equiv.Perm (Fin 2)) : DivisibleChain 1 2 :=
  divisiblePartitionsEquiv (samplePartition σ)

private theorem sample_cover (σ : Equiv.Perm (Fin 2)) :
    (⊥ : DivisibleFace 1 2) ⋖ (sample σ : DivisibleFace 1 2) := by
  apply bot_covBy_iff.mpr
  apply (isAtom_iff_fullRanks _).mpr
  have hcuts : (sample σ).val = divisibleFlag 1 σ := by
    change (BottomIntervals.atomPartition (by decide) σ).toCuts = divisibleFlag 1 σ
    rw [BottomIntervals.atomPartition_toCuts]
    apply CutChain.ext_cuts
    simp [divisibleFlag]
  rw [hcuts]
  exact divisibleFlag_fullRanks σ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let a := sample (Equiv.refl (Fin 2))
  let h := sample_cover (Equiv.refl (Fin 2))
  obtain ⟨s, _, hb, _⟩ := law 1 2
  have hbad := (hb a h).1
  change (s ⟨(⊥, a), h⟩).val = 2 at hbad
  have hbnd := (s ⟨(⊥, a), h⟩).isLt
  change (s ⟨(⊥, a), h⟩).val < 2 at hbnd
  omega

noncomputable def evidence : Registration arena (type_of% (@sagan_sundaram_question_2_8)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sagan_sundaram_question_2_8, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨⟨1, 2⟩, sample (Equiv.refl (Fin 2)), sample (Equiv.swap (0 : Fin 2) 1), ?_⟩
    change bottomEdgeLabel (sample _) ≠ bottomEdgeLabel (sample _)
    simp only [sample, bottomEdgeLabel_equiv]
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.SaganDivisible.sagan_sundaram_question_2_8) (Realization signature) Unit Unit where
  unitName := `Rossi.SaganDivisible.sagan_sundaram_question_2_8.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.SaganSundaramEL.AllIntervals.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => bottomEdgeLabel a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.SaganSundaramEL.AllIntervals
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "fn", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Partitions.SaganSundaramEL.AllIntervals
