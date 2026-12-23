import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.CharacterSums.WanDegreeCounts
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Rat.Cast.CharZero

/-! The terminal count uses the number of polynomial lifts per balanced trace word. -/

open LeanInformationAudit
open _root_.D5.S3.CharacterSums.TraceEvaluationCode
open _root_.D5.S3.CharacterSums.WanDegreeCounts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators Polynomial

namespace Reg.D5.S3.CharacterSums.WanDegreeCounts

universe u v

private abbrev signature : Signature where
  Params := Σ F : Type u, Fintype F
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ a n => n ^ @Fintype.card a.1 a.2) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

section

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [CharP F p]

local instance : Algebra (ZMod p) F := ZMod.algebra F p

private noncomputable abbrev arena : Arena where
  signature := signature.{u}
  Law V := ∀ {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Fintype F] [CharP F p]
    {E : Type v} [Field E] [CharZero E] (ψ : AddChar (ZMod p) E) (_hψ : ψ ≠ 1),
    let S (f : F[X]) := ∑ x : F, ψ (Algebra.trace (ZMod p) F (f.eval x))
    let U := cumulativeFormula p F (ψ 1)
    (∀ r : ℕ, (Nat.card {f : F[X] // f.degree ≤ (r : WithBot ℕ) ∧ S f = 0} : E) = U r) ∧
    (Nat.card {f : F[X] // f.degree = 0 ∧ S f = 0} = 0 ∧ U 0 = 0) ∧
    (∀ r : ℕ, (Nat.card {f : F[X] // f.degree = ((r + 1 : ℕ) : WithBot ℕ) ∧
      S f = 0} : E) = U (r + 1) - U r) ∧
    U (last F) = ((
      V.readout () ⟨F, inferInstance⟩ (Fintype.card F / p) *
        Nat.multinomial Finset.univ (fun _ : ZMod p => Fintype.card F / p) : ℕ) : E)

end

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro he
  let F := ULift.{u} (ZMod 2)
  let E := ULift.{v} ℚ
  let : CharZero E := ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h)⟩
  let hroot : (-1 : E) ^ 2 = 1 := by norm_num
  let ψ := AddChar.zmodChar 2 hroot
  have hψ : ψ ≠ 1 := by
    apply (AddChar.zmod_char_ne_one_iff 2 ψ).2
    change AddChar.zmodChar 2 hroot (1 : ZMod 2) ≠ 1
    have hval : AddChar.zmodChar 2 hroot (1 : ZMod 2) = -1 := by
      simpa only [Nat.cast_one, pow_one] using (AddChar.zmodChar_apply' hroot 1)
    rw [hval]
    norm_num
  have hzero : cumulativeFormula 2 F (ψ 1) (last F) = 0 := by
    simpa [erased, realize, Nat.zero_mul] using (he (F := F) ψ hψ).2.2.2
  have h := (problem_5_2 (F := F) ψ hψ).2.2.2
  rw [hzero] at h
  have hcard : Fintype.card F = 2 := by
    exact (Fintype.card_ulift (ZMod 2)).trans (ZMod.card 2)
  have hpos : 0 < (Fintype.card F / 2) ^ Fintype.card F *
      Nat.multinomial Finset.univ (fun _ : ZMod 2 => Fintype.card F / 2) := by
    rw [hcard]
    exact Nat.mul_pos (by decide) (Nat.multinomial_pos _ _)
  exact (Nat.cast_ne_zero.mpr hpos.ne') h.symm

noncomputable def terminalLiftEvidence :
    Registration arena.{u,v} (type_of% @problem_5_2.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_5_2, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨ULift.{u} (ZMod 2), inferInstance⟩, 1, 2, ?_⟩
    change (1 : ℕ) ^ Fintype.card (ULift.{u} (ZMod 2)) ≠
      2 ^ Fintype.card (ULift.{u} (ZMod 2))
    rw [Fintype.card_ulift, ZMod.card]
    decide

noncomputable def problem52Audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@problem_5_2.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := .str `D5.S3.CharacterSums.WanDegreeCounts.problem_5_2 "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.WanDegreeCounts.terminalLiftEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨terminalLiftEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a n => n ^ @Fintype.card a.1 a.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.WanDegreeCounts
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.CharacterSums.WanDegreeCounts
