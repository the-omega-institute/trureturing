import D5.S3.HilbertOperators.FiniteDilationRank
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Source registration for the excitation-space rank bound. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.HilbertOperators.FiniteDilationRank
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.HilbertOperators.FiniteDilationRank

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun d => Matrix (Fin d) (Fin d) ℂ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ K => (1 - K.conjTranspose * K).rank) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def budgetLaw (R : Realization signature) : Prop :=
  ∀ (m d n : ℕ) (K : Matrix (Fin d) (Fin d) ℂ)
    (V : Fin (m + 1) → Matrix (Fin n) (Fin d) ℂ),
    (∀ i j, i ≤ j → (V i).conjTranspose * V j = K ^ (j.val - i.val)) →
    d + m * R.readout () d K ≤ n

private abbrev arena : Arena := ⟨signature, budgetLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let V : Fin (1 + 1) → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1
  have h : ∀ i j, i ≤ j → (V i).conjTranspose * V j =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ (j.val - i.val) := by
    intro i j hij
    simp [V]
  have bad := law 1 1 1 1 V h
  change 1 + 1 * 1 ≤ 1 at bad
  norm_num at bad

def source : Registration arena (type_of% radiation_record_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨radiation_record_budget, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨1, 0, 1, ?_⟩
    change (1 - (0 : Matrix (Fin 1) (Fin 1) ℂ).conjTranspose * 0).rank ≠
      (1 - (1 : Matrix (Fin 1) (Fin 1) ℂ).conjTranspose * 1).rank
    simp [Matrix.rank_one, Matrix.rank_zero]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    radiation_record_budget (Realization signature) Unit Unit where
  unitName := `D5.S3.HilbertOperators.FiniteDilationRank.radiation_record_budget.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.FiniteDilationRank.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ K => (1 - K.conjTranspose * K).rank)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.FiniteDilationRank
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.HilbertOperators.FiniteDilationRank
