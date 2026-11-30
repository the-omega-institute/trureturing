import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.ContinuedFractionPrefix

/-! The floor of the complete quotient determines the fourth entry of the prefix. -/

noncomputable section

namespace Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.ContinuedFractionPrefix

open _root_.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ x => ⌊x⌋) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (t : ℕ) (_ht : 1 ≤ t) (x : ℝ) (_hx : 1 < x),
    (GenContFract.of (Real.sqrt (mobSq (t : ℝ) x))).h = 0 ∧
      (GenContFract.of (Real.sqrt (mobSq (t : ℝ) x))).s.get? 0 =
        some ⟨1, (t : ℝ)⟩ ∧
      (GenContFract.of (Real.sqrt (mobSq (t : ℝ) x))).s.get? 1 =
        some ⟨1, (2 * t : ℝ)⟩ ∧
      (GenContFract.of (Real.sqrt (mobSq (t : ℝ) x))).s.get? 2 =
        some ⟨1, (R.readout () () x : ℝ)⟩

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law 1 (by decide) 2 (by norm_num)).2.2.2
  have actualEntry := (sqrt_mobSq_prefix 1 (by decide) 2 (by norm_num)).2.2.2
  rw [actualEntry] at h
  have coefficient := congrArg GenContFract.Pair.b (Option.some.inj h)
  norm_num [rejected, realize] at coefficient

def family : Registration arena (type_of% @sqrt_mobSq_prefix) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sqrt_mobSq_prefix, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (2 : ℝ), (3 : ℝ), ?_⟩
    norm_num [actual, realize]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@sqrt_mobSq_prefix) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.sqrt_mobSq_prefix.__information_unit
  realizationName :=
    `Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.ContinuedFractionPrefix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => ⌊x⌋) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.ContinuedFractionPrefix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.ContinuedFractionPrefix
