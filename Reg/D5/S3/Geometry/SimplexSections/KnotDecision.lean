import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.SimplexSections.KnotDecision
import Reg.Support.DependentFamily

/-! The knot-score readout in the exact evaluation law. -/

namespace Reg.D5.S3.Geometry.SimplexSections.KnotDecision

open _root_.D5.S3.Geometry.SimplexSections.KnotDecision
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Set

noncomputable section

abbrev signature : Signature where
  Params := Σ m : ℕ, Fin (m + 4) → ℝ
  State p := Fin (p.1 + 4)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p j => knotScore p.2 (p.1 + 1) j) (fun e => nomatch e)

def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m : ℕ} {c : Fin (m + 4) → ℝ} (_hc : StrictMono c),
    (∀ x, HasDerivAt (profile c (m + 2)) ((↑(m + 2) : ℝ) * profile c (m + 1) x) x) ∧
    (∀ j, profile c (m + 1) (c j) = r.readout () ⟨m, c⟩ j) ∧
    ∃ z ∈ Ioo (c 1) (c (Fin.last (m + 2)).castSucc),
      (∀ x : ℝ, x ≠ z → profile c (m + 2) x < profile c (m + 2) z) ∧
      (∀ x ∈ Ioo (c 0) (c (Fin.last (m + 3))),
        (0 < profile c (m + 1) x ↔ x < z) ∧
        (profile c (m + 1) x = 0 ↔ x = z) ∧
        (profile c (m + 1) x < 0 ↔ z < x)) ∧
      ((∃! i : Fin (m + 4), i ≠ 0 ∧ i ≠ Fin.last (m + 3) ∧ knotScore c (m + 1) i = 0) ∨
        (∃! j : Fin (m + 3), 0 < knotScore c (m + 1) j.castSucc ∧
          knotScore c (m + 1) j.succ < 0))

private def knots (i : Fin 4) : ℝ := i.val

private theorem knots_strictMono : StrictMono knots :=
  fun _ _ h => Nat.cast_lt.mpr h

private theorem first_score_pos : 0 < profile knots 1 (knots 1) := by
  obtain ⟨_, _, z, hz, _, hsign, _⟩ := knot_decision (m := 0) knots_strictMono
  exact (hsign _ ⟨knots_strictMono (by decide), knots_strictMono (by decide)⟩).1.mpr hz.1

private theorem zero_readout_fails : ¬ arena.Law zeroReadout := by
  intro h
  have he : profile knots 1 (knots 1) = 0 := (h (m := 0) knots_strictMono).2.1 1
  exact first_score_pos.ne' he

def evidence : Registration arena (type_of% @knot_decision) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@knot_decision, zeroReadout, zero_readout_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroReadout, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, zero_readout_fails⟩
    · exact fun e => nomatch e
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨0, knots⟩, 0, 1, ?_⟩
    change knotScore knots 1 0 ≠ knotScore knots 1 1
    have h₀ : knotScore knots 1 0 = 0 := by simp [knotScore]
    have h₁ := (knot_decision (m := 0) knots_strictMono).2.1 1
    rw [h₀, ← h₁]
    exact first_score_pos.ne

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@knot_decision) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Geometry.SimplexSections.KnotDecision.knot_decision.__information_unit
  realizationName := `Reg.D5.S3.Geometry.SimplexSections.KnotDecision.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p j => knotScore p.2 (p.1 + 1) j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.SimplexSections.KnotDecision
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Geometry.SimplexSections.KnotDecision
