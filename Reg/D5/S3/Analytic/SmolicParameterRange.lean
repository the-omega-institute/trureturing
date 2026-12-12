import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.SmolicParameterRange
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Analytic.SmolicParameterRange

open Real Set _root_.D5.S3.Analytic.SmolicParameterRange
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

@[reducible] def signature : Signature where
  Params := Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def emptyAnchor (e : Empty) (_ : Σ _ : ℝ, ℝ) : ℝ := nomatch e

def actual : Realization signature :=
  realize signature (fun _ pq x => eta pq.1 pq.2 x) emptyAnchor

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) emptyAnchor

/-- Observe the value in the zero-set equivalence, with the nonnegativity
conclusion and every original binder retained. -/
@[reducible] def arena : Arena where
  signature := signature
  Law O := ∀ {p q x : ℝ}, p ∈ Icc (3 / 4 : ℝ) (3 / 2) → q ∈ Icc (0 : ℝ) (1 / 4) →
    0 ≤ x → 0 ≤ eta p q x ∧ (O.readout () ⟨p, q⟩ x = 0 ↔ x = 0 ∨ x = π)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (p := 1) (q := 0) (x := 2 * π) (by norm_num) (by norm_num) (by positivity)
  rcases he.2.mp rfl with h0 | hπ <;> linarith [pi_pos]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 0⟩, 0, 2 * π, ?_⟩
  change eta 1 0 0 ≠ eta 1 0 (2 * π)
  have h0 : eta 1 0 0 = 0 := (nonneg_and_zero_iff (by norm_num) (by norm_num) le_rfl).2.mpr
    (Or.inl rfl)
  have h1 := (nonneg_and_zero_iff (p := 1) (q := 0) (x := 2 * π)
    (by norm_num) (by norm_num) (by positivity)).2
  rw [h0]
  intro he
  rcases h1.mp he.symm with h | h <;> linarith [pi_pos]

def sourceRegistration : Registration arena (type_of% (@nonneg_and_zero_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nonneg_and_zero_iff, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact False.elim (h (Subsingleton.elim _ _))
    · intro i
      exact nomatch i
  dependence := dependence

def registration_1 : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@nonneg_and_zero_iff)
    (type_of% (realize signature (fun _ pq x => eta pq.1 pq.2 x) emptyAnchor)) Unit Unit := {
  unitName := `Reg.D5.S3.Analytic.SmolicParameterRange.nonneg_and_zero_iff,
  realizationName := `Reg.D5.S3.Analytic.SmolicParameterRange.sourceRegistration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨sourceRegistration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ pq x => eta pq.1 pq.2 x) emptyAnchor),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S3.Analytic.SmolicParameterRange,
    definition := none,
    coordinates := #[0, 1],
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg"],
      stateBinder := 2, functionOperand := false, stateOperand := none,
      booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }] }

#check _root_.Reg.Support.DependentFamily.enrollment_1
#print axioms registration_1

end
end Reg.D5.S3.Analytic.SmolicParameterRange
