import D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin (boxKappa box_kappa_eq_of_small)

noncomputable section

abbrev signature : Signature where
  Params := ℝ
  State _ := ℝ
  Role := Fin 2
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature
    (fun i (ε δ : ℝ) => Nat.casesOn i.val (boxKappa ε δ)
      (fun _ => ((4 + 4 * ε + δ) / (2 * ε) : ℝ)))
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < δ →
    R.readout ⟨0, by decide⟩ ε δ = R.readout ⟨1, by decide⟩ ε δ

def shifted (i : Fin 2) : Realization signature :=
  realize signature
    (fun j ε δ => if j = i then actual.readout j ε δ + 1 else actual.readout j ε δ)
    (fun e => nomatch e)

private theorem readout_at_half (i : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    actual.readout i (1 / 2) δ = (4 + 4 * (1 / 2 : ℝ) + δ) / (2 * (1 / 2)) := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact box_kappa_eq_of_small (by norm_num) le_rfl hδ
  · rfl

private theorem readout_at_one (i : Fin 2) : actual.readout i (1 / 2) 1 = 7 := by
  rw [readout_at_half i (by norm_num)]
  norm_num

private theorem readout_at_two (i : Fin 2) : actual.readout i (1 / 2) 2 = 8 := by
  rw [readout_at_half i (by norm_num)]
  norm_num

private theorem shifted_rejected (i : Fin 2) : ¬ arena.Law (shifted i) := by
  intro law
  have h := law (ε := (1 : ℝ) / 2) (δ := 1) (by norm_num) le_rfl (by norm_num)
  change
    (if (0 : Fin 2) = i then actual.readout 0 (1 / 2) 1 + 1 else actual.readout 0 (1 / 2) 1) =
    (if (1 : Fin 2) = i then actual.readout 1 (1 / 2) 1 + 1 else actual.readout 1 (1 / 2) 1) at h
  rw [readout_at_one 0, readout_at_one 1] at h
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> norm_num at h

def sourceRegistration : Registration arena (type_of% (@box_kappa_eq_of_small)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@box_kappa_eq_of_small, shifted 0, shifted_rejected 0⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨shifted i, ?_, rfl, shifted_rejected i⟩
      intro j hji
      funext ε δ
      simp only [shifted, realize, ite_eq_right hji]
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨1 / 2, 1, 2, ?_⟩
    rw [readout_at_one i, readout_at_two i]
    norm_num

def registration :
    Contract.Registration.{_, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@box_kappa_eq_of_small) (Realization signature) Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin.box_kappa_eq_of_small
    "Reg.D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin/Reg.D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin.arena/[anonymous]")
    "__information_unit"
  realizationName := `Reg.D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      stateOperand := none
      functionOperand := false
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
      stateOperand := none
      functionOperand := false
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[
    { name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

end

end Reg.D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin
