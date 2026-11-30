module

public import LeanInformationAuditInterface.Contract.Registration
public import D5.S3.Zeros.Symmetry.RolleCriticalDefect
public import Reg.Support.SingleDependentReadout

public section

/-! Exact count readouts for the multiplicity-resolved Rolle identity. -/

noncomputable section
open scoped Classical BigOperators
open Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Zeros.Symmetry.RolleCriticalDefect
open LeanInformationAudit

namespace Reg.D5.S3.Zeros.Symmetry.RolleCriticalDefect

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℕ × ℕ) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ y => decide (y.1 = y.2)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0, 0), (0, 1), ?_⟩
  norm_num [actual, realize]

def arena : Arena where
  signature := signature
  Law R := ∀ (p : ℝ[X]) (_hp : p.derivative ≠ 0),
    R.readout () ()
      (p.roots.card + ∑ r ∈ p.derivative.roots.toFinset, criticalDefect p r,
        p.derivative.roots.card + 1) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hn := h X (by simp)
  change false = true at hn
  cases hn

def family : Registration arena (type_of% @roots_card_add_critical_defect) where
  actual := actual
  bridge := by simp only [arena, actual, realize, decide_eq_true_eq]
  variation := ⟨by
    intro p hp
    exact decide_eq_true (roots_card_add_critical_defect p hp),
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@roots_card_add_critical_defect) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.Symmetry.RolleCriticalDefect.unit
  realizationName := `Reg.D5.S3.Zeros.Symmetry.RolleCriticalDefect.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => decide (y.1 = y.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace SplitCriterion

def arena : Arena where
  signature := signature
  Law R := ∀ (p : ℝ[X]),
    (∀ j : ℕ, j + 2 ≤ p.natDegree →
      ∀ x : ℝ, 0 ≤ (firstLaguerre (derivative^[j] p)).eval x) →
    (∀ j : ℕ, j + 4 ≤ p.natDegree →
      ∀ x : ℝ, 0 ≤ (secondLaguerreNumerator (derivative^[j] p)).eval x) →
    R.readout () () (p.roots.card, p.natDegree) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hn := h 0 (by intro j hj; simp only [natDegree_zero] at hj; omega)
    (by intro j hj; simp only [natDegree_zero] at hj; omega)
  change false = true at hn
  cases hn

def family : Registration arena (type_of% @splits_of_two_laguerre_tower) where
  actual := actual
  bridge := by
    simp only [arena, actual, realize, decide_eq_true_eq, splits_iff_card_roots]
  variation := ⟨by
    intro p hA hB
    exact decide_eq_true (splits_iff_card_roots.mp (splits_of_two_laguerre_tower p hA hB)),
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@splits_of_two_laguerre_tower) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.Symmetry.RolleCriticalDefect.SplitCriterion.unit
  realizationName := `Reg.D5.S3.Zeros.Symmetry.RolleCriticalDefect.SplitCriterion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => decide (y.1 = y.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end SplitCriterion

end Reg.D5.S3.Zeros.Symmetry.RolleCriticalDefect
