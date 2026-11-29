import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.Symmetry.RolleCriticalDefect
import Reg.Support.SingleDependentReadout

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

namespace Tower

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ y => decide (0 ≤ y)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (-1 : ℝ), (1 : ℝ), ?_⟩
  norm_num [actual, realize]

def arena : Arena where
  signature := signature
  Law R := ∀ (m : ℕ) (_hm : 1 ≤ m) (b : ℝ) (_hb : 0 < b),
    let p : ℝ[X] := X ^ (2 * m) - C b
    p.natDegree = 2 * m ∧ p.roots.card = 2 ∧
      ∀ (j : ℕ) (x : ℝ), R.readout () ()
        (((derivative^[j] p).derivative.eval x) ^ 2 -
          (derivative^[j] p).eval x *
            (derivative^[j] p).derivative.derivative.eval x) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hn := (h 1 (by omega) 1 (by norm_num)).2.2 0 0
  change false = true at hn
  cases hn

def family : Registration arena (type_of% @laguerre_tower_unbounded_root_defect) where
  actual := actual
  bridge := by simp only [arena, actual, realize, decide_eq_true_eq]
  variation := ⟨by
    intro m hm b hb
    simpa only [actual, realize, decide_eq_true_eq] using
      laguerre_tower_unbounded_root_defect m hm b hb,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@laguerre_tower_unbounded_root_defect) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.Symmetry.RolleCriticalDefect.Tower.unit
  realizationName := `Reg.D5.S3.Zeros.Symmetry.RolleCriticalDefect.Tower.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => decide (0 ≤ y)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tower

end Reg.D5.S3.Zeros.Symmetry.RolleCriticalDefect
