import D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Int.Interval
import Reg.Support.UniverseSingleReadout

/-! Observation of the set of scales of a rule with close scales. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.WallImages
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules

/-- The rule that marks the cells holding `true` in front of a cell holding `false`. -/
def edge (x : ℤ → Bool) (i : ℤ) : Bool := x i && !(x (i + 1))

private theorem edge_true : edge (fun _ => true) = fun _ => false := rfl

private theorem edge_not_const (a : Bool) : edge ≠ fun _ _ => a := fun h => by
  have h1 : edge (fun i => decide (i = 0)) 0 = a := congrFun (congrFun h _) 0
  have h2 : edge (fun _ => false) 0 = a := congrFun (congrFun h _) 0
  exact absurd (h1.trans h2.symm) (by decide)

theorem edge_not_window : ¬ IsWindowRule edge := by
  rintro (⟨a, h⟩ | ⟨m, n, hmn, h | h⟩)
  · exact edge_not_const a h
  · have h1 := congrFun (congrFun h fun _ => true) 0
    rw [edge_true, Finset.sup_const (Finset.nonempty_Icc.2 hmn)] at h1
    exact Bool.false_ne_true h1
  · have h1 := congrFun (congrFun h fun _ => true) 0
    rw [edge_true, Finset.inf_const (Finset.nonempty_Icc.2 hmn)] at h1
    exact Bool.false_ne_true h1

theorem edge_not_complement : ¬ IsComplementShift edge := fun ⟨_, h⟩ =>
  Bool.false_ne_true (congrFun (congrFun h fun _ => false) 0)

namespace Rules

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => (ℤ → Bool) → ℤ → Bool) (fun _ => Submonoid ℕ)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ F => scaleSet F)
    (fun e => nomatch e)

/-- Every rule is given all integers as scales. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {F : (ℤ → Bool) → ℤ → Bool} {r : ℕ} (_ : HasRadius r F)
    (_ : HasClosePairs (T.readout () () F)), IsWindowRule F ∨ IsComplementShift F

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have hr : HasRadius 1 edge :=
    { loc := fun x y i h => by
        rw [edge, edge, h i (by simp) (by simp), h (i + 1) (by push_cast; omega) (by simp)]
      shift := fun p x => funext fun i => by rw [edge, edge, show i + 1 - p = i - p + 1 by ring] }
  exact (law hr fun K B h hh => ⟨K * h + B, trivial, h, hh, trivial, Nat.le_add_left _ _,
    dvd_rfl, Nat.le_add_right _ _⟩).elim edge_not_window edge_not_complement

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (id : (ℤ → Bool) → ℤ → Bool), fun x i => !(x i), fun h => ?_⟩
  have h1 : scaleSet (id : (ℤ → Bool) → ℤ → Bool) = scaleSet fun x i => !(x i) := h
  have h2 : 2 ∈ scaleSet (id : (ℤ → Bool) → ℤ → Bool) :=
    ⟨one_le_two, fun x => by rw [Function.iterate_id]; rfl⟩
  rw [h1] at h2
  exact Bool.false_ne_true (congrFun (h2.2 fun _ => false) 0)

noncomputable def source : Registration arena (type_of% @window_or_complement) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@window_or_complement, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@window_or_complement)
    (Realization signature) Unit Unit where
  unitName := .str ``window_or_complement "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ _ F => scaleSet F)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rules

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules
