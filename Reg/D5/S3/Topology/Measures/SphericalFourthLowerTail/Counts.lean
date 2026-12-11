import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthLowerTail
import Reg.Support.SingleDependentReadout

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.Topology.Measures.SphericalFourthStrictTail
open _root_.D5.S3.Topology.Measures.SphericalFourthLowerTail

/-! Source bindings for uniform and axis threshold counts. -/

namespace Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Counts

noncomputable section

open private strictCount from D5.S3.Topology.Measures.SphericalFourthStrictTail

abbrev axisClosedSignature := _root_.Reg.Support.SingleDependentReadout.signature (Σ d : ℕ, Fin d)
  (fun _ => ℝ) (fun _ => ℕ)

private theorem axisClosedDependence : ObservationalDependence axisClosedSignature
    (realize axisClosedSignature (fun _ p t => (counted t (fun j => if j = p.2 then (1 : ℝ) else 0)).card)
      (fun e => nomatch e)) := by
  intro role
  refine ⟨⟨2, 0⟩, 1/4, 2, ?_⟩
  let y : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
  change (counted (1/4) y).card ≠ (counted 2 y).card
  have hzero : (counted 2 y).card = 0 := by
    have hp (j : Fin 2) : ¬ (2 : ℝ) ≤ y j := by
      dsimp [y]
      split <;> norm_num
    simp [counted, hp]
  rw [axis_closed_count (0 : Fin 2) (by norm_num) (by norm_num), hzero]
  decide

abbrev axisStrictSignature := _root_.Reg.Support.SingleDependentReadout.signature (Σ d : ℕ, Fin d)
  (fun _ => ℝ) (fun _ => ℕ)

private theorem axisStrictDependence : ObservationalDependence axisStrictSignature
    (realize axisStrictSignature (fun _ p t => (strictCount t (fun j => if j = p.2 then (1 : ℝ) else 0)).card)
      (fun e => nomatch e)) := by
  intro role
  refine ⟨⟨2, 0⟩, 1/4, 2, ?_⟩
  let y : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
  change (strictCount (1/4) y).card ≠ (strictCount 2 y).card
  have hzero : (strictCount 2 y).card = 0 := by
    have hp (j : Fin 2) : ¬ (2 : ℝ) < y j := by
      dsimp [y]
      split <;> norm_num
    simp [strictCount, hp]
  rw [axis_strict_count (0 : Fin 2) (by norm_num) (by norm_num), hzero]
  decide

abbrev uniformClosedSignature := _root_.Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℝ) (fun _ => ℕ)

private theorem uniformClosedDependence : ObservationalDependence uniformClosedSignature
    (realize uniformClosedSignature (fun _ p t => (counted t (fun _ : Fin p => 1 / (p : ℝ))).card)
      (fun e => nomatch e)) := by
  intro role
  refine ⟨2, 1/4, 2, ?_⟩
  norm_num [realize, counted, Fin.univ_succ]

abbrev uniformStrictSignature := _root_.Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℝ) (fun _ => ℕ)

private theorem uniformStrictDependence : ObservationalDependence uniformStrictSignature
    (realize uniformStrictSignature (fun _ p t => (strictCount t (fun _ : Fin p => 1 / (p : ℝ))).card)
      (fun e => nomatch e)) := by
  intro role
  refine ⟨2, 1/4, 2, ?_⟩
  norm_num [realize, strictCount, Fin.univ_succ]

namespace axis_closed_count

abbrev arena : Arena where
  signature := axisClosedSignature
  Law R := ∀ {d : ℕ} (i : Fin d) {t : ℝ} (_ht : 0 < t) (_ht₁ : t ≤ 1),
    R.readout () ⟨d, i⟩ t = 1

private def rejected : Realization axisClosedSignature :=
  realize axisClosedSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := h (0 : Fin 2) (t := 1/4) (by norm_num) (by norm_num)
  norm_num [rejected, realize] at he

def family : Registration arena (type_of% @axis_closed_count) where
  actual := realize axisClosedSignature (fun _ p t => (counted t (fun j => if j = p.2 then (1 : ℝ) else 0)).card) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@axis_closed_count, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := axisClosedDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@axis_closed_count) (Realization axisClosedSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.axis_closed_count.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Counts.axis_closed_count.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize axisClosedSignature (fun _ p t => (counted t (fun j => if j = p.2 then (1 : ℝ) else 0)).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "fn", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end axis_closed_count

namespace axis_strict_count

abbrev arena : Arena where
  signature := axisStrictSignature
  Law R := ∀ {d : ℕ} (i : Fin d) {t : ℝ} (_ht : 0 ≤ t) (_ht₁ : t < 1),
    R.readout () ⟨d, i⟩ t = 1

private def rejected : Realization axisStrictSignature :=
  realize axisStrictSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := h (0 : Fin 2) (t := 1/4) (by norm_num) (by norm_num)
  norm_num [rejected, realize] at he

def family : Registration arena (type_of% @axis_strict_count) where
  actual := realize axisStrictSignature (fun _ p t => (strictCount t (fun j => if j = p.2 then (1 : ℝ) else 0)).card) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@axis_strict_count, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := axisStrictDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@axis_strict_count) (Realization axisStrictSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.axis_strict_count.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Counts.axis_strict_count.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize axisStrictSignature (fun _ p t => (strictCount t (fun j => if j = p.2 then (1 : ℝ) else 0)).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "fn", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end axis_strict_count

namespace uniform_closed_count

abbrev arena : Arena where
  signature := uniformClosedSignature
  Law R := ∀ {d : ℕ} {t : ℝ} (_h : t ≤ 1 / (d : ℝ)),
    R.readout () d t = d

private def rejected : Realization uniformClosedSignature :=
  realize uniformClosedSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := h (d := 2) (t := 1/4) (by norm_num)
  norm_num [rejected, realize] at he

def family : Registration arena (type_of% @uniform_closed_count) where
  actual := realize uniformClosedSignature (fun _ p t => (counted t (fun _ : Fin p => 1 / (p : ℝ))).card) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@uniform_closed_count, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := uniformClosedDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@uniform_closed_count) (Realization uniformClosedSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.uniform_closed_count.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Counts.uniform_closed_count.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize uniformClosedSignature (fun _ p t => (counted t (fun _ : Fin p => 1 / (p : ℝ))).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "fn", "arg"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end uniform_closed_count

namespace uniform_strict_count

abbrev arena : Arena where
  signature := uniformStrictSignature
  Law R := ∀ {d : ℕ} {t : ℝ},
    R.readout () d t = if t < 1 / (d : ℝ) then d else 0

private def rejected : Realization uniformStrictSignature :=
  realize uniformStrictSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := h (d := 2) (t := 1/4)
  norm_num [rejected, realize] at he

def family : Registration arena (type_of% @uniform_strict_count) where
  actual := realize uniformStrictSignature (fun _ p t => (strictCount t (fun _ : Fin p => 1 / (p : ℝ))).card) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@uniform_strict_count, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := uniformStrictDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@uniform_strict_count) (Realization uniformStrictSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.uniform_strict_count.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Counts.uniform_strict_count.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize uniformStrictSignature (fun _ p t => (strictCount t (fun _ : Fin p => 1 / (p : ℝ))).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "fn", "arg"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end uniform_strict_count

end

end Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Counts
