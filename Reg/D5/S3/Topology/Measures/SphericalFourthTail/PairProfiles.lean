import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthTail
import Reg.Support.SingleDependentReadout

/-! Source registrations for the four simplex profile witnesses. -/

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Topology.Measures.SphericalFourthTail

noncomputable section

namespace PairProfileWitnesses

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  ℕ (fun d => Fin d → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ d y => energy (d := d) y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1, fun _ => 0, fun _ => 1, ?_⟩
  cases role
  change energy (fun _ : Fin 1 => (0 : ℝ)) ≠ energy (fun _ : Fin 1 => (1 : ℝ))
  norm_num [energy]

namespace Lower

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d j : ℕ} {t : ℝ}, j < d → (j : ℝ) * t ≤ 1 → 1 / (d : ℝ) < t →
    ∃ y : Fin d → ℝ, simplex y ∧ R.readout () d y = lowerEnergy d t j ∧
      (counted t y).card = j

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, he, _⟩ :=
    h (d := 2) (j := 1) (t := 1) (by decide) (by norm_num) (by norm_num)
  change (0 : ℝ) = lowerEnergy 2 1 1 at he
  norm_num [lowerEnergy] at he

def family : Registration arena (type_of% @lower_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lower_profile, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@lower_profile) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.lower_profile "__information_unit"
  realizationName :=
    `Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairProfileWitnesses.Lower.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d y => energy (d := d) y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lower

namespace Uniform

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {t : ℝ}, 0 < d → t ≤ 1 / (d : ℝ) →
    ∃ y : Fin d → ℝ, simplex y ∧ R.readout () d y = 1 / (d : ℝ) ∧ (counted t y).card = d

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, he, _⟩ :=
    h (d := 1) (t := 1) (by decide) (by norm_num)
  change (0 : ℝ) = 1 / (1 : ℕ) at he
  norm_num at he

def family : Registration arena (type_of% @uniform_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_profile, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@uniform_profile) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.uniform_profile "__information_unit"
  realizationName :=
    `Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairProfileWitnesses.Uniform.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d y => energy (d := d) y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Uniform

namespace Upper

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d k : ℕ} {t : ℝ}, 1 ≤ k → k ≤ d → (k : ℝ) * t ≤ 1 → 0 < t →
    ∃ y : Fin d → ℝ, simplex y ∧ R.readout () d y = upperEnergy t k ∧
      (counted t y).card = k

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, he, _⟩ :=
    h (d := 1) (k := 1) (t := 1) le_rfl le_rfl (by norm_num) zero_lt_one
  change (0 : ℝ) = upperEnergy 1 1 at he
  norm_num [upperEnergy] at he

def family : Registration arena (type_of% @upper_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@upper_profile, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@upper_profile) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.upper_profile "__information_unit"
  realizationName :=
    `Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairProfileWitnesses.Upper.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d y => energy (d := d) y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Upper

namespace Plateau

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {t : ℝ}, 0 < d → (maxCount d t < d ↔ 1 / (d : ℝ) < t) →
    ∃ y : Fin d → ℝ, simplex y ∧ R.readout () d y = plateauStart d t ∧
      (counted t y).card = maxCount d t

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, he, _⟩ :=
    h (d := 1) (t := 1) (by decide) (maxCount_lt_iff (by decide))
  change (0 : ℝ) = plateauStart 1 1 at he
  norm_num [plateauStart] at he

def family : Registration arena (type_of% @plate_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@plate_profile, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@plate_profile) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.plate_profile "__information_unit"
  realizationName :=
    `Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairProfileWitnesses.Plateau.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d y => energy (d := d) y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Plateau

end PairProfileWitnesses

end

end Reg.D5.S3.Topology.Measures.SphericalFourthTail
