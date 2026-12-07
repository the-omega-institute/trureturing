import LeanInformationAuditInterface.Contract.Registration
import D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528
import Reg.Support.SingleDependentReadout

/-! Registration of the Rule 56528 basin theorem. -/

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528

open _root_.D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter
open scoped Topology
noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
  (fun _ => Blocks)

def actual : Realization signature := realize signature (fun _ _ p => target p) (fun a => nomatch a)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0, 0, 0)) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ p ∈ Set.Icc (0 : ℝ) 1,
    Tendsto (orbit p) atTop (𝓝 (R.readout () () p)) ∧ (0 < p → p < 1 → InteriorBasin p)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hp : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hbad : Tendsto (orbit 0) atTop (𝓝 ((0, 0, 0) : Blocks)) := (h 0 hp).1
  have hgood := (result 0 hp).1
  have he : target 0 = (0, 0, 0) := tendsto_nhds_unique hgood hbad
  have hx := congrArg Prod.fst he
  norm_num [target] at hx

def sourceRegistration : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change target 0 ≠ target 1
    intro h
    have hx := congrArg Prod.fst h
    norm_num [target] at hx

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0} (@result)
      (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528.resultUnit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => target p) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528,
    definition := none,
    coordinates := #[],
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "arg"],
      stateBinder := 0,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Triangle

abbrev signature := Reg.Support.SingleDependentReadout.signature ℝ (fun _ => Blocks) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p b => divisor01 p b) (fun a => nomatch a)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : ℝ}, 0 < p → p < 1 → ∀ b : Blocks,
    b.1 - b.2.1 = p * r p →
    Triangle p (coordinates p b).1 (coordinates p b).2 →
    p * (1 - p)^2 ≤ R.readout () p b ∧ p^2 / (1 + (1 - p)) ≤ divisor11 p b ∧
    eq17 p b = eq19 p b ∧
    (eq19 p b).1 - (eq19 p b).2.1 = p * r p ∧
    Triangle p (coordinates p (eq19 p b)).1 (coordinates p (eq19 p b)).2 ∧
    energy p (coordinates p (eq19 p (eq19 p b))).1
      (coordinates p (eq19 p (eq19 p b))).2 ≤
      (1 - eta p) * energy p (coordinates p b).1 (coordinates p b).2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let p : ℝ := 1 / 2
  have hp : 0 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  have hstart := ((result p ⟨hp.le, hp1.le⟩).2 hp hp1).2.2 0
  have hbad := (h hp hp1 (orbit p 0) hstart.1 hstart.2.1).1
  change p * (1 - p)^2 ≤ -1 at hbad
  norm_num [p] at hbad

def sourceRegistration : Registration arena (type_of% @triangle_step) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@triangle_step, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨0, (0, 0, 0), (1, 1, 0), ?_⟩
    change divisor01 0 (0, 0, 0) ≠ divisor01 0 (1, 1, 0)
    norm_num [divisor01]

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0} (@triangle_step)
      (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528.Triangle.unit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528.Triangle.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p b => divisor01 p b) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528,
    definition := none,
    coordinates := #[0],
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"],
      stateBinder := 3,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Triangle

namespace Endpoints

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => Blocks) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ b => divisor11 0 b) (fun a => nomatch a)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := (∀ n : ℕ, orbit 0 n = (1, 1, 0) ∧ orbit 1 n = (0, 0, 0)) ∧
    EndpointRule 0 (1, 1, 0) ∧ EndpointRule 1 (0, 0, 0) ∧
    R.readout () () (1, 1, 0) = 0 ∧ divisor11 1 (0, 0, 0) = 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact one_ne_zero (h.2.2.2.1 : (1 : ℝ) = 0)

def sourceRegistration : Registration arena (type_of% @endpoint_orbits) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨endpoint_orbits, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0, 0, 0), (1, 1, 0), ?_⟩
    change divisor11 0 (0, 0, 0) ≠ divisor11 0 (1, 1, 0)
    norm_num [divisor11]

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0} (@endpoint_orbits)
      (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528.Endpoints.unit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528.Endpoints.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b => divisor11 0 b) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528,
    definition := none,
    coordinates := #[],
    readouts := #[{
      path := #["arg", "arg", "arg", "fn", "arg", "fn", "arg"],
      stateBinder := 0,
      functionOperand := false,
      stateOperand := some #["arg"],
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Endpoints

end
end Reg.D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528
