import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Gauge.ConstantSU2Plaquette
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Gauge.ConstantSU2Plaquette

open _root_.D5.S3.Quantum.Gauge.ConstantSU2Plaquette
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Dynamics.TwoPulseOrder (IsUnitPure)
open LeanInformationAudit

noncomputable section

private def zeroReadings : Readings := ⟨0, 0, 0⟩
private def perpendicularReadings : Readings := ⟨1, 1 / 2, 1 / 2⟩
private def smallerReadings : Readings := ⟨1 / 2, 1 / 4, 1 / 4⟩
private def interiorReadings : Readings := ⟨3 / 4, 1 / 4, 1 / 4⟩

private theorem interior_feasible : InteriorShortImage interiorReadings := by
  norm_num [interiorReadings, InteriorShortImage, Readings.cosFirst,
    Readings.cosSecond, fullFactor]

private theorem perpendicular_feasible : PositiveShortImage perpendicularReadings := by
  norm_num [perpendicularReadings, PositiveShortImage, PositiveImage, Readings.cosFirst,
    Readings.cosSecond, fullFactor]

private theorem smaller_feasible : PositiveShortImage smallerReadings := by
  norm_num [smallerReadings, PositiveShortImage, PositiveImage, Readings.cosFirst,
    Readings.cosSecond, fullFactor]

private theorem readings_ne_zero : perpendicularReadings ≠ zeroReadings := by
  intro h
  have hh := congrArg Readings.full h
  norm_num [perpendicularReadings, zeroReadings] at hh

private def zeroEdges : Edges := ⟨⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, 0, 0⟩

private theorem zero_short : zeroEdges.Short := by
  have hu : IsUnitPure (⟨0, 1, 0, 0⟩ : Quaternion ℝ) :=
    ⟨rfl, by norm_num [Quaternion.normSq_def']⟩
  exact ⟨⟨hu, hu⟩, le_rfl, by change 0 ≤ Real.pi / 2; positivity,
    le_rfl, by change 0 ≤ Real.pi / 2; positivity⟩

abbrev measurementSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Edges) (fun _ => Readings)

def measurement : Realization measurementSignature :=
  realize measurementSignature (fun _ _ => measure) (fun e => nomatch e)

def zeroMeasurement : Realization measurementSignature :=
  realize measurementSignature (fun _ _ _ => zeroReadings) (fun e => nomatch e)

def fixedMeasurement : Realization measurementSignature :=
  realize measurementSignature (fun _ _ _ => perpendicularReadings) (fun e => nomatch e)

private theorem measurement_depends : ObservationalDependence measurementSignature measurement := by
  intro i
  cases i
  obtain ⟨e, _, h, _, _⟩ := (positive_image perpendicularReadings).1 perpendicular_feasible.1
  refine ⟨(), e, zeroEdges, ?_⟩
  change measure e ≠ measure zeroEdges
  rw [h, (blind_iff zeroEdges zero_short).2 (Or.inl rfl)]
  exact readings_ne_zero

namespace Inverse

abbrev arena : Arena where
  signature := measurementSignature
  Law m := ∀ e : Edges, e.Positive →
    recover (m.readout () () e) = (Real.cos e.a, Real.cos e.b, e.kappa)

private theorem rejected_law : ¬ arena.Law zeroMeasurement := by
  intro h
  obtain ⟨e, he, hme, _, _⟩ := (positive_image perpendicularReadings).1 perpendicular_feasible.1
  have hzero : recover zeroReadings = (Real.cos e.a, Real.cos e.b, e.kappa) := h e he
  have hactual := inverse_readings e he
  rw [hme, ← hzero] at hactual
  have hh := congrArg Prod.fst hactual
  norm_num [recover, Readings.cosFirst, perpendicularReadings, zeroReadings] at hh

def family : Registration arena (type_of% (@inverse_readings)) where
  actual := measurement
  bridge := Iff.rfl
  variation := ⟨inverse_readings, zeroMeasurement, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law measurement
    zeroMeasurement rejected_law
  dependence := measurement_depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_readings) (Realization measurementSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette.inverse_readings.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.ConstantSU2Plaquette.Inverse.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize measurementSignature (fun _ _ => measure) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Inverse

namespace PositiveRange

abbrev arena : Arena where
  signature := measurementSignature
  Law m := ∀ r : Readings, PositiveImage r ↔ ∃ e : Edges, e.Positive ∧
    m.readout () () e = r ∧ e.a = Real.arccos r.cosFirst ∧ e.b = Real.arccos r.cosSecond

private theorem rejected_law : ¬ arena.Law zeroMeasurement := by
  intro h
  obtain ⟨e, _, he, _, _⟩ := (h perpendicularReadings).1 perpendicular_feasible.1
  exact readings_ne_zero he.symm

def family : Registration arena (type_of% (@positive_image)) where
  actual := measurement
  bridge := Iff.rfl
  variation := ⟨positive_image, zeroMeasurement, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law measurement
    zeroMeasurement rejected_law
  dependence := measurement_depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_image) (Realization measurementSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette.positive_image.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.ConstantSU2Plaquette.PositiveRange.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize measurementSignature (fun _ _ => measure) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PositiveRange

namespace Blind

abbrev arena : Arena where
  signature := measurementSignature
  Law m := ∀ e : Edges, e.Short → (m.readout () () e = ⟨0, 0, 0⟩ ↔
    e.a = 0 ∨ e.b = 0 ∨ e.kappa = 0)

private theorem rejected_law : ¬ arena.Law fixedMeasurement := by
  intro h
  exact readings_ne_zero ((h zeroEdges zero_short).2 (Or.inl rfl))

def family : Registration arena (type_of% (@blind_iff)) where
  actual := measurement
  bridge := Iff.rfl
  variation := ⟨blind_iff, fixedMeasurement, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law measurement
    fixedMeasurement rejected_law
  dependence := measurement_depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@blind_iff) (Realization measurementSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette.blind_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.ConstantSU2Plaquette.Blind.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize measurementSignature (fun _ _ => measure) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Blind

namespace ShortRange

abbrev arena : Arena where
  signature := measurementSignature
  Law m := ∀ r : Readings, (r = ⟨0, 0, 0⟩ ∨ PositiveShortImage r) ↔
    ∃ e : Edges, e.Short ∧ m.readout () () e = r

private theorem rejected_law : ¬ arena.Law zeroMeasurement := by
  intro h
  obtain ⟨e, _, he⟩ := (h perpendicularReadings).1 (Or.inr perpendicular_feasible)
  exact readings_ne_zero he.symm

def family : Registration arena (type_of% (@short_image)) where
  actual := measurement
  bridge := Iff.rfl
  variation := ⟨short_image, zeroMeasurement, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law measurement
    zeroMeasurement rejected_law
  dependence := measurement_depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@short_image) (Realization measurementSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette.short_image.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.ConstantSU2Plaquette.ShortRange.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize measurementSignature (fun _ _ => measure) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ShortRange

namespace Omission

abbrev arena : Arena where
  signature := measurementSignature
  Law m := ShortOmissionFibers (m.readout () ())

private theorem rejected_law : ¬ arena.Law zeroMeasurement := by
  intro h
  obtain ⟨δ, hδ, hall⟩ := h interiorReadings interior_feasible
  obtain ⟨⟨e, _, he⟩, _⟩ := (hall 0 (by simpa using hδ)).1
  have hfull := congrArg Readings.full he
  change 0 = interiorReadings.full + 0 at hfull
  norm_num [interiorReadings] at hfull

def family : Registration arena (type_of% (@omission_fibers)) where
  actual := measurement
  bridge := Iff.rfl
  variation := ⟨omission_fibers, zeroMeasurement, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law measurement
    zeroMeasurement rejected_law
  dependence := measurement_depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@omission_fibers) (Realization measurementSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette.omission_fibers.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.ConstantSU2Plaquette.Omission.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize measurementSignature (fun _ _ => measure) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Omission

abbrev inverseSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Readings) (fun _ => ℝ × ℝ × ℝ)

def inverse : Realization inverseSignature :=
  realize inverseSignature (fun _ _ => recover) (fun e => nomatch e)

def amplifiedFull : Realization inverseSignature :=
  realize inverseSignature (fun _ _ r => (100 * r.full, 0, 0)) (fun e => nomatch e)

private theorem inverse_depends : ObservationalDependence inverseSignature inverse := by
  intro i
  cases i
  refine ⟨(), perpendicularReadings, smallerReadings, ?_⟩
  change recover perpendicularReadings ≠ recover smallerReadings
  intro h
  have hh := congrArg (fun t => t.2.2) h
  norm_num [recover, Readings.cosFirst, Readings.cosSecond, fullFactor,
    perpendicularReadings, smallerReadings] at hh

namespace Stability

abbrev arena : Arena where
  signature := inverseSignature
  Law m := StableOnShort (m.readout () ())

private theorem rejected_law : ¬ arena.Law amplifiedFull := by
  intro h
  have hh := (h perpendicularReadings smallerReadings perpendicular_feasible smaller_feasible
    1 (by norm_num) (by norm_num [perpendicularReadings, smallerReadings])).1
  change |100 * perpendicularReadings.full - 100 * smallerReadings.full| ≤ _ at hh
  norm_num [perpendicularReadings, smallerReadings, Readings.error] at hh

def family : Registration arena (type_of% (@inverse_stable)) where
  actual := inverse
  bridge := Iff.rfl
  variation := ⟨inverse_stable, amplifiedFull, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law inverse
    amplifiedFull rejected_law
  dependence := inverse_depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_stable) (Realization inverseSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette.inverse_stable.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.ConstantSU2Plaquette.Stability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize inverseSignature (fun _ _ => recover) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.ConstantSU2Plaquette
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Stability

end

end Reg.D5.S3.Quantum.Gauge.ConstantSU2Plaquette
