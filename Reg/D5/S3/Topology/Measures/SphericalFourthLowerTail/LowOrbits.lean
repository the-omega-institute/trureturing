import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthLowerTail
import Reg.Support.SingleDependentReadout

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.Topology.Measures.SphericalFourthStrictTail
open _root_.D5.S3.Topology.Measures.SphericalFourthLowerTail

/-! Source bindings for below-mean and mean-threshold orbit witnesses. -/

namespace Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits

noncomputable section

abbrev tailSignature := _root_.Reg.Support.SingleDependentReadout.signature
  (Σ d : ℕ, Σ _ : Fin d, ℝ) (fun p => Measure (Fin p.1 → ℝ)) (fun _ => ℝ)

abbrev fixedTailSignature := _root_.Reg.Support.SingleDependentReadout.signature
  (Σ d : ℕ, Fin d) (fun p => Measure (Fin p.1 → ℝ)) (fun _ => ℝ)

theorem constantOrbitValue {d : ℕ} {i : Fin d} {c p : ℝ}
    (h : OrbitWitness i (fun _ => 2) c p) : (2 : ℝ) = p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, he⟩ := h
  exact he

private theorem strictDirac {t : ℝ} (ht : t < 1) :
    strictTail (Measure.dirac (fun _ : Fin 2 => (1 : ℝ))) 0 t = 1 := by
  unfold strictTail
  rw [Measure.dirac_apply_of_mem (by simpa using ht)]
  simp

private theorem closedDirac {t : ℝ} (ht : t ≤ 1) :
    tail (Measure.dirac (fun _ : Fin 2 => (1 : ℝ))) 0 t = 1 := by
  unfold tail
  rw [Measure.dirac_apply_of_mem (by simpa using ht)]
  simp

theorem strictDependence : ObservationalDependence tailSignature
    (realize tailSignature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e)) := by
  intro role
  refine ⟨⟨2, 0, 1 / 2⟩, 0, Measure.dirac (fun _ => 1), ?_⟩
  change strictTail 0 (0 : Fin 2) (1 / 2) ≠
    strictTail (Measure.dirac (fun _ => 1)) 0 (1 / 2)
  rw [strictDirac (by norm_num)]
  norm_num [strictTail]

theorem closedDependence : ObservationalDependence tailSignature
    (realize tailSignature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e)) := by
  intro role
  refine ⟨⟨2, 0, 1⟩, 0, Measure.dirac (fun _ => 1), ?_⟩
  change tail 0 (0 : Fin 2) (1) ≠
    tail (Measure.dirac (fun _ => 1)) 0 (1)
  rw [closedDirac le_rfl]
  norm_num [tail]

theorem meanStrictDependence : ObservationalDependence fixedTailSignature
    (realize fixedTailSignature (fun _ p μ => strictTail μ p.2 (1 / (p.1 : ℝ)))
      (fun e => nomatch e)) := by
  intro role
  refine ⟨⟨2, 0⟩, 0, Measure.dirac (fun _ => 1), ?_⟩
  change strictTail 0 (0 : Fin 2) (1 / (2 : ℝ)) ≠
    strictTail (Measure.dirac (fun _ => 1)) 0 (1 / (2 : ℝ))
  rw [strictDirac (by norm_num)]
  norm_num [strictTail]

theorem meanClosedDependence : ObservationalDependence fixedTailSignature
    (realize fixedTailSignature (fun _ p μ => tail μ p.2 (1 / (p.1 : ℝ)))
      (fun e => nomatch e)) := by
  intro role
  refine ⟨⟨2, 0⟩, 0, Measure.dirac (fun _ => 1), ?_⟩
  change tail 0 (0 : Fin 2) (1 / (2 : ℝ)) ≠
    tail (Measure.dirac (fun _ => 1)) 0 (1 / (2 : ℝ))
  rw [closedDirac (by norm_num)]
  norm_num [tail]

theorem terminalDependence : ObservationalDependence fixedTailSignature
    (realize fixedTailSignature (fun _ p μ => tail μ p.2 1) (fun e => nomatch e)) := by
  intro role
  refine ⟨⟨2, 0⟩, 0, Measure.dirac (fun _ => 1), ?_⟩
  change tail 0 (0 : Fin 2) (1) ≠
    tail (Measure.dirac (fun _ => 1)) 0 (1)
  rw [closedDirac le_rfl]
  norm_num [tail]

namespace low_adjacent_strict_orbits

abbrev arena : Arena where
  signature := tailSignature
  Law R := ∀ {d j : ℕ} (i : Fin d) {t c : ℝ} (_ht : 0 ≤ t)
    (_hdt : (d : ℝ) * t < 1) (_hj : j + 1 < d)
    (_hc : c ∈ Icc (lowerEnergy d t j) (lowerEnergy d t (j + 1))),
        OrbitWitness i (fun μ => R.readout () ⟨d, i, t⟩ μ) c
      (((d : ℝ) - j - (c - lowerEnergy d t j) /
        (lowerEnergy d t (j + 1) - lowerEnergy d t j)) / (d : ℝ))

private def rejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue (h (d := 3) (j := 0) (0 : Fin 3) (t := 1/4) (c := 1/3)
    (by norm_num) (by norm_num) (by decide) (by norm_num [lowerEnergy]))
  norm_num [lowerEnergy, upperEnergy] at he

def family : Registration arena (type_of% @low_adjacent_strict_orbits) where
  actual := realize tailSignature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@low_adjacent_strict_orbits, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := strictDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@low_adjacent_strict_orbits) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.low_adjacent_strict_orbits.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits.low_adjacent_strict_orbits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tailSignature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn", "arg",
        "body"]
        stateBinder := 9
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end low_adjacent_strict_orbits

namespace low_adjacent_closed_orbits

abbrev arena : Arena where
  signature := tailSignature
  Law R := ∀ {d j : ℕ} (i : Fin d) {t c : ℝ} (_ht : 0 < t)
    (_hdt : (d : ℝ) * t < 1) (_hj : j + 1 < d)
    (_hc : c ∈ Ioc (lowerEnergy d t j) (lowerEnergy d t (j + 1))) {ε : ℝ} (_hε : 0 < ε),
        ∃ p, OrbitWitness i (fun μ => R.readout () ⟨d, i, t⟩ μ) c p ∧
      p < ((d : ℝ) - j - (c - lowerEnergy d t j) /
        (lowerEnergy d t (j + 1) - lowerEnergy d t j)) / (d : ℝ) + ε

private def rejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨p, hp, hb⟩ := h (d := 3) (j := 1) (0 : Fin 3) (t := 1/4) (c := 3/8)
    (by norm_num) (by norm_num) (by decide) (by norm_num [lowerEnergy]) (ε := 1/4) (by norm_num)
  have he := constantOrbitValue hp
  subst p
  norm_num [upperEnergy, lowerEnergy] at hb

def family : Registration arena (type_of% @low_adjacent_closed_orbits) where
  actual := realize tailSignature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@low_adjacent_closed_orbits, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := closedDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@low_adjacent_closed_orbits) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.low_adjacent_closed_orbits.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits.low_adjacent_closed_orbits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tailSignature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "fn", "arg", "fn", "fn", "arg", "body"]
        stateBinder := 12
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end low_adjacent_closed_orbits

namespace low_final_strict_orbits

abbrev arena : Arena where
  signature := tailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) {t c : ℝ} (_ht : 0 ≤ t)
    (_hdt : (d : ℝ) * t < 1) (_hc : c ∈ Icc (lowerEnergy d t (d - 1)) 1),
        OrbitWitness i (fun μ => R.readout () ⟨d, i, t⟩ μ) c (1 / (d : ℝ))

private def rejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue (h (0 : Fin 2) (t := 1/4) (c := 1)
    (by norm_num) (by norm_num) (by norm_num [lowerEnergy]))
  norm_num [lowerEnergy, upperEnergy] at he

def family : Registration arena (type_of% @low_final_strict_orbits) where
  actual := realize tailSignature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@low_final_strict_orbits, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := strictDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@low_final_strict_orbits) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.low_final_strict_orbits.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits.low_final_strict_orbits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tailSignature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn", "arg", "body"]
        stateBinder := 7
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end low_final_strict_orbits

namespace low_final_closed_orbits

abbrev arena : Arena where
  signature := tailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) {t c : ℝ} (_ht : 0 < t)
    (_ht₁ : t ≤ 1) (_hdt : (d : ℝ) * t ≤ 1)
    (_h : (d : ℝ) * t < 1 ∨ 1 < d)
    (_hc : c ∈ Ioc (lowerEnergy d t (d - 1)) 1),
        OrbitWitness i (fun μ => R.readout () ⟨d, i, t⟩ μ) c (1 / (d : ℝ))

private def rejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue (h (0 : Fin 2) (t := 1/4) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (Or.inl (by norm_num)) (by norm_num [lowerEnergy]))
  norm_num [lowerEnergy, upperEnergy] at he

def family : Registration arena (type_of% @low_final_closed_orbits) where
  actual := realize tailSignature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@low_final_closed_orbits, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := closedDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@low_final_closed_orbits) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.low_final_closed_orbits.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits.low_final_closed_orbits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tailSignature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn", "arg",
        "body"]
        stateBinder := 9
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end low_final_closed_orbits

namespace mean_strict_orbits

abbrev arena : Arena where
  signature := fixedTailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) (_hd : 1 < d) {c : ℝ}
    (_hc : c ∈ Icc (1 / (d : ℝ)) 1),
        OrbitWitness i (fun μ => R.readout () ⟨d, i⟩ μ) c
      (((c - 1 / (d : ℝ)) / (1 - 1 / (d : ℝ))) / (d : ℝ))

private def rejected : Realization fixedTailSignature :=
  realize fixedTailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue (h (0 : Fin 2) (by decide) (c := 1) (by norm_num))
  norm_num [lowerEnergy, upperEnergy] at he

def family : Registration arena (type_of% @mean_strict_orbits) where
  actual := realize fixedTailSignature (fun _ p μ => strictTail μ p.2 (1 / (p.1 : ℝ))) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@mean_strict_orbits, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := meanStrictDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mean_strict_orbits) (Realization fixedTailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.mean_strict_orbits.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits.mean_strict_orbits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fixedTailSignature (fun _ p μ => strictTail μ p.2 (1 / (p.1 : ℝ))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "fn", "fn", "arg", "body"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end mean_strict_orbits

namespace mean_closed_orbits

abbrev arena : Arena where
  signature := fixedTailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) (_hd : 1 < d) {c : ℝ}
    (_hc : c ∈ Ioc (1 / (d : ℝ)) 1),
        OrbitWitness i (fun μ => R.readout () ⟨d, i⟩ μ) c (1 / (d : ℝ))

private def rejected : Realization fixedTailSignature :=
  realize fixedTailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue (h (0 : Fin 2) (by decide) (c := 1) (by norm_num))
  norm_num [lowerEnergy, upperEnergy] at he

def family : Registration arena (type_of% @mean_closed_orbits) where
  actual := realize fixedTailSignature (fun _ p μ => tail μ p.2 (1 / (p.1 : ℝ))) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@mean_closed_orbits, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := meanClosedDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mean_closed_orbits) (Realization fixedTailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.mean_closed_orbits.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits.mean_closed_orbits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fixedTailSignature (fun _ p μ => tail μ p.2 (1 / (p.1 : ℝ))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "fn", "fn", "arg", "body"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end mean_closed_orbits

namespace uniform_closed_orbit

abbrev arena : Arena where
  signature := tailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) {t : ℝ} (_ht : t ≤ 1 / (d : ℝ)),
        OrbitWitness i (fun μ => R.readout () ⟨d, i, t⟩ μ) (1 / (d : ℝ)) 1

private def rejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue (h (0 : Fin 2) (t := 1/2) (by norm_num))
  norm_num [lowerEnergy, upperEnergy] at he

def family : Registration arena (type_of% @uniform_closed_orbit) where
  actual := realize tailSignature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@uniform_closed_orbit, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := closedDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@uniform_closed_orbit) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.uniform_closed_orbit.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits.uniform_closed_orbit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tailSignature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[
      { path := #["body", "body", "body", "body", "fn", "fn", "arg", "body"]
        stateBinder := 4
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end uniform_closed_orbit

namespace uniform_strict_orbit

abbrev arena : Arena where
  signature := tailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) (t : ℝ),
        OrbitWitness i (fun μ => R.readout () ⟨d, i, t⟩ μ) (1 / (d : ℝ))
      (if t < 1 / (d : ℝ) then 1 else 0)

private def rejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue (h (0 : Fin 2) (1/2))
  norm_num [lowerEnergy, upperEnergy] at he

def family : Registration arena (type_of% @uniform_strict_orbit) where
  actual := realize tailSignature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@uniform_strict_orbit, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := strictDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@uniform_strict_orbit) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.uniform_strict_orbit.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits.uniform_strict_orbit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tailSignature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[
      { path := #["body", "body", "body", "fn", "fn", "arg", "body"]
        stateBinder := 3
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end uniform_strict_orbit

end

end Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits
