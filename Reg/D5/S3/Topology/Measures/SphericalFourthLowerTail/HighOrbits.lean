import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthLowerTail
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.Topology.Measures.SphericalFourthStrictTail
open _root_.D5.S3.Topology.Measures.SphericalFourthLowerTail

/-! Source bindings for above-mean, axis and terminal orbit witnesses. -/

namespace Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.HighOrbits

noncomputable section

open _root_.Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.LowOrbits

private theorem maxCount_at_one : maxCount 2 1 = 1 := by
  unfold maxCount
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by decide, by norm_num, ?_⟩
  intro n hn h₂
  have he : n = 2 := by omega
  subst n
  norm_num

private theorem maxCount_three_quarters : maxCount 2 (3/4 : ℝ) = 1 := by
  unfold maxCount
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by decide, by norm_num, ?_⟩
  intro n hn h₂
  have he : n = 2 := by omega
  subst n
  norm_num

namespace high_strict_orbits

abbrev arena : Arena where
  signature := tailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) {t c : ℝ}
    (_ht : 1 / (d : ℝ) < t) (_ht₁ : t < 1) (_hc : c ∈ Icc (1 / (d : ℝ)) 1),
        let M := upperEnergy t (maxCount d t + 1)
    OrbitWitness i (fun μ => R.readout () ⟨d, i, t⟩ μ) c
      (max 0 ((c - M) / (1 - M)) / (d : ℝ))

private def rejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue (h (0 : Fin 2) (t := 3/4) (c := 1) (by norm_num) (by norm_num) (by norm_num))
  norm_num [lowerEnergy, upperEnergy, maxCount_three_quarters] at he

def family : Registration arena (type_of% @high_strict_orbits) where
  actual := realize tailSignature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@high_strict_orbits, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := strictDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@high_strict_orbits) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.high_strict_orbits.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.HighOrbits.high_strict_orbits.family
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
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn", "arg", "body"]
        stateBinder := 8
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end high_strict_orbits

namespace high_zero_closed_orbits

abbrev arena : Arena where
  signature := tailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) {t c : ℝ}
    (_ht : 1 / (d : ℝ) < t) (_hc : 1 / (d : ℝ) ≤ c)
    (_hcM : c < upperEnergy t (maxCount d t + 1)),
        OrbitWitness i (fun μ => R.readout () ⟨d, i, t⟩ μ) c 0

private def rejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue (h (0 : Fin 2) (t := 1) (c := 1/2) (by norm_num) (by norm_num)
    (by norm_num [upperEnergy, show maxCount 2 1 = 1 from maxCount_at_one, Nat.cast_add]))
  norm_num [lowerEnergy, upperEnergy] at he

def family : Registration arena (type_of% @high_zero_closed_orbits) where
  actual := realize tailSignature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@high_zero_closed_orbits, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := closedDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@high_zero_closed_orbits) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.high_zero_closed_orbits.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.HighOrbits.high_zero_closed_orbits.family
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
      { path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn", "arg", "body"]
        stateBinder := 7
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end high_zero_closed_orbits

namespace high_final_closed_orbits

abbrev arena : Arena where
  signature := tailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) {t c : ℝ}
    (_ht : 1 / (d : ℝ) < t) (_ht₁ : t < 1)
    (_hc : c ∈ Icc (upperEnergy t (maxCount d t + 1)) 1) {ε : ℝ} (_hε : 0 < ε),
        ∃ p, OrbitWitness i (fun μ => R.readout () ⟨d, i, t⟩ μ) c p ∧
      p < ((c - upperEnergy t (maxCount d t + 1)) /
        (1 - upperEnergy t (maxCount d t + 1))) / (d : ℝ) + ε

private def rejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨p, hp, hb⟩ := h (0 : Fin 2) (t := 3/4) (c := 1) (by norm_num) (by norm_num)
    (by norm_num [upperEnergy, maxCount_three_quarters]) (ε := 1/4) (by norm_num)
  have he := constantOrbitValue hp
  subst p
  norm_num [upperEnergy, lowerEnergy, maxCount_three_quarters] at hb

def family : Registration arena (type_of% @high_final_closed_orbits) where
  actual := realize tailSignature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@high_final_closed_orbits, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := closedDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@high_final_closed_orbits) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.high_final_closed_orbits.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.HighOrbits.high_final_closed_orbits.family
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
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn",
        "arg", "fn", "fn", "arg", "body"]
        stateBinder := 10
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end high_final_closed_orbits

namespace axis_closed_orbit

abbrev arena : Arena where
  signature := tailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) {t : ℝ} (_ht : 0 < t) (_ht₁ : t ≤ 1),
        OrbitWitness i (fun μ => R.readout () ⟨d, i, t⟩ μ) 1 (1 / (d : ℝ))

private def rejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue (h (0 : Fin 2) (t := 1) (by norm_num) le_rfl)
  norm_num [lowerEnergy, upperEnergy] at he

def family : Registration arena (type_of% @axis_closed_orbit) where
  actual := realize tailSignature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@axis_closed_orbit, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := closedDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@axis_closed_orbit) (Realization tailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.axis_closed_orbit.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.HighOrbits.axis_closed_orbit.family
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
      { path := #["body", "body", "body", "body", "body", "fn", "fn", "arg", "body"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end axis_closed_orbit

namespace terminal_orbits

abbrev arena : Arena where
  signature := fixedTailSignature
  Law R := ∀ {d : ℕ} (i : Fin d) {c : ℝ} (_hc : c ∈ Icc (1 / (d : ℝ)) 1),
        OrbitWitness i (fun μ => strictTail μ i 1) c 0 ∧
      (c < 1 → OrbitWitness i (fun μ => R.readout () ⟨d, i⟩ μ) c 0)

private def rejected : Realization fixedTailSignature :=
  realize fixedTailSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := constantOrbitValue ((h (0 : Fin 2) (c := 1/2) (by norm_num)).2 (by norm_num))
  norm_num at he

def family : Registration arena (type_of% @terminal_orbits) where
  actual := realize fixedTailSignature (fun _ p μ => tail μ p.2 1) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@terminal_orbits, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := terminalDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@terminal_orbits) (Realization fixedTailSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.terminal_orbits.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.HighOrbits.terminal_orbits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fixedTailSignature (fun _ p μ => tail μ p.2 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "body", "arg", "body", "fn", "fn", "arg", "body"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end terminal_orbits

end

end Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.HighOrbits
