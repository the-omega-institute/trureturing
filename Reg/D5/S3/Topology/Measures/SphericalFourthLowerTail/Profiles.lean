import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthLowerTail
import Reg.Support.SingleDependentReadout

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.Topology.Measures.SphericalFourthStrictTail
open _root_.D5.S3.Topology.Measures.SphericalFourthLowerTail

/-! Source bindings for simplex profiles and their energy characterizations. -/

namespace Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Profiles

noncomputable section

open private strictCount from D5.S3.Topology.Measures.SphericalFourthStrictTail

abbrev energySignature := _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun d => Fin d → ℝ) (fun _ => ℝ)

private theorem energyDependence : ObservationalDependence energySignature
    (realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e)) := by
  intro role
  refine ⟨2, fun _ => 1/2, fun i => if i = 0 then 1 else 0, ?_⟩
  norm_num [realize, energy, Fin.sum_univ_two]

private theorem maxCount_at_one : maxCount 2 1 = 1 := by
  unfold maxCount
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by decide, by norm_num, ?_⟩
  intro n hn h₂
  have he : n = 2 := by omega
  subst n
  norm_num

namespace low_strict_profile

abbrev arena : Arena where
  signature := energySignature
  Law R := ∀ {d j : ℕ} {t : ℝ} (_hj : j < d) (_ht : 0 ≤ t)
    (_hdt : (d : ℝ) * t < 1),
    ∃ y : Fin d → ℝ, simplex y ∧ R.readout () d y = lowerEnergy d t j ∧
      (strictCount t y).card = d - j

private def rejected : Realization energySignature :=
  realize energySignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, he, _⟩ := h (d := 2) (j := 0) (t := 0)
    (by decide) (by norm_num) (by norm_num)
  norm_num [rejected, realize, lowerEnergy] at he

def family : Registration arena (type_of% @low_strict_profile) where
  actual := realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@low_strict_profile, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := energyDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@low_strict_profile) (Realization energySignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.low_strict_profile.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Profiles.low_strict_profile.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
        stateBinder := 6
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end low_strict_profile

namespace low_closed_profile

abbrev arena : Arena where
  signature := energySignature
  Law R := ∀ {d j : ℕ} {s t : ℝ} (_hj : j < d) (_hs : 0 ≤ s)
    (_hst : s < t) (_hdt : (d : ℝ) * t ≤ 1)
    (_h : (d : ℝ) * t < 1 ∨ 0 < j),
    ∃ y : Fin d → ℝ, simplex y ∧ R.readout () d y = lowerEnergy d s j ∧
      (counted t y).card = d - j

private def rejected : Realization energySignature :=
  realize energySignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, he, _⟩ := h (d := 2) (j := 0) (s := 0) (t := 1/4)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  norm_num [rejected, realize, lowerEnergy] at he

def family : Registration arena (type_of% @low_closed_profile) where
  actual := realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@low_closed_profile, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := energyDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@low_closed_profile) (Realization energySignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.low_closed_profile.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Profiles.low_closed_profile.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "fn", "arg", "fn", "arg"]
        stateBinder := 9
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end low_closed_profile

namespace packed_cap_profile

abbrev arena : Arena where
  signature := energySignature
  Law R := ∀ {d : ℕ} {t : ℝ} (_ht : 0 < t) (_hdt : 1 < (d : ℝ) * t),
    ∃ y : Fin d → ℝ, simplex y ∧ R.readout () d y = upperEnergy t (maxCount d t + 1) ∧
      ∀ i, y i ≤ t

private def rejected : Realization energySignature :=
  realize energySignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, he, _⟩ := h (d := 2) (t := 1) (by norm_num) (by norm_num)
  norm_num [rejected, realize, upperEnergy, maxCount_at_one] at he

def family : Registration arena (type_of% @packed_cap_profile) where
  actual := realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@packed_cap_profile, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := energyDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@packed_cap_profile) (Realization energySignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.packed_cap_profile.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Profiles.packed_cap_profile.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
        stateBinder := 4
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end packed_cap_profile

namespace uniform_simplex

abbrev arena : Arena where
  signature := energySignature
  Law R := ∀ {d : ℕ} (_hd : 0 < d),
    let y : Fin d → ℝ := fun _ => 1 / (d : ℝ)
    simplex y ∧ R.readout () d y = 1 / (d : ℝ)

private def rejected : Realization energySignature :=
  realize energySignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := (h (d := 1) (by decide)).2
  norm_num [rejected, realize] at he

def family : Registration arena (type_of% @uniform_simplex) where
  actual := realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@uniform_simplex, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := energyDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@uniform_simplex) (Realization energySignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.uniform_simplex.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Profiles.uniform_simplex.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "arg", "fn", "arg"]
        stateBinder := 0
        stateOperand := some #["arg"]
        functionOperand := false
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end uniform_simplex

namespace energy_eq_one_iff

abbrev arena : Arena where
  signature := energySignature
  Law R := ∀ {d : ℕ} {y : Fin d → ℝ} (_hy : simplex y),
    R.readout () d y = 1 ↔ ∃ i : Fin d, y = fun j => if j = i then 1 else 0

private def rejected : Realization energySignature :=
  realize energySignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hy, _⟩ := uniform_simplex (d := 1) (by decide)
  have he := (h (y := fun _ : Fin 1 => 1) (by simpa using hy)).2
    ⟨0, funext fun i => by simp [Subsingleton.elim i (0 : Fin 1)]⟩
  norm_num [rejected, realize] at he

def family : Registration arena (type_of% @energy_eq_one_iff) where
  actual := realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@energy_eq_one_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := energyDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@energy_eq_one_iff) (Realization energySignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.energy_eq_one_iff.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Profiles.energy_eq_one_iff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end energy_eq_one_iff

namespace energy_eq_uniform_iff

abbrev arena : Arena where
  signature := energySignature
  Law R := ∀ {d : ℕ} (_hd : 0 < d) {y : Fin d → ℝ} (_hy : simplex y),
    R.readout () d y = 1 / (d : ℝ) ↔ ∀ i, y i = 1 / (d : ℝ)

private def rejected : Realization energySignature :=
  realize energySignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hy, _⟩ := uniform_simplex (d := 1) (by decide)
  have he := (h (d := 1) (by decide) hy).2 (fun _ => rfl)
  norm_num [rejected, realize] at he

def family : Registration arena (type_of% @energy_eq_uniform_iff) where
  actual := realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@energy_eq_uniform_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := energyDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@energy_eq_uniform_iff) (Realization energySignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.energy_eq_uniform_iff.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Profiles.energy_eq_uniform_iff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end energy_eq_uniform_iff

namespace strict_cap_approximation

abbrev arena : Arena where
  signature := energySignature
  Law R := ∀ {d : ℕ} {a b : Fin d → ℝ} (_ha : simplex a) (_hb : simplex b)
    {t : ℝ} (_hat : ∀ i, a i ≤ t) (_hbt : ∀ i, b i < t) {c : ℝ} (_hc : c < energy a),
    ∃ y : Fin d → ℝ, simplex y ∧ c < R.readout () d y ∧ ∀ i, y i < t

private def rejected : Realization energySignature :=
  realize energySignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  let a : Fin 1 → ℝ := fun _ => 1
  have ha : simplex a := by simp [simplex, a]
  obtain ⟨_, _, he, _⟩ := h (a := a) (b := a) ha ha (t := 2)
    (fun _ => by norm_num [a]) (fun _ => by norm_num [a]) (c := 1/2)
    (by norm_num [energy, a])
  norm_num [rejected, realize] at he

def family : Registration arena (type_of% @strict_cap_approximation) where
  actual := realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@strict_cap_approximation, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := energyDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_cap_approximation) (Realization energySignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.strict_cap_approximation.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Profiles.strict_cap_approximation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "fn", "arg", "arg"]
        stateBinder := 10
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end strict_cap_approximation

namespace cap_energy_lt_one

abbrev arena : Arena where
  signature := energySignature
  Law R := ∀ {d : ℕ} {t : ℝ} {a : Fin d → ℝ} (_ha : simplex a)
    (_hat : ∀ i, a i ≤ t) (_ht₁ : t < 1),
    R.readout () d a < 1

private def rejected : Realization energySignature :=
  realize energySignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  let a : Fin 2 → ℝ := fun _ => 1/2
  have ha : simplex a := by simp [simplex, a, Fin.sum_univ_two]
  have he := h (t := 1/2) ha (fun _ => le_rfl) (by norm_num)
  norm_num [rejected, realize] at he

def family : Registration arena (type_of% @cap_energy_lt_one) where
  actual := realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cap_energy_lt_one, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := energyDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@cap_energy_lt_one) (Realization energySignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.cap_energy_lt_one.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Profiles.cap_energy_lt_one.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize energySignature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end cap_energy_lt_one

end

end Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Profiles
