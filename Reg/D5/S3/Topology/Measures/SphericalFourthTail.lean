import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthTail
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Topology.Measures.SphericalFourthTail.Count
import Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairArithmetic
import Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairProfiles
import Reg.D5.S3.Topology.Measures.SphericalFourthTail.PairMeasure
import Reg.D5.S3.Topology.Measures.SphericalFourthTail.OrbitWitnesses

/-! Escape registration for the closed coordinate tail readout. -/

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

namespace Reg.D5.S3.Topology.Measures.SphericalFourthTail

noncomputable section

abbrev Parameters := Σ d : ℕ, Σ _ : Fin d, ℝ

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  Parameters (fun p => Measure (Fin p.1 → ℝ)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e)

def constantOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (i : Fin d) {t : ℝ}, 0 < t → t ≤ 1 → ∀ c : ℝ,
    (∀ μ : Measure (Fin d → ℝ), SphereLaw μ →
      (d : ℝ)*(∫ x, (x i)^4 ∂μ) = c → c ∈ Icc (1/(d : ℝ)) 1) ∧
    (c ∈ Icc (1/(d : ℝ)) 1 → ∃ r, Boundary d t c r) ∧
    ∀ r, Boundary d t c r →
      (∀ μ : Measure (Fin d → ℝ), SphereLaw μ →
        (d : ℝ)*(∫ x, (x i)^4 ∂μ) = c → R.readout () ⟨d, i, t⟩ μ ≤ r/(d : ℝ)) ∧
      (∃ (a b : Fin d → ℝ) (w : ℝ), (∑ j, (a j)^2) = 1 ∧ (∑ j, (b j)^2) = 1 ∧
        w ∈ Icc (0 : ℝ) 1 ∧
        let μ := orbitMix a b w
        SphereLaw μ ∧ SignInvariant μ ∧
          (d : ℝ)*(∫ x, (x i)^4 ∂μ) = c ∧ tail μ i t = r/(d : ℝ))

private theorem constantOne_fails : ¬ arena.Law constantOne := by
  intro h
  have hK : maxCount 2 1 = 1 := by
    classical
    rw [maxCount, Nat.findGreatest_eq_iff]
    refine ⟨by omega, by norm_num, ?_⟩
    intro n h₁ h₂
    have : n = 2 := by omega
    subst n
    norm_num
  have boundary : Boundary 2 1 1 1 := by
    right
    right
    norm_num [hK, upperEnergy]
  have sharp := (sharp_closed_tail (0 : Fin 2) (by norm_num : (0 : ℝ) < 1)
    le_rfl 1).2.2 1 boundary
  obtain ⟨a, b, w, _, _, _, hm, _, hc, _⟩ := sharp.2
  have bad := ((h (0 : Fin 2) (t := 1) (by norm_num) le_rfl 1).2.2
    1 boundary).1 _ hm hc
  change (1 : ℝ) ≤ 1 / (2 : ℕ) at bad
  norm_num at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  have hzero : MeasurableSet {x : Fin 1 → ℝ | (1 : ℝ) ≤ (x 0)^2} :=
    measurableSet_le measurable_const (by fun_prop)
  refine ⟨⟨1, 0, 1⟩, Measure.dirac (fun _ => 0), Measure.dirac (fun _ => 1), ?_⟩
  cases role
  change tail (Measure.dirac (fun _ : Fin 1 => 0)) 0 1 ≠
    tail (Measure.dirac (fun _ : Fin 1 => 1)) 0 1
  norm_num [tail, Measure.dirac_apply' _ hzero]

def tailFamily : Registration arena (type_of% @sharp_closed_tail) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_closed_tail, constantOne, constantOne_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    constantOne constantOne_fails
  dependence := dependence

def tailAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_closed_tail) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.sharp_closed_tail "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.tailFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨tailFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p μ => tail μ p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace UniformEnergy

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  ℝ (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ t d => lowerEnergy d t 0) (fun e => nomatch e)

def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, 1, 2, ?_⟩
  cases role
  change lowerEnergy 1 0 0 ≠ lowerEnergy 2 0 0
  norm_num [lowerEnergy_zero]

namespace AtZero

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d : ℕ) (t : ℝ), R.readout () t d = 1 / (d : ℝ)

private theorem rejected : ¬ arena.Law constantZero := by
  intro h
  have hbad := h 1 0
  change (0 : ℝ) = 1 / ((1 : ℕ) : ℝ) at hbad
  norm_num at hbad

def family : Registration arena (type_of% @lowerEnergy_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lowerEnergy_zero, constantZero, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantZero rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@lowerEnergy_zero) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.lowerEnergy_zero "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.UniformEnergy.AtZero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ t d => lowerEnergy d t 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AtZero

end UniformEnergy

namespace CountEnergy

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  (Σ _ : ℕ, ℝ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p k => lowerEnergy p.1 p.2 k) (fun e => nomatch e)

def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨2, 1⟩, 0, 1, ?_⟩
  cases role
  change lowerEnergy 2 1 0 ≠ lowerEnergy 2 1 1
  norm_num [lowerEnergy]

namespace Difference

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d j k : ℕ} {t : ℝ}, j < d → k < d →
    R.readout () ⟨d, t⟩ k - lowerEnergy d t j =
      (1 - (d : ℝ) * t) ^ 2 * ((k : ℝ) - j) / (((d : ℝ) - k) * ((d : ℝ) - j))

private theorem rejected : ¬ arena.Law constantZero := by
  intro h
  have hbad := h (d := 2) (j := 0) (k := 1) (t := 1) (by decide) (by decide)
  change (0 : ℝ) - lowerEnergy 2 1 0 = _ at hbad
  norm_num [lowerEnergy_zero] at hbad

def family : Registration arena (type_of% @lowerEnergy_sub) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lowerEnergy_sub, constantZero, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantZero rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@lowerEnergy_sub) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.lowerEnergy_sub "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.CountEnergy.Difference.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p k => lowerEnergy p.1 p.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Difference

namespace InitialSupport

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d j k : ℕ} {t : ℝ}, j + 1 < d → k < d →
    ((k : ℝ) - j) * (lowerEnergy d t (j + 1) - lowerEnergy d t j) ≤
      R.readout () ⟨d, t⟩ k - lowerEnergy d t j

private theorem rejected : ¬ arena.Law constantZero := by
  intro h
  have hbad := h (d := 2) (j := 0) (k := 0) (t := 1) (by decide) (by decide)
  change _ ≤ (0 : ℝ) - lowerEnergy 2 1 0 at hbad
  norm_num [lowerEnergy_zero] at hbad

def family : Registration arena (type_of% @initial_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@initial_support, constantZero, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantZero rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@initial_support) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.initial_support "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.CountEnergy.InitialSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p k => lowerEnergy p.1 p.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InitialSupport

end CountEnergy

namespace ProfileEnergy

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  ℕ (fun d => Fin d → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ d y => energy (d := d) y) (fun e => nomatch e)

def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def constantTwo : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem unitProfile : simplex (fun _ : Fin 1 => (1 : ℝ)) := by
  simp [simplex]

private theorem uniformProfile : simplex (fun _ : Fin 2 => (1 / 2 : ℝ)) := by
  norm_num [simplex]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1, (fun _ => 0), (fun _ => 1), ?_⟩
  cases role
  change energy (fun _ : Fin 1 => (0 : ℝ)) ≠ energy (fun _ : Fin 1 => (1 : ℝ))
  simp [energy]

namespace Range

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {y : Fin d → ℝ}, simplex y →
    R.readout () d y ∈ Icc (1 / (d : ℝ)) 1

private theorem rejected : ¬ arena.Law constantTwo := by
  intro h
  have hbad := (h unitProfile).2
  change (2 : ℝ) ≤ 1 at hbad
  norm_num at hbad

def family : Registration arena (type_of% @energy_range) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@energy_range, constantTwo, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantTwo rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@energy_range) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.energy_range "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.ProfileEnergy.Range.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Range

namespace LowerBound

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {t : ℝ} {y : Fin d → ℝ},
    1 / (d : ℝ) < t → maxCount d t < d → simplex y →
    lowerEnergy d t (counted t y).card ≤ R.readout () d y

private theorem rejected : ¬ arena.Law constantZero := by
  intro h
  have hthreshold : 1 / ((2 : ℕ) : ℝ) < 1 := by norm_num
  have hbad := h hthreshold ((maxCount_lt_iff (by decide)).2 hthreshold) uniformProfile
  change lowerEnergy 2 1 (counted 1 (fun _ : Fin 2 => (1 / 2 : ℝ))).card ≤ 0 at hbad
  have hcount : counted 1 (fun _ : Fin 2 => (1 / 2 : ℝ)) = ∅ := by
    ext i
    norm_num [counted]
  rw [hcount, Finset.card_empty, lowerEnergy_zero] at hbad
  norm_num at hbad

def family : Registration arena (type_of% @lowerEnergy_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lowerEnergy_le, constantZero, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantZero rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@lowerEnergy_le) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.lowerEnergy_le "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.ProfileEnergy.LowerBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LowerBound

namespace FinalSupport

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {t : ℝ} {y : Fin d → ℝ}, 0 < t → simplex y →
    (((counted t y).card : ℝ) - 1) * (2 * t - (maxCount d t : ℝ) * t ^ 2) ≤
      1 - R.readout () d y

private theorem rejected : ¬ arena.Law constantTwo := by
  intro h
  have hbad := h (t := 1) zero_lt_one unitProfile
  change (((counted 1 (fun _ : Fin 1 => (1 : ℝ))).card : ℝ) - 1) *
    (2 * 1 - (maxCount 1 1 : ℝ) * 1 ^ 2) ≤ 1 - (2 : ℝ) at hbad
  norm_num [counted] at hbad

def family : Registration arena (type_of% @final_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@final_support, constantTwo, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantTwo rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@final_support) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.final_support "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.ProfileEnergy.FinalSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d y => energy (d := d) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FinalSupport

end ProfileEnergy

namespace FourthMoment

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  ℕ (fun d => Fin d → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ d x => fourthSum (d := d) x) (fun e => nomatch e)

def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1, (fun _ => 0), (fun _ => 1), ?_⟩
  cases role
  change fourthSum (fun _ : Fin 1 => (0 : ℝ)) ≠ fourthSum (fun _ : Fin 1 => (1 : ℝ))
  simp [fourthSum]

namespace Energy

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (x : Fin d → ℝ),
    R.readout () d x = energy (squared x)

private theorem rejected : ¬ arena.Law constantZero := by
  intro h
  have hbad := h (fun _ : Fin 1 => (1 : ℝ))
  change (0 : ℝ) = energy (squared (fun _ : Fin 1 => (1 : ℝ))) at hbad
  norm_num [energy, squared] at hbad

def family : Registration arena (type_of% @fourthSum_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fourthSum_eq, constantZero, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantZero rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fourthSum_eq) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.fourthSum_eq "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.FourthMoment.Energy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d x => fourthSum (d := d) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Energy

namespace Integral

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {μ : Measure (Fin d → ℝ)}, SphereLaw μ →
    ∀ i : Fin d, (∫ x, R.readout () d x ∂μ) = (d : ℝ) * (∫ x, (x i) ^ 4 ∂μ)

private theorem rejected : ¬ arena.Law constantZero := by
  intro h
  have hc : (1 : ℝ) ∈ Icc (1 / ((1 : ℕ) : ℝ)) 1 := by norm_num
  obtain ⟨r, hr⟩ := (sharp_closed_tail (0 : Fin 1) zero_lt_one le_rfl 1).2.1 hc
  obtain ⟨a, b, w, _, _, _, hμ, _, hmoment, _⟩ :=
    ((sharp_closed_tail (0 : Fin 1) zero_lt_one le_rfl 1).2.2 r hr).2
  have hbad := h hμ (0 : Fin 1)
  change (∫ _ : Fin 1 → ℝ, (0 : ℝ) ∂orbitMix a b w) = _ at hbad
  rw [hmoment, integral_zero] at hbad
  norm_num at hbad

def family : Registration arena (type_of% @integral_fourthSum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_fourthSum, constantZero, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constantZero rejected
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@integral_fourthSum) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthTail.integral_fourthSum "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthTail.FourthMoment.Integral.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d x => fourthSum (d := d) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Integral

end FourthMoment

namespace MomentIntegrability

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  ℕ (fun d => Measure (Fin d → ℝ)) (fun d => Measure (Fin d → ℝ))

def actual : Realization signature :=
  realize signature (fun _ _ μ => μ) (fun e => nomatch e)

def infiniteAtom : Realization signature :=
  realize signature (fun _ _ _ => (⊤ : ENNReal) • Measure.dirac (fun _ => 1))
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {μ : Measure (Fin d → ℝ)}, SphereLaw μ →
    Integrable fourthSum (R.readout () d μ)

private theorem infiniteAtom_fails : ¬ arena.Law infiniteAtom := by
  intro h
  have hc : (1 : ℝ) ∈ Icc (1 / ((1 : ℕ) : ℝ)) 1 := by norm_num
  obtain ⟨r, hr⟩ := (sharp_closed_tail (0 : Fin 1) zero_lt_one le_rfl 1).2.1 hc
  obtain ⟨a, b, w, _, _, _, hμ, _, _, _⟩ :=
    ((sharp_closed_tail (0 : Fin 1) zero_lt_one le_rfl 1).2.2 r hr).2
  have hf := (hasFiniteIntegral_iff_enorm.mp (h hμ).hasFiniteIntegral)
  change (∫⁻ x : Fin 1 → ℝ, ‖fourthSum x‖ₑ
    ∂((⊤ : ENNReal) • Measure.dirac (fun _ => 1))) < ⊤ at hf
  rw [lintegral_smul_measure, lintegral_dirac] at hf
  simpa [fourthSum] using hf

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let x : Fin 1 → ℝ := fun _ => 1
  refine ⟨1, 0, Measure.dirac x, ?_⟩
  cases role
  change (0 : Measure (Fin 1 → ℝ)) ≠ Measure.dirac x
  intro h
  have hbad := congrArg (fun μ : Measure (Fin 1 → ℝ) => μ univ) h
  simp at hbad

def family : Registration arena (type_of% @integrable_fourthSum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integrable_fourthSum, infiniteAtom, infiniteAtom_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual infiniteAtom infiniteAtom_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@integrable_fourthSum) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.integrable_fourthSum "__information_unit"
  realizationName :=
    `Reg.D5.S3.Topology.Measures.SphericalFourthTail.MomentIntegrability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ μ => μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MomentIntegrability

namespace PermutationMeasurability

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  (Σ d : ℕ, Equiv.Perm (Fin d)) (fun p => Fin p.1 → ℝ) (fun p => Fin p.1 → ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x i => x (p.2 i)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (σ : Equiv.Perm (Fin d)), Measurable (fun x => R.readout () ⟨d, σ⟩ x)

open Cardinal in
private theorem nonBorelReal : ∃ s : Set ℝ, ¬ MeasurableSet s := by
  by_contra! h
  let C : Set (Set ℝ) := range Iio
  have hC : #C ≤ 𝔠 := mk_range_le.trans mk_real.le
  have hmeas : ({s : Set ℝ | @MeasurableSet ℝ (MeasurableSpace.generateFrom C) s}) =
      Set.univ := by
    rw [← borel_eq_generateFrom_Iio]
    exact eq_univ_of_forall h
  have hb := MeasurableSpace.cardinal_measurableSet_le_continuum hC
  rw [hmeas, mk_univ, mk_set, mk_real] at hb
  exact (not_le_of_gt (cantor 𝔠)) hb

private theorem nonMeasurableReal : ∃ f : ℝ → ℝ, ¬ Measurable f := by
  classical
  obtain ⟨s, hs⟩ := nonBorelReal
  refine ⟨fun x => if x ∈ s then 1 else 0, fun h => hs ?_⟩
  have hpre := h (measurableSet_singleton (1 : ℝ))
  convert hpre using 1
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

def rejected : Realization signature :=
  realize signature (fun _ _ x _ => nonMeasurableReal.choose (∑ i, x i))
    (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hbad := h (Equiv.refl (Fin 1))
  have hc : Measurable (fun z : ℝ => fun _ : Fin 1 => z) := by fun_prop
  have he := ((measurable_pi_apply (0 : Fin 1)).comp hbad).comp hc
  apply nonMeasurableReal.choose_spec
  simpa [rejected, realize, Function.comp_def] using he

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, Equiv.refl _⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  cases role
  intro h
  have hbad := congrFun h (0 : Fin 1)
  change (0 : ℝ) = 1 at hbad
  exact zero_ne_one hbad

def family : Registration arena (type_of% @measurable_perm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@measurable_perm, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@measurable_perm) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthTail.measurable_perm "__information_unit"
  realizationName :=
    `Reg.D5.S3.Topology.Measures.SphericalFourthTail.PermutationMeasurability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x i => x (p.2 i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PermutationMeasurability

end

end Reg.D5.S3.Topology.Measures.SphericalFourthTail
