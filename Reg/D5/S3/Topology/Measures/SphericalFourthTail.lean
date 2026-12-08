import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthTail
import Reg.Support.SingleDependentReadout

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
  Law R := ∀ {d : ℕ}, 2 ≤ d → ∀ (i : Fin d) {t : ℝ}, 0 < t → t ≤ 1 → ∀ c : ℝ,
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
  have sharp := (sharp_closed_tail (by omega) (0 : Fin 2) (by norm_num : (0 : ℝ) < 1)
    le_rfl 1).2.2 1 boundary
  obtain ⟨a, b, w, _, _, _, hm, _, hc, _⟩ := sharp.2
  have bad := ((h (d := 2) (by omega) (0 : Fin 2) (t := 1) (by norm_num) le_rfl 1).2.2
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
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Topology.Measures.SphericalFourthTail
