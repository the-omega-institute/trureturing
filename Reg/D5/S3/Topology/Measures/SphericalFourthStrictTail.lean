import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthStrictTail
import Reg.Support.SingleDependentReadout

/-! Escape registration for the strict coordinate tail. -/

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.Topology.Measures.SphericalFourthStrictTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Topology.Measures.SphericalFourthStrictTail

noncomputable section

abbrev Parameters := Σ d : ℕ, Σ _ : Fin d, ℝ

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature
  Parameters (fun p => Measure (Fin p.1 → ℝ)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p μ => strictTail μ p.2.1 p.2.2) (fun e => nomatch e)

def constantOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (i : Fin d) {t : ℝ}, 0 < t → t ≤ 1 →
    ∀ {c : ℝ}, c ∈ Icc (1 / (d : ℝ)) 1 →
    IsLUB {p | ∃ μ : Measure (Fin d → ℝ), SphereLaw μ ∧
        (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ R.readout () ⟨d, i, t⟩ μ = p}
      (sSup (insert 0 {p | ∃ u ∈ Ioc t 1, ∃ r, Boundary d u c r ∧ p = r / (d : ℝ)}))

private theorem constantOne_fails : ¬ arena.Law constantOne := by
  intro h
  have hc : (1 : ℝ) ∈ Icc (1 / ((1 : ℕ) : ℝ)) 1 := by norm_num
  have ht : (0 : ℝ) < 1 := zero_lt_one
  have ht₁ : (1 : ℝ) ≤ 1 := le_rfl
  obtain ⟨r, hr⟩ := (sharp_closed_tail (0 : Fin 1) ht ht₁ 1).2.1 hc
  obtain ⟨a, b, w, _, _, _, hμ, _, hmoment, _⟩ :=
    ((sharp_closed_tail (0 : Fin 1) ht ht₁ 1).2.2 r hr).2
  have hub := (h (0 : Fin 1) ht ht₁ hc).1 ⟨orbitMix a b w, hμ, hmoment, rfl⟩
  change (1 : ℝ) ≤ sSup (insert 0 {p | ∃ u ∈ Ioc (1 : ℝ) 1,
    ∃ r, Boundary 1 u 1 r ∧ p = r / ((1 : ℕ) : ℝ)}) at hub
  norm_num at hub

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  have he : MeasurableSet {x : Fin 1 → ℝ | (1 / 2 : ℝ) < (x 0)^2} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine ⟨⟨1, 0, 1 / 2⟩, Measure.dirac (fun _ => 0), Measure.dirac (fun _ => 1), ?_⟩
  cases role
  change strictTail (Measure.dirac (fun _ : Fin 1 => 0)) 0 (1 / 2) ≠
    strictTail (Measure.dirac (fun _ : Fin 1 => 1)) 0 (1 / 2)
  norm_num [strictTail, Measure.dirac_apply' _ he]

def strictTailFamily : Registration arena (type_of% @isLUB_strict_tail) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isLUB_strict_tail, constantOne, constantOne_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    constantOne constantOne_fails
  dependence := dependence

def strictTailAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@isLUB_strict_tail) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthStrictTail.isLUB_strict_tail "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthStrictTail.strictTailFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨strictTailFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p μ => strictTail μ p.2.1 p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthStrictTail
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev boundaryArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (i : Fin d) {t : ℝ}, 0 < t → t ≤ 1 →
    ∀ {c : ℝ}, c ∈ Icc (1 / (d : ℝ)) 1 →
    (∃ r, StrictBoundary d t c r) ∧
    ∀ r, StrictBoundary d t c r →
      IsLUB {p | ∃ μ : Measure (Fin d → ℝ), SphereLaw μ ∧
        (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ R.readout () ⟨d, i, t⟩ μ = p} (r / (d : ℝ))

private theorem constantOne_fails_boundary : ¬ boundaryArena.Law constantOne := by
  intro h
  have hc : (1 : ℝ) ∈ Icc (1 / ((1 : ℕ) : ℝ)) 1 := by norm_num
  have ht : (0 : ℝ) < 1 := zero_lt_one
  have hb : StrictBoundary 1 1 1 0 := Or.inl ⟨rfl, rfl⟩
  obtain ⟨r, hr⟩ := (sharp_closed_tail (0 : Fin 1) ht le_rfl 1).2.1 hc
  obtain ⟨a, b, w, _, _, _, hμ, _, hmoment, _⟩ :=
    ((sharp_closed_tail (0 : Fin 1) ht le_rfl 1).2.2 r hr).2
  have hub := ((h (0 : Fin 1) ht le_rfl hc).2 0 hb).1
    ⟨orbitMix a b w, hμ, hmoment, rfl⟩
  change (1 : ℝ) ≤ 0 / ((1 : ℕ) : ℝ) at hub
  norm_num at hub

def boundaryFamily : Registration boundaryArena (type_of% @sharp_strict_tail) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_strict_tail, constantOne, constantOne_fails_boundary⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity boundaryArena.Law actual
    constantOne constantOne_fails_boundary
  dependence := dependence

def boundaryAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_strict_tail) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthStrictTail.sharp_strict_tail "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthStrictTail.boundaryFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryArena⟩
  objectArena := .source ⟨boundaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryArena ⟨boundaryFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p μ => strictTail μ p.2.1 p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthStrictTail
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev attainmentArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (i : Fin d) {t : ℝ}, 0 < t → t ≤ 1 →
    ∀ {c r : ℝ}, c ∈ Icc (1 / (d : ℝ)) 1 → StrictBoundary d t c r →
      (IsGreatest {p | ∃ μ : Measure (Fin d → ℝ), SphereLaw μ ∧
        (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ R.readout () ⟨d, i, t⟩ μ = p} (r / (d : ℝ)) ↔
          t = 1 ∨ c = 1 / (d : ℝ) ∨ c = 1 ∨
            c ∈ Ioo (strictPlateauStart d t) (upperEnergy t (strictMaxCount d t)))

private theorem constantOne_fails_attainment : ¬ attainmentArena.Law constantOne := by
  intro h
  have hc : (1 : ℝ) ∈ Icc (1 / ((1 : ℕ) : ℝ)) 1 := by norm_num
  have hb : StrictBoundary 1 1 1 0 := Or.inl ⟨rfl, rfl⟩
  obtain ⟨μ, _, _, hbad⟩ :=
    ((h (0 : Fin 1) zero_lt_one le_rfl hc hb).2 (Or.inl rfl)).1
  change (1 : ℝ) = 0 / ((1 : ℕ) : ℝ) at hbad
  norm_num at hbad

def attainmentFamily : Registration attainmentArena (type_of% @isGreatest_strict_tail_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isGreatest_strict_tail_iff, constantOne, constantOne_fails_attainment⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity attainmentArena.Law actual
    constantOne constantOne_fails_attainment
  dependence := dependence

def attainmentAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@isGreatest_strict_tail_iff) (Realization signature) Unit Unit where
  unitName :=
    .str `D5.S3.Topology.Measures.SphericalFourthStrictTail.isGreatest_strict_tail_iff "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthStrictTail.attainmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨attainmentArena⟩
  objectArena := .source ⟨attainmentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source attainmentArena ⟨attainmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p μ => strictTail μ p.2.1 p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthStrictTail
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Topology.Measures.SphericalFourthStrictTail
