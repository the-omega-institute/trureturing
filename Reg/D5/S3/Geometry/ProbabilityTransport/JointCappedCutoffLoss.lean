import D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audits of the deficit observations in the cutoff loss laws. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.JointCappedCompactDual
open _root_.CostTransport.JointCappedCutoffLoss
open LeanInformationAudit MeasureTheory Set

set_option autoImplicit false

noncomputable section

private abbrev Parameters := Σ _ : ℝ → ℝ, Σ _ : ℝ, ℝ

private abbrev DeficitSignature : Signature :=
  signature Parameters (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization DeficitSignature :=
  realize DeficitSignature
    (fun _ p t => (p.1 p.2.2 - p.2.1 * p.2.2) - (p.1 t - p.2.1 * t))
    (fun e => nomatch e)

private def zeroDeficit : Realization DeficitSignature :=
  realize DeficitSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def unitDeficit : Realization DeficitSignature :=
  realize DeficitSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence DeficitSignature actual := by
  intro i
  refine ⟨⟨fun t => -t, 0, 0⟩, 0, 1, ?_⟩
  norm_num [actual, realize]

private def carrier : Set ℝ := {0, 1}
private def f (t : ℝ) : ℝ := -t

private def atom (x : ℝ) : FiniteMeasure ℝ :=
  ⟨Measure.dirac x, inferInstance⟩

private theorem carrierCompact : IsCompact carrier :=
  (isCompact_singleton (x := (1 : ℝ))).insert 0

private theorem fContinuous : ContinuousOn f carrier :=
  continuous_neg.continuousOn

private theorem atomSupported {x : ℝ} (hx : x ∈ carrier) :
    ∀ᵐ t ∂(atom x : Measure ℝ), t ∈ carrier := by
  change ∀ᵐ t ∂Measure.dirac x, t ∈ carrier
  simpa [ae_dirac_eq] using hx

private theorem zeroInCarrier : (0 : ℝ) ∈ carrier := by simp [carrier]
private theorem oneInCarrier : (1 : ℝ) ∈ carrier := by simp [carrier]

private theorem topMax : IsMaxOn (fun t : ℝ => f t - 0 * t) carrier 0 := by
  intro t ht
  simp only [carrier, mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl | rfl <;> norm_num [f]

private theorem atomMass (x : ℝ) : ((atom x).mass : ℝ) = 1 := by
  change (Measure.dirac x).real univ = 1
  simp [Measure.real_def]

private theorem samplePair {x : ℝ} (hx : x ∈ carrier) (rho : ℝ) (h : 1 ≤ rho / 2) :
    Feasible carrier (atom 1) rho (atom x) (atom 1) := by
  refine ⟨atomSupported hx, le_rfl, ?_, ?_⟩
  · exact_mod_cast ((atomMass x).trans (atomMass 1).symm)
  · simpa only [atomMass] using h

private theorem goodPayoff :
    readoutDifference f (atom 0) (atom 1) - 0 * momentDefect (atom 0) (atom 1) = 1 := by
  simp [readoutDifference, f, atom]

private theorem costOnAtom (rho τ : ℝ) :
    (rho / 2) * τ + (∫ t, max ((f 0 - 0 * 0) - (f t - 0 * t) - τ) 0
      ∂(atom 1 : Measure ℝ)) = (rho / 2) * τ + max (1 - τ) 0 := by
  simp [atom, f]

namespace LossIdentity

private abbrev arena : Arena where
  signature := DeficitSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    (F : ℝ → ℝ) (_ : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (_ : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (rho b top τ : ℝ)
    (p n : FiniteMeasure ℝ) (_ : Feasible K C rho p n),
    let G := fun t : ℝ => F t - b * t
    let d := fun t : ℝ => G top - G t
    let u := (p.mass : ℝ)
    let S := (C : Measure ℝ) - (n : Measure ℝ)
    ((rho / 2) * τ + (∫ t, max (d t - τ) 0 ∂(C : Measure ℝ))) -
        (readoutDifference F p n - b * momentDefect p n) =
      (∫ t, O.readout () ⟨F, b, top⟩ t ∂(p : Measure ℝ)) + τ * (rho / 2 - u) +
        (∫ t, max (τ - d t) 0 ∂(n : Measure ℝ)) +
        ∫ t, max (d t - τ) 0 ∂S

private theorem rejected_law : ¬ arena.Law zeroDeficit := by
  intro law
  have h := law carrierCompact f fContinuous (atom 1) (atomSupported oneInCarrier)
    2 0 0 1 (atom 1) (atom 1) (samplePair oneInCarrier 2 (by norm_num))
  dsimp only at h
  rw [Measure.sub_eq_zero_of_le le_rfl, atomMass] at h
  norm_num [zeroDeficit, realize, readoutDifference, atom, f] at h

def family : Registration arena (type_of% @fixed_slope_loss_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_slope_loss_identity, zeroDeficit, rejected_law⟩
  sensitivity := sensitivity arena.Law actual zeroDeficit rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_slope_loss_identity) (Realization DeficitSignature) Unit Unit where
  unitName := `CostTransport.JointCappedCutoffLoss.fixed_slope_loss_identity.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss.LossIdentity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DeficitSignature
    (fun _ p t => (p.1 p.2.2 - p.2.1 * p.2.2) - (p.1 t - p.2.1 * t))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss
    definition := none
    coordinates := #[2, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg",
        "arg", "body"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LossIdentity

namespace EqualityContact

private abbrev arena : Arena where
  signature := DeficitSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    (F : ℝ → ℝ) (_ : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (_ : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (rho b top τ : ℝ)
    (_ : IsMaxOn (fun t : ℝ => F t - b * t) K top) (_ : 0 ≤ τ)
    (p n : FiniteMeasure ℝ) (_ : Feasible K C rho p n),
    let d := fun t : ℝ => (F top - b * top) - (F t - b * t)
    let S := (C : Measure ℝ) - (n : Measure ℝ)
    readoutDifference F p n - b * momentDefect p n =
        (rho / 2) * τ + (∫ t, max (d t - τ) 0 ∂(C : Measure ℝ)) ↔
      (∀ᵐ t ∂(p : Measure ℝ), O.readout () ⟨F, b, top⟩ t = 0) ∧
        (τ = 0 ∨ (p.mass : ℝ) = rho / 2) ∧
        (n : Measure ℝ) {t | d t < τ} = 0 ∧ S {t | τ < d t} = 0

private theorem rejected_law : ¬ arena.Law zeroDeficit := by
  intro law
  have h := law carrierCompact f fContinuous (atom 1) (atomSupported oneInCarrier)
    2 0 0 1 topMax zero_le_one (atom 1) (atom 1) (samplePair oneInCarrier 2 (by norm_num))
  dsimp only at h
  have hcontact := h.mpr ⟨by simp [zeroDeficit, realize], by rw [atomMass]; norm_num,
    by change Measure.dirac (1 : ℝ) _ = 0; simp [Measure.dirac_apply, f],
    by rw [Measure.sub_eq_zero_of_le le_rfl]; simp⟩
  norm_num [readoutDifference, atom, f] at hcontact

def family : Registration arena (type_of% @fixed_slope_eq_cutoff_cost_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_slope_eq_cutoff_cost_iff, zeroDeficit, rejected_law⟩
  sensitivity := sensitivity arena.Law actual zeroDeficit rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_slope_eq_cutoff_cost_iff) (Realization DeficitSignature) Unit Unit where
  unitName := `CostTransport.JointCappedCutoffLoss.fixed_slope_eq_cutoff_cost_iff.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss.EqualityContact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DeficitSignature
    (fun _ p t => (p.1 p.2.2 - p.2.1 * p.2.2) - (p.1 t - p.2.1 * t))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss
    definition := none
    coordinates := #[2, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "body", "fn",
        "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EqualityContact

namespace ViolationMass

private abbrev arena : Arena where
  signature := DeficitSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    (F : ℝ → ℝ) (_ : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (_ : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (rho b top τ : ℝ)
    (_ : IsMaxOn (fun t : ℝ => F t - b * t) K top) (_ : 0 ≤ τ)
    (p n : FiniteMeasure ℝ) (_ : Feasible K C rho p n)
    (ε : ℝ) (_ : 0 < ε),
    let d := fun t : ℝ => (F top - b * top) - (F t - b * t)
    let S := (C : Measure ℝ) - (n : Measure ℝ)
    (p : Measure ℝ).real {t | ε ≤ O.readout () ⟨F, b, top⟩ t} +
        (n : Measure ℝ).real {t | ε ≤ τ - d t} +
        S.real {t | ε ≤ d t - τ} ≤
      (((rho / 2) * τ + (∫ t, max (d t - τ) 0 ∂(C : Measure ℝ))) -
        (readoutDifference F p n - b * momentDefect p n)) / ε

private theorem rejected_law : ¬ arena.Law unitDeficit := by
  intro law
  have h := law carrierCompact f fContinuous (atom 1) (atomSupported oneInCarrier)
    2 0 0 1 topMax zero_le_one (atom 0) (atom 1)
    (samplePair zeroInCarrier 2 (by norm_num)) 1 zero_lt_one
  dsimp only at h
  rw [goodPayoff, costOnAtom] at h
  have hmass :
      (atom 0 : Measure ℝ).real {t | (1 : ℝ) ≤ unitDeficit.readout () ⟨f, 0, 0⟩ t} = 1 := by
    simp [unitDeficit, realize, atom, Measure.real_def]
  rw [hmass] at h
  have hn : 0 ≤ (atom 1 : Measure ℝ).real
      {t | (1 : ℝ) ≤ 1 - ((f 0 - 0 * 0) - (f t - 0 * t))} := measureReal_nonneg
  have hs : 0 ≤ ((atom 1 : Measure ℝ) - (atom 1 : Measure ℝ)).real
      {t | (1 : ℝ) ≤ ((f 0 - 0 * 0) - (f t - 0 * t)) - 1} := measureReal_nonneg
  have hbound : (1 : ℝ) ≤ ((2 / 2) * 1 + max (1 - 1) 0 - 1) / 1 :=
    (le_add_of_nonneg_right (add_nonneg hn hs)).trans (by simpa only [add_assoc] using h)
  norm_num at hbound

def family : Registration arena (type_of% @fixed_slope_violation_mass_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_slope_violation_mass_le, unitDeficit, rejected_law⟩
  sensitivity := sensitivity arena.Law actual unitDeficit rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_slope_violation_mass_le) (Realization DeficitSignature) Unit Unit where
  unitName := `CostTransport.JointCappedCutoffLoss.fixed_slope_violation_mass_le.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss.ViolationMass.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DeficitSignature
    (fun _ p t => (p.1 p.2.2 - p.2.1 * p.2.2) - (p.1 t - p.2.1 * t))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss
    definition := none
    coordinates := #[2, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn",
        "arg", "arg", "arg", "body", "arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ViolationMass

namespace CutoffValue

private abbrev arena : Arena where
  signature := DeficitSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    (F : ℝ → ℝ) (_ : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (_ : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K)
    (rho : ℝ) (_ : 0 ≤ rho) (b top τ H : ℝ)
    (_ : top ∈ K) (_ : IsMaxOn (fun t : ℝ => F t - b * t) K top) (_ : 0 ≤ τ)
    (_ : IsGreatest {v | ∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧
      readoutDifference F p n - b * momentDefect p n = v} H)
    (_ : ∀ σ, 0 ≤ σ →
      (rho / 2) * τ + (∫ t, max ((F top - b * top) - (F t - b * t) - τ) 0 ∂(C : Measure ℝ)) ≤
      (rho / 2) * σ + ∫ t, max ((F top - b * top) - (F t - b * t) - σ) 0 ∂(C : Measure ℝ)),
    H = (rho / 2) * τ + ∫ t, max (O.readout () ⟨F, b, top⟩ t - τ) 0 ∂(C : Measure ℝ)

private theorem sampleGreatest :
    IsGreatest {v | ∃ p n : FiniteMeasure ℝ, Feasible carrier (atom 1) 4 p n ∧
      readoutDifference f p n - 0 * momentDefect p n = v} 1 := by
  refine ⟨⟨atom 0, atom 1, samplePair zeroInCarrier 4 (by norm_num), goodPayoff⟩, ?_⟩
  rintro v ⟨p, n, hpair, rfl⟩
  have bound := fixed_slope_violation_mass_le carrierCompact f fContinuous (atom 1)
    (atomSupported oneInCarrier) 4 0 0 0 topMax le_rfl p n hpair 1 zero_lt_one
  dsimp only at bound
  rw [div_one, costOnAtom] at bound
  have h := (add_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)
    measureReal_nonneg).trans bound
  norm_num at h
  linarith

private theorem rejected_law : ¬ arena.Law zeroDeficit := by
  intro law
  have hmin (σ : ℝ) (hσ : 0 ≤ σ) :
      (4 / 2 : ℝ) * 0 + (∫ t, max ((f 0 - 0 * 0) - (f t - 0 * t) - 0) 0
        ∂(atom 1 : Measure ℝ)) ≤
      (4 / 2 : ℝ) * σ + ∫ t, max ((f 0 - 0 * 0) - (f t - 0 * t) - σ) 0
        ∂(atom 1 : Measure ℝ) := by
    rw [costOnAtom, costOnAtom]
    have h := le_max_left (1 - σ) 0
    norm_num
    linarith
  have h := law carrierCompact f fContinuous (atom 1) (atomSupported oneInCarrier)
    4 (by norm_num) 0 0 0 1 zeroInCarrier topMax le_rfl sampleGreatest hmin
  norm_num [zeroDeficit, realize] at h

def family : Registration arena (type_of% @fixed_slope_value_eq_cutoff_cost) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_slope_value_eq_cutoff_cost, zeroDeficit, rejected_law⟩
  sensitivity := sensitivity arena.Law actual zeroDeficit rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_slope_value_eq_cutoff_cost) (Realization DeficitSignature) Unit Unit where
  unitName := `CostTransport.JointCappedCutoffLoss.fixed_slope_value_eq_cutoff_cost.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss.CutoffValue.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DeficitSignature
    (fun _ p t => (p.1 p.2.2 - p.2.1 * p.2.2) - (p.1 t - p.2.1 * t))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss
    definition := none
    coordinates := #[2, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg", "arg", "body", "fn", "arg", "fn",
        "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CutoffValue

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss
