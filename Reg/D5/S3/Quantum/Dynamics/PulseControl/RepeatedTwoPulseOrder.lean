import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the repeated pulse orders. -/

namespace Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder

open _root_.D5.S3.Quantum.Dynamics.TwoPulseOrder
open _root_.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Quaternion

noncomputable section

private def i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
private def j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

private theorem hi : IsUnitPure i := ⟨rfl, by norm_num [i, normSq_def']⟩
private theorem hj : IsUnitPure j := ⟨rfl, by norm_num [j, normSq_def']⟩

abbrev PulsePair := Σ _ : ℍ[ℝ], Σ _ : ℍ[ℝ], Σ _ : ℝ, ℝ

abbrev AxisArea := Σ _ : ℍ[ℝ], Σ _ : ℍ[ℝ], ℝ

abbrev horizonSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature PulsePair (fun _ => ℕ) (fun _ => ℝ)

def horizonReadout : Realization horizonSignature :=
  realize horizonSignature
    (fun _ p n => repeatedParameter (pulse p.2.1 p.2.2.2 * pulse p.1 p.2.2.1)
      (pulse p.1 p.2.2.1 * pulse p.2.1 p.2.2.2) n) (fun e => nomatch e)

private theorem horizon_dependence : ObservationalDependence horizonSignature horizonReadout := by
  intro _
  refine ⟨⟨i, j, Real.pi, Real.pi⟩, 0, 1, ?_⟩
  have h0 : repeatedParameter (pulse j Real.pi * pulse i Real.pi)
      (pulse i Real.pi * pulse j Real.pi) 0 = 0 := by simp [repeatedParameter]
  have h1 : repeatedParameter (pulse j Real.pi * pulse i Real.pi)
      (pulse i Real.pi * pulse j Real.pi) 1 = 1 := by
    norm_num [repeatedParameter, pulse, Real.sin_pi_div_two, Real.cos_pi_div_two,
      i, j, normSq_def', re_mul, imI_mul, imJ_mul, imK_mul]
  change repeatedParameter _ _ 0 ≠ repeatedParameter _ _ 1
  rw [h0, h1]
  exact zero_ne_one

abbrev areaSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature AxisArea
    (fun _ => ℝ) (fun _ => ℝ)

def orderReadout : Realization areaSignature :=
  realize areaSignature (fun _ p β => orderParameter p.1 p.2.1 p.2.2 β)
    (fun e => nomatch e)

private theorem order_dependence : ObservationalDependence areaSignature orderReadout := by
  intro _
  refine ⟨⟨i, j, Real.pi⟩, 0, Real.pi, ?_⟩
  change orderParameter i j Real.pi 0 ≠ orderParameter i j Real.pi Real.pi
  norm_num [orderParameter, areaFactor, axisDot, i, j, Real.sin_pi_div_two]

def areaReadout : Realization areaSignature :=
  realize areaSignature (fun _ p β => (pulse p.2.1 β * pulse p.1 p.2.2).re)
    (fun e => nomatch e)

private theorem area_dependence : ObservationalDependence areaSignature areaReadout := by
  intro _
  refine ⟨⟨i, j, 0⟩, 0, Real.pi, ?_⟩
  change (pulse j 0 * pulse i 0).re ≠ (pulse j Real.pi * pulse i 0).re
  norm_num [pulse, Real.sin_pi_div_two, Real.cos_pi_div_two]

namespace Geometry

def rejected : Realization horizonSignature :=
  realize horizonSignature (fun _ _ _ => (2 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := horizonSignature
  Law r := ∀ {u v : ℍ[ℝ]}, IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ) (n : ℕ),
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let C := star (P ^ n) * Q ^ n
    let τ := r.readout () ⟨u, v, α, β⟩ n
    0 ≤ τ ∧ τ ≤ 1 ∧ C.re = 1 - 2 * τ ∧ normSq C.im = 4 * τ * (1 - τ) ∧
    (C = 1 ↔ τ = 0) ∧ (C = -1 ↔ τ = 1) ∧
    (∃ x, IsUnitPure x ∧ outputChordSq (P ^ n) (Q ^ n) x = 16 * τ * (1 - τ)) ∧
    (∀ x, IsUnitPure x →
      outputChordSq (P ^ n) (Q ^ n) x = 4 * (normSq C.im - axisDot C.im x ^ 2) ∧
      outputChordSq (P ^ n) (Q ^ n) x ≤ 16 * τ * (1 - τ) ∧
      (outputChordSq (P ^ n) (Q ^ n) x = 16 * τ * (1 - τ) ↔ axisDot C.im x = 0) ∧
      (outputChordSq (P ^ n) (Q ^ n) x = 0 ↔
        C.im = 0 ∨ x = (Real.sqrt (normSq C.im))⁻¹ • C.im ∨
          x = -(Real.sqrt (normSq C.im))⁻¹ • C.im)) ∧
    ((∀ x, IsUnitPure x → Q ^ n * x * star (Q ^ n) = P ^ n * x * star (P ^ n)) ↔
      τ = 0 ∨ τ = 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (@law i j hi hj 0 0 0).2.1
  norm_num [rejected, realize] at h

def source_registration : Registration arena (type_of% @repeated_order_geometry) where
  actual := horizonReadout
  bridge := Iff.rfl
  variation := ⟨@repeated_order_geometry, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := horizon_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@repeated_order_geometry) (Realization horizonSignature) Unit Unit where
  unitName :=
    Lean.Name.str (Lean.Name.str
      `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
      "repeated_order_geometry") "__information_unit"
  realizationName :=
    Lean.Name.str
      `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.Geometry
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize horizonSignature
    (fun _ p n => repeatedParameter (pulse p.2.1 p.2.2.2 * pulse p.1 p.2.2.1)
      (pulse p.1 p.2.2.1 * pulse p.2.1 p.2.2.2) n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[
      { path := #["body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "value"]
        stateBinder := 6
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Geometry

namespace Phase

def rejected : Realization areaSignature :=
  realize areaSignature (fun _ _ _ => (2 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := areaSignature
  Law r := ∀ {u v : ℍ[ℝ]}, IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ) (n : ℕ),
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let t := r.readout () ⟨u, v, α⟩ β
    Q.re = a ∧
    a = Real.cos (α / 2) * Real.cos (β / 2) -
      Real.sin (α / 2) * Real.sin (β / 2) * axisDot u v ∧
    -1 ≤ a ∧ a ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 - a ^ 2 ∧
    ((a = -1 ∨ a = 1) → P = Q ∧ repeatedParameter P Q n = 0) ∧
    (-1 < a → a < 1 →
      repeatedParameter P Q n = t / (1 - a ^ 2) * Real.sin (n * Real.arccos a) ^ 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (@law i j hi hj 0 0 0).2.2.2.2.2.1
  change (2 : ℝ) ≤ 1 - (pulse j 0 * pulse i 0).re ^ 2 at h
  nlinarith [sq_nonneg (pulse j 0 * pulse i 0).re]

def source_registration : Registration arena (type_of% @repeated_order_phase) where
  actual := orderReadout
  bridge := Iff.rfl
  variation := ⟨@repeated_order_phase, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := order_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@repeated_order_phase) (Realization areaSignature) Unit Unit where
  unitName :=
    Lean.Name.str (Lean.Name.str
      `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
      "repeated_order_phase") "__information_unit"
  realizationName :=
    Lean.Name.str
      `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.Phase
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize areaSignature (fun _ p β => orderParameter p.1 p.2.1 p.2.2 β)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "value"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Phase

namespace HalfTurns

def rejected : Realization areaSignature :=
  realize areaSignature (fun _ _ _ => (1 / 2 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := areaSignature
  Law r := ∀ {u v : ℍ[ℝ]}, IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ),
    let a := r.readout () ⟨u, v, α⟩ β
    (-1 < a → a < 1 →
      (orderParameter u v α β / (1 - a ^ 2) = 1 ↔
        Real.cos (α / 2) = 0 ∧ Real.cos (β / 2) = 0 ∧ axisDot u v ^ 2 < 1))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := @law i j hi hj Real.pi Real.pi
  change -1 < (1 / 2 : ℝ) → (1 / 2 : ℝ) < 1 → _ at h
  have ht := (h (by norm_num) (by norm_num)).2
    ⟨Real.cos_pi_div_two, Real.cos_pi_div_two, by norm_num [axisDot, i, j]⟩
  norm_num [orderParameter, areaFactor, axisDot, i, j, Real.sin_pi_div_two,
    rejected, realize] at ht

def source_registration : Registration arena (type_of% @phase_amplitude_eq_one_iff) where
  actual := areaReadout
  bridge := Iff.rfl
  variation := ⟨@phase_amplitude_eq_one_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := area_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_amplitude_eq_one_iff) (Realization areaSignature) Unit Unit where
  unitName :=
    Lean.Name.str (Lean.Name.str
      `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
      "phase_amplitude_eq_one_iff") "__information_unit"
  realizationName :=
    Lean.Name.str
      `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.HalfTurns
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize areaSignature (fun _ p β => (pulse p.2.1 β * pulse p.1 p.2.2).re)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "value"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HalfTurns

open Set

private abbrev β₀ : ℝ := Real.pi / 2
private abbrev half : ℚ := { num := 1, den := 2 }
private abbrev P₀ : ℍ[ℝ] := pulse j β₀ * pulse i Real.pi
private abbrev Q₀ : ℍ[ℝ] := pulse i Real.pi * pulse j β₀

private theorem fixture_scalar : P₀.re = 0 := by
  rw [(repeated_order_phase hi hj Real.pi β₀ 0).2.1]
  norm_num [axisDot, i, j, Real.cos_pi_div_two]

private theorem fixture_amplitude : orderParameter i j Real.pi β₀ / (1 - P₀.re ^ 2) = 1 / 2 := by
  rw [fixture_scalar]
  have h : Real.sin (β₀ / 2) ^ 2 = 1 / 2 := by
    rw [show β₀ / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num [orderParameter, areaFactor, axisDot, i, j, Real.sin_pi_div_two, h]

private theorem fixture_parameter (n : ℕ) :
    repeatedParameter P₀ Q₀ n = (1 / 2) * Real.sin (n * (Real.pi / 2)) ^ 2 := by
  have h := repeated_order_phase hi hj Real.pi β₀ n
  have hlo : -1 < P₀.re := by rw [fixture_scalar]; norm_num
  have hhi : P₀.re < 1 := by rw [fixture_scalar]; norm_num
  change repeatedParameter P₀ Q₀ n = _
  rw [h.2.2.2.2.2.2.2 hlo hhi, fixture_amplitude, fixture_scalar, Real.arccos_zero]

private theorem fixture_agreement (n : ℕ) :
    agreesAt P₀ Q₀ n ↔ repeatedParameter P₀ Q₀ n = 0 ∨ repeatedParameter P₀ Q₀ n = 1 :=
  (repeated_order_geometry hi hj Real.pi β₀ n).2.2.2.2.2.2.2.2

private theorem fixture_maximum :
    maximalChordSq P₀ Q₀ 1 = 4 := by
  have h := repeated_order_geometry hi hj Real.pi β₀ 1
  obtain ⟨x, hx, heq⟩ := h.2.2.2.2.2.2.1
  have hb := h.2.2.2.2.2.2.2.1
  have hg : IsGreatest (outputChordSq (P₀ ^ 1) (Q₀ ^ 1) '' {x | IsUnitPure x})
      (16 * repeatedParameter P₀ Q₀ 1 * (1 - repeatedParameter P₀ Q₀ 1)) :=
    ⟨⟨x, hx, heq⟩, by rintro _ ⟨y, hy, rfl⟩; exact (hb y hy).2.1⟩
  rw [maximalChordSq, hg.csSup_eq, fixture_parameter]
  norm_num [Real.sin_pi_div_two]

def phaseReadout : Realization areaSignature :=
  realize areaSignature (fun _ p β => Real.arccos (pulse p.2.1 β * pulse p.1 p.2.2).re)
    (fun e => nomatch e)

private theorem phase_dependence : ObservationalDependence areaSignature phaseReadout := by
  intro _
  refine ⟨⟨i, j, 0⟩, 0, Real.pi, ?_⟩
  change Real.arccos (pulse j 0 * pulse i 0).re ≠ Real.arccos (pulse j Real.pi * pulse i 0).re
  norm_num [pulse, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.arccos_zero,
    Real.arccos_one]
  positivity

def zeroPhase : Realization areaSignature :=
  realize areaSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def irrationalAngle : ℝ := Real.sqrt 2 * Real.pi

def irrationalPhase : Realization areaSignature :=
  realize areaSignature (fun _ _ _ => irrationalAngle) (fun e => nomatch e)

private theorem irrational_angle : Irrational (irrationalAngle / Real.pi) := by
  simpa [irrationalAngle, Real.pi_ne_zero] using irrational_sqrt_two

namespace RationalAgreement

abbrev arena : Arena where
  signature := areaSignature
  Law r := ∀ {u v : ℍ[ℝ]}, IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ) (rat : ℚ),
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let θ := r.readout () ⟨u, v, α⟩ β
    let γ := orderParameter u v α β / (1 - a ^ 2)
    let q := rat.den
    let period := if γ = 0 then 1 else if γ = 1 then q / q.gcd 2 else q;
    -1 < a → a < 1 → θ / Real.pi = (rat : ℝ) →
      (∀ n, agreesAt P Q n ↔ period ∣ n) ∧
        IsLeast {n | 0 < n ∧ agreesAt P Q n} period

private theorem rejected_law : ¬ arena.Law zeroPhase := by
  intro law
  have h := @law i j hi hj Real.pi β₀ 0 (by rw [fixture_scalar]; norm_num)
    (by rw [fixture_scalar]; norm_num) (by norm_num [zeroPhase, realize])
  have h₁ := (h.1 1).mpr (by rw [fixture_amplitude]; norm_num)
  have hτ := (fixture_agreement 1).mp h₁
  norm_num [fixture_parameter, Real.sin_pi_div_two] at hτ

def source_registration : Registration arena (type_of% @rational_agreement_horizons) where
  actual := phaseReadout
  bridge := Iff.rfl
  variation := ⟨@rational_agreement_horizons, zeroPhase, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := phase_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_agreement_horizons) (Realization areaSignature) Unit Unit where
  unitName :=
    Lean.Name.str (Lean.Name.str
      `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
      "rational_agreement_horizons") "__information_unit"
  realizationName :=
    Lean.Name.str
      `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.RationalAgreement
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize areaSignature
    (fun _ p β => Real.arccos (pulse p.2.1 β * pulse p.1 p.2.2).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "value"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RationalAgreement

namespace RationalRange

abbrev arena : Arena where
  signature := areaSignature
  Law r := ∀ {u v : ℍ[ℝ]}, IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ) (rat : ℚ),
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let θ := r.readout () ⟨u, v, α⟩ β
    let γ := orderParameter u v α β / (1 - a ^ 2);
    -1 < a → a < 1 → θ / Real.pi = (rat : ℝ) →
      range (maximalChordSq P Q) = range (fun k : Fin rat.den =>
        let τ := γ * Real.sin ((k : ℕ) * Real.pi / (rat.den : ℝ)) ^ 2
        16 * τ * (1 - τ))

private theorem rejected_law : ¬ arena.Law zeroPhase := by
  intro law
  have h := @law i j hi hj Real.pi β₀ 0 (by rw [fixture_scalar]; norm_num)
    (by rw [fixture_scalar]; norm_num) (by norm_num [zeroPhase, realize])
  have h₄ : (4 : ℝ) ∈ range (maximalChordSq P₀ Q₀) := ⟨1, fixture_maximum⟩
  change range (maximalChordSq P₀ Q₀) = _ at h
  rw [h] at h₄
  obtain ⟨k, hk⟩ := h₄
  have hden : (0 : ℚ).den = 1 := rfl
  have hlt : (k : ℕ) < 1 := by simpa only [hden] using k.isLt
  have hk₀ : (k : ℕ) = 0 := by omega
  norm_num [hk₀] at hk

def source_registration : Registration arena (type_of% @rational_maximal_chord_range) where
  actual := phaseReadout
  bridge := Iff.rfl
  variation := ⟨@rational_maximal_chord_range, zeroPhase, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := phase_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_maximal_chord_range) (Realization areaSignature) Unit Unit where
  unitName :=
    Lean.Name.str (Lean.Name.str
      `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
      "rational_maximal_chord_range") "__information_unit"
  realizationName :=
    Lean.Name.str
      `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.RationalRange
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize areaSignature
    (fun _ p β => Real.arccos (pulse p.2.1 β * pulse p.1 p.2.2).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "value"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RationalRange

namespace IrrationalAgreement

abbrev arena : Arena where
  signature := areaSignature
  Law r := ∀ {u v : ℍ[ℝ]}, IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ) (n : ℕ),
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let θ := r.readout () ⟨u, v, α⟩ β
    let γ := orderParameter u v α β / (1 - a ^ 2);
    -1 < a → a < 1 → Irrational (θ / Real.pi) →
      (agreesAt P Q n ↔ γ = 0 ∨ n = 0)

private theorem rejected_law : ¬ arena.Law irrationalPhase := by
  intro law
  have h := @law i j hi hj Real.pi β₀ 2 (by rw [fixture_scalar]; norm_num)
    (by rw [fixture_scalar]; norm_num) irrational_angle
  have h₂ : agreesAt P₀ Q₀ 2 := (fixture_agreement 2).mpr (Or.inl (by
    rw [fixture_parameter, show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
    norm_num))
  have hγ := h.mp h₂
  change orderParameter i j Real.pi β₀ / (1 - P₀.re ^ 2) = 0 ∨ (2 : ℕ) = 0 at hγ
  rw [fixture_amplitude] at hγ
  norm_num at hγ

def source_registration : Registration arena (type_of% @irrational_agreement_iff) where
  actual := phaseReadout
  bridge := Iff.rfl
  variation := ⟨@irrational_agreement_iff, irrationalPhase, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := phase_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@irrational_agreement_iff) (Realization areaSignature) Unit Unit where
  unitName :=
    Lean.Name.str (Lean.Name.str
      `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
      "irrational_agreement_iff") "__information_unit"
  realizationName :=
    Lean.Name.str
      `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.IrrationalAgreement
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize areaSignature
    (fun _ p β => Real.arccos (pulse p.2.1 β * pulse p.1 p.2.2).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "value"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IrrationalAgreement

namespace IrrationalClosure

abbrev arena : Arena where
  signature := areaSignature
  Law r := ∀ {u v : ℍ[ℝ]}, IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ),
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let θ := r.readout () ⟨u, v, α⟩ β
    let γ := orderParameter u v α β / (1 - a ^ 2)
    let m := min γ (1 / 2);
    -1 < a → a < 1 → Irrational (θ / Real.pi) →
      closure (range (maximalChordSq P Q)) = Icc 0 (16 * m * (1 - m))

private theorem rejected_law : ¬ arena.Law irrationalPhase := by
  intro law
  have hlo : -1 < P₀.re := by rw [fixture_scalar]; norm_num
  have hhi : P₀.re < 1 := by rw [fixture_scalar]; norm_num
  have hr : Real.arccos P₀.re / Real.pi = (half : ℝ) := by
    rw [fixture_scalar, Real.arccos_zero, Rat.cast_def]
    norm_num only [Int.cast_one, Nat.cast_ofNat]
    change (Real.pi / 2) / Real.pi = 1 / 2
    field_simp [Real.pi_ne_zero]
  have hrange := rational_maximal_chord_range hi hj Real.pi β₀ half hlo hhi hr
  change range (maximalChordSq P₀ Q₀) = _ at hrange
  have h := @law i j hi hj Real.pi β₀ hlo hhi irrational_angle
  change closure (range (maximalChordSq P₀ Q₀)) = Icc _ _ at h
  rw [hrange, (finite_range _).isClosed.closure_eq, fixture_amplitude] at h
  have h₂ : (2 : ℝ) ∈ Icc (0 : ℝ) (16 * min (1 / 2) (1 / 2) * (1 - min (1 / 2) (1 / 2))) := by
    norm_num
  rw [← h] at h₂
  obtain ⟨k, hk⟩ := h₂
  change Fin 2 at k
  fin_cases k <;> norm_num [Real.sin_pi_div_two] at hk

def source_registration : Registration arena (type_of% @irrational_maximal_chord_closure) where
  actual := phaseReadout
  bridge := Iff.rfl
  variation := ⟨@irrational_maximal_chord_closure, irrationalPhase, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := phase_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@irrational_maximal_chord_closure) (Realization areaSignature) Unit Unit where
  unitName :=
    Lean.Name.str (Lean.Name.str
      `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
      "irrational_maximal_chord_closure") "__information_unit"
  realizationName :=
    Lean.Name.str
      `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.IrrationalClosure
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize areaSignature
    (fun _ p β => Real.arccos (pulse p.2.1 β * pulse p.1 p.2.2).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body",
          "body", "body", "body", "body", "value"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IrrationalClosure

namespace IrrationalAttainment

abbrev arena : Arena where
  signature := areaSignature
  Law r := ∀ {u v : ℍ[ℝ]}, IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ),
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let γ := orderParameter u v α β / (1 - a ^ 2)
    let θ := r.readout () ⟨u, v, α⟩ β
    let m := min γ (1 / 2);
    -1 < a → a < 1 → 0 < γ → Irrational (θ / Real.pi) →
      (∀ n, maximalChordSq P Q n = 16 * m * (1 - m) → 1 / 2 < γ ∧ γ < 1) ∧
      Set.Subsingleton {n | maximalChordSq P Q n = 16 * m * (1 - m)}

private theorem rejected_law : ¬ arena.Law irrationalPhase := by
  intro law
  have h := @law i j hi hj Real.pi β₀ (by rw [fixture_scalar]; norm_num)
    (by rw [fixture_scalar]; norm_num) (by rw [fixture_amplitude]; norm_num) irrational_angle
  have h₁ := h.1 1 (by rw [fixture_maximum, fixture_amplitude]; norm_num)
  have hγ : (1 / 2 : ℝ) < orderParameter i j Real.pi β₀ / (1 - P₀.re ^ 2) := h₁.1
  rw [fixture_amplitude] at hγ
  exact (lt_irrefl _ hγ)

def source_registration : Registration arena (type_of% @irrational_maximal_chord_attainment) where
  actual := phaseReadout
  bridge := Iff.rfl
  variation := ⟨@irrational_maximal_chord_attainment, irrationalPhase, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := phase_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@irrational_maximal_chord_attainment) (Realization areaSignature) Unit Unit where
  unitName :=
    Lean.Name.str (Lean.Name.str
      `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
      "irrational_maximal_chord_attainment") "__information_unit"
  realizationName :=
    Lean.Name.str
      `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.IrrationalAttainment
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize areaSignature
    (fun _ p β => Real.arccos (pulse p.2.1 β * pulse p.1 p.2.2).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "value"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IrrationalAttainment

end

end Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
