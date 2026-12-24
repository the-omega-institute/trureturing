import D5.S3.Quantum.Dynamics.GroverBand.GroverAmplitudeDenominators
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.Dynamics.GroverBand.GroverAmplitudeDenominators

open Real
open _root_.D5.S3.Quantum.Dynamics.GroverBand.GroverAmplitudeDenominators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

/-- The readout is the step count in the exponent of the denominator law. -/
private abbrev exponentArena : Arena where
  signature := signature
  Law R := ∀ (lam : ℚ) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1),
    let P : ℕ → ℝ := fun t => sin ((2 * t + 1) * arcsin √(lam : ℝ)) ^ 2
    (∃ W : ℕ → ℚ, ∀ t, (W t).den = (4 * lam).den ^ (R.readout () () t) ∧
      sin ((2 * t + 1) * arcsin √(lam : ℝ)) = √(lam : ℝ) * W t ∧ P t = lam * (W t : ℝ) ^ 2) ∧
    ((4 * lam).den ≠ 1 → Function.Injective P ∧ ∀ t, 0 < P t ∧ P t < 1) ∧
    (∀ t, P t = 0 ↔ lam = 0 ∨ lam = 3 / 4 ∧ t % 3 = 1) ∧
    (∀ t, P t = 1 ↔ lam = 1 ∨ lam = 1 / 4 ∧ t % 3 = 1) ∧
    (Function.Injective P ↔
      lam ≠ 0 ∧ lam ≠ 1 / 4 ∧ lam ≠ 1 / 2 ∧ lam ≠ 3 / 4 ∧ lam ≠ 1) ∧
    (∀ s t, P s = P t ↔ s = t ∨ lam = 0 ∨ lam = 1 / 2 ∨ lam = 1 ∨
      (lam = 1 / 4 ∨ lam = 3 / 4) ∧ (s % 3 = 1 ↔ t % 3 = 1))

private theorem zero_rejected : ¬ exponentArena.Law zero := by
  intro h
  obtain ⟨⟨V, hV⟩, _⟩ := h (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨⟨W, hW⟩, _⟩ := grover_amplitude_denominators (1 / 3) (by norm_num) (by norm_num)
  have hroot : √(((1 / 3 : ℚ)) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hVW : V 1 = W 1 := by
    exact_mod_cast mul_left_cancel₀ hroot ((hV 1).2.1.symm.trans (hW 1).2.1)
  have hzero : (V 1).den = 1 := (hV 1).1.trans (pow_zero _)
  have hthree := (hW 1).1
  have h43 : (((4 : ℤ) / (3 : ℤ) : ℚ).den : ℤ) = 3 :=
    Rat.den_div_eq_of_coprime (by norm_num) (by decide)
  have hden : (4 * (1 / 3) : ℚ).den = 3 := by
    rw [show (4 * (1 / 3) : ℚ) = (4 : ℤ) / (3 : ℤ) by norm_num]
    exact Int.ofNat.inj h43
  rw [← hVW, hzero, hden] at hthree
  norm_num at hthree

def exponentFamily : Registration exponentArena
    (type_of% @grover_amplitude_denominators) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@grover_amplitude_denominators, zero, zero_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_rejected
  dependence := depends

def exponentRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grover_amplitude_denominators) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.GroverBand.GroverAmplitudeDenominators.grover_amplitude_denominators.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.GroverBand.GroverAmplitudeDenominators.exponentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exponentArena⟩
  objectArena := .source ⟨exponentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exponentArena ⟨exponentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.GroverBand.GroverAmplitudeDenominators
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "body",
        "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Dynamics.GroverBand.GroverAmplitudeDenominators
