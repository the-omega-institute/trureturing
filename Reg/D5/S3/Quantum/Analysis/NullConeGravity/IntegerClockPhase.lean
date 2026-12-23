import D5.S3.Quantum.Analysis.NullConeGravity.IntegerClockPhase
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.IntegerClockPhase
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntegerClockPhase

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => Complex.exp z) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b c B : ℤ) (t : ℝ), 0 < Int.gcd (Int.gcd a b : ℤ) c →
    let g := Int.gcd (Int.gcd a b : ℤ) c
    let h := Int.gcd (g : ℤ) B
    (Complex.exp (((t * (a : ℝ) : ℝ) : ℂ) * Complex.I) = 1 ∧
      Complex.exp (((t * (b : ℝ) : ℝ) : ℂ) * Complex.I) = 1 ∧
      Complex.exp (((t * (c : ℝ) : ℝ) : ℂ) * Complex.I) = 1 ∧
      R.readout () () (((t * (B : ℝ) : ℝ) : ℂ) * Complex.I) = -1) ↔
        Even (g / h) ∧ ∃ k : ℤ, t = (Real.pi / (h : ℝ)) * (2 * (k : ℝ) + 1)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have fixture := law 2 0 0 1 Real.pi (by decide)
  have hold : Even (2 : ℕ) ∧ ∃ k : ℤ, Real.pi = (Real.pi / (1 : ℕ)) * (2 * (k : ℝ) + 1) :=
    ⟨⟨1, rfl⟩, ⟨0, by simp⟩⟩
  have phase : (1 : ℂ) = -1 := ((fixture.mpr hold).2.2.2)
  norm_num at phase

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, (Real.pi : ℂ) * Complex.I, ?_⟩
  change Complex.exp 0 ≠ Complex.exp ((Real.pi : ℂ) * Complex.I)
  rw [Complex.exp_zero, Complex.exp_pi_mul_I]
  norm_num

def source : Registration arena (type_of% @integer_clock_phase_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integer_clock_phase_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integer_clock_phase_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.IntegerClockPhase.integer_clock_phase_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntegerClockPhase.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => Complex.exp z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.IntegerClockPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntegerClockPhase
