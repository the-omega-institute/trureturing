import D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseMoments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

/-! Source-bound observations of the finite phase construction. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseMoments

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw (average)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators ComplexConjugate

noncomputable section
open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseMoments

private abbrev massSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private abbrev massReadout : Unit → Unit → ℝ → ℝ := fun _ _ => normalizer

private def massActual : Realization massSignature :=
  realize massSignature massReadout (fun a => nomatch a)

private def massBad : Realization massSignature :=
  realize massSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev massArena : Arena where
  signature := massSignature
  Law R := ∀ {m : ℝ} (_ : 32 ≤ m),
    0 < R.readout () () m ∧ normalizer m < 93 * m ^ 4 ∧ 36 / 31 < stretch m

private theorem massBad_fails : ¬ massArena.Law massBad := by
  intro h
  have hz := (h (m := 32) le_rfl).1
  change (0 : ℝ) < 0 at hz
  exact (lt_irrefl _) hz

def massFamily : Registration massArena (type_of% @normalizer_and_stretch) where
  actual := massActual
  bridge := Iff.rfl
  variation := ⟨@normalizer_and_stretch, massBad, massBad_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ massActual massBad massBad_fails
  dependence := by
    intro _
    refine ⟨(), 32, 33, ?_⟩
    change normalizer 32 ≠ normalizer 33
    norm_num [normalizer, F0, correction]

def massAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalizer_and_stretch) (Realization massSignature) Unit Unit where
  unitName := Lean.Name.str ``normalizer_and_stretch "__information_unit"
  realizationName := ``massFamily
  realizationSource := none
  generated := false
  arena := .source ⟨massArena⟩
  objectArena := .source ⟨massArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source massArena ⟨massFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature massReadout (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev densitySignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private abbrev densityReadout : Unit → Unit → ℝ → ℝ := fun _ _ => F0

private def densityActual : Realization densitySignature :=
  realize densitySignature densityReadout (fun a => nomatch a)

private def densityBad : Realization densitySignature :=
  realize densitySignature (fun _ _ _ => 1) (fun a => nomatch a)

private abbrev densityArena : Arena where
  signature := densitySignature
  Law R := ∀ n : ℕ,
    (average (fun a : Fin n → ZMod 11 => densityPolynomial n (energy (root ∘ a))) =
      (R.readout () () n : ℂ)) ∧
    (average (fun a : Fin n → ZMod 11 =>
      energy (root ∘ a) * densityPolynomial n (energy (root ∘ a))) = (F1 n : ℝ))

private theorem densityBad_fails : ¬ densityArena.Law densityBad := by
  intro h
  have h₀ := (h 0).1
  change (average (fun a : Fin 0 → ZMod 11 => densityPolynomial ((0 : ℕ) : ℂ)
    (energy (root ∘ a)))) = ((1 : ℝ) : ℂ) at h₀
  rw [(ambient_density_moments 0).1] at h₀
  norm_num [F0] at h₀

def densityFamily : Registration densityArena (type_of% @ambient_density_moments) where
  actual := densityActual
  bridge := Iff.rfl
  variation := ⟨@ambient_density_moments, densityBad, densityBad_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ densityActual densityBad densityBad_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change F0 0 ≠ F0 1
    norm_num [F0]

def densityAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@ambient_density_moments) (Realization densitySignature) Unit Unit where
  unitName := Lean.Name.str ``ambient_density_moments "__information_unit"
  realizationName := ``densityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨densityArena⟩
  objectArena := .source ⟨densityArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source densityArena ⟨densityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize densitySignature densityReadout (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseMoments
