import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalMean


namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalMean

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open Filter Topology Finset MeasureTheory
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

abbrev readoutSignature := signature Unit (fun _ => Population) (fun _ => ℝ)

def actual : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ q => purity q) (fun a => nomatch a)

@[reducible] def arena : DependentFamily.Arena where
  signature := readoutSignature
  Law X := ∀ (prev : Row), ∀ᵐ rows ∂rowLaw prev, ∀ q : Population, physical q →
      Tendsto (fun n : ℕ => (∑ k ∈ range n, radiusSq (orbit rows q k)) / n) atTop (𝓝 0) ∧
      liminf (fun k => radiusSq (orbit rows q k)) atTop = 0 ∧
      liminf (fun k => X.readout () () (orbit rows q k)) atTop = 1/4 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, purity (orbit rows q k)) / n) atTop (𝓝 (1/4))

def altered : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  obtain ⟨rows, hr⟩ := (h 0).exists
  have hphys : physical (0 : Population) := by
    simp [physical, radiusSq]
  have hc := (hr 0 hphys).2.2.1
  norm_num [altered, DependentFamily.realize, Filter.liminf_const] at hc

abbrev sourceScope := type_of% (@critical_mean_and_lower_limit)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨critical_mean_and_lower_limit, altered, altered_fails⟩
  sensitivity := sensitivity arena.Law actual altered altered_fails
  dependence := by
    intro i
    refine ⟨(), fun _ => 1, 0, ?_⟩
    change purity (fun _ => 1) ≠ purity (fun _ => 0)
    norm_num [actual, DependentFamily.realize, purity, radiusSq, Fin.sum_univ_three, Pi.zero_apply]

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@critical_mean_and_lower_limit) (DependentFamily.Realization readoutSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.critical_mean_and_lower_limit.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalMean.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize readoutSignature (fun _ _ q => purity q)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalMean
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "body", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalMean
