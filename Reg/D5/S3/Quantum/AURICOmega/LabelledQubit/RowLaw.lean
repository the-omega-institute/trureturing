import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.LabelledQubit.RowLaw


namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.RowLaw

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open Filter Topology Finset MeasureTheory
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

abbrev readoutSignature := signature Row (fun _ => (ℕ → Row)) (fun _ => (ℕ → ℝ))

def actual : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ target rows => rowFrequency rows target) (fun a => nomatch a)

@[reducible] def arena : DependentFamily.Arena where
  signature := readoutSignature
  Law X := ∀ (initial : Row), ∀ᵐ rows ∂rowLaw initial, ∀ target : Row,
      Tendsto (X.readout () target rows) atTop (𝓝 (1 / 3))

def altered : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ _ _ => 0) (fun a => nomatch a)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  obtain ⟨rows, hr⟩ := (h 0).exists
  have hc := tendsto_nhds_unique (hr 0) (tendsto_const_nhds (x := (0 : ℝ)))
  norm_num at hc

abbrev sourceScope := type_of% (@rowLaw_ae_frequency)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rowLaw_ae_frequency, altered, altered_fails⟩
  sensitivity := sensitivity arena.Law actual altered altered_fails
  dependence := by
    intro i
    refine ⟨(0 : Row), fun _ => 0, fun _ => 1, ?_⟩
    intro he
    have h₁ := congrFun he 1
    change rowFrequency (fun _ => 0) 0 1 = rowFrequency (fun _ => 1) 0 1 at h₁
    norm_num [rowFrequency, Finset.range_one] at h₁

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@rowLaw_ae_frequency) (DependentFamily.Realization readoutSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.rowLaw_ae_frequency.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.RowLaw.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize readoutSignature (fun _ target rows => rowFrequency rows target)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.RowLaw
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.RowLaw
