import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.LabelledQubit.Occupation

import D5.S3.Quantum.AURICOmega.LabelledQubit.RowLaw

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Occupation

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open Filter Topology Finset MeasureTheory
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

abbrev readoutSignature := signature Unit (fun _ => Population) (fun _ => ℝ)

def actual : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ q => radiusSq q) (fun a => nomatch a)

@[reducible] def arena : DependentFamily.Arena where
  signature := readoutSignature
  Law X := ∀ (rows : ℕ → Row) (q : Population) (_hq : physical q)
      (_hfreq : ∀ i : Row, Tendsto
        (fun n : ℕ => (∑ t ∈ range n, if rows t = i then (1 : ℝ) else 0) / n)
        atTop (𝓝 (1 / 3))),
    Tendsto (fun n : ℕ => (∑ t ∈ range n, X.readout () () (orbit rows q t)) / n) atTop (𝓝 0)

def altered : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ _ => 1) (fun a => nomatch a)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  obtain ⟨rows, hr⟩ := (rowLaw_ae_frequency 0).exists
  have hphys : physical (0 : Population) := by
    simp [physical, radiusSq]
  have hf (i : Row) : Tendsto
      (fun n : ℕ => (∑ t ∈ range n, if rows t = i then (1 : ℝ) else 0) / n)
      atTop (𝓝 (1 / 3)) := by
    simpa only [funext (rowFrequency_eq_sum rows i)] using hr i
  have hh := h rows 0 hphys hf
  have he : (fun n : ℕ => (∑ t ∈ range n, altered.readout () () (orbit rows 0 t)) / n)
      =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [altered, DependentFamily.realize, hn.ne']
  have h01 := tendsto_nhds_unique (hh.congr' he) tendsto_const_nhds
  norm_num at h01

abbrev sourceScope := type_of% (@tendsto_cesaro_radiusSq_of_row_frequencies)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tendsto_cesaro_radiusSq_of_row_frequencies, altered, altered_fails⟩
  sensitivity := sensitivity arena.Law actual altered altered_fails
  dependence := by
    intro i
    refine ⟨(), fun _ => 1, 0, ?_⟩
    change radiusSq (fun _ => 1) ≠ radiusSq (fun _ => 0)
    norm_num [actual, DependentFamily.realize, radiusSq, Fin.sum_univ_three, Pi.zero_apply]

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@tendsto_cesaro_radiusSq_of_row_frequencies) (DependentFamily.Realization readoutSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.tendsto_cesaro_radiusSq_of_row_frequencies.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Occupation.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize readoutSignature (fun _ _ q => radiusSq q)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.Occupation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn", "arg", "body", "fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Occupation
