import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.LabelledQubit.Trials


namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Trials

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
  Law X := ∀ (initial : Row) {q : Population} (_hq : physical q) {δ : ℝ} (_hδ : 0 < δ),
    ∀ᵐ rows ∂rowLaw initial,
      (∃ᶠ n in atTop, δ ≤ X.readout () () (orbit rows q n)) →
      limsup (fun n ↦ radiusSq (orbit rows q n)) atTop = 1

def altered : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ _ => 1) (fun a => nomatch a)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have hphys : physical (0 : Population) := by
    simp [physical, radiusSq]
  obtain ⟨rows, hr⟩ := (h 0 hphys (δ := 1) (by norm_num)).exists
  have hzero (n : ℕ) : orbit rows (0 : Population) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => funext i; simp [orbit, ih, beat]
  have hc := hr (Frequently.of_forall fun _ => le_rfl)
  norm_num [hzero, radiusSq, Filter.limsup_const] at hc

abbrev sourceScope := type_of% (@ae_limsup_radiusSq_eq_one_of_frequent_visits)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ae_limsup_radiusSq_eq_one_of_frequent_visits, altered, altered_fails⟩
  sensitivity := sensitivity arena.Law actual altered altered_fails
  dependence := by
    intro i
    refine ⟨(), fun _ => 1, 0, ?_⟩
    change radiusSq (fun _ => 1) ≠ radiusSq (fun _ => 0)
    norm_num [actual, DependentFamily.realize, radiusSq, Fin.sum_univ_three, Pi.zero_apply]

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@ae_limsup_radiusSq_eq_one_of_frequent_visits) (DependentFamily.Realization readoutSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.ae_limsup_radiusSq_eq_one_of_frequent_visits.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Trials.familyRegistration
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
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.Trials
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "fn", "arg", "fn", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Trials
