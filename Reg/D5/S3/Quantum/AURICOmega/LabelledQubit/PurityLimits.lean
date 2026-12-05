import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.LabelledQubit.PurityLimits


namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PurityLimits

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open Filter Topology Finset
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

abbrev readoutSignature := signature Unit (fun _ => Population) (fun _ => ℝ)

def actual : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ q => purity q) (fun a => nomatch a)

@[reducible] def arena : DependentFamily.Arena where
  signature := readoutSignature
  Law X := ∀ (rows : ℕ → Row) {q : Population} (_hq : physical q)
      (_ha : Tendsto (fun n : ℕ => (∑ k ∈ range n, radiusSq (orbit rows q k)) / n) atTop (𝓝 0)),
    liminf (fun k => radiusSq (orbit rows q k)) atTop = 0 ∧
    liminf (fun k => X.readout () () (orbit rows q k)) atTop = 1/4 ∧
    Tendsto (fun n : ℕ => (∑ k ∈ range n, purity (orbit rows q k)) / n) atTop (𝓝 (1/4))

def altered : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  let rows : ℕ → Row := fun _ => 0
  have hphys : physical (0 : Population) := by
    simp [physical, radiusSq]
  have hzero (n : ℕ) : orbit rows (0 : Population) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => funext i; simp [orbit, ih, beat]
  have havg : Tendsto
      (fun n : ℕ => (∑ k ∈ range n, radiusSq (orbit rows 0 k)) / n) atTop (𝓝 0) := by
    simp [hzero, radiusSq]
  have hc := (h rows hphys havg).2.1
  norm_num [altered, DependentFamily.realize, Filter.liminf_const] at hc

abbrev sourceScope := type_of% (@limits_of_cesaro_radiusSq)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨limits_of_cesaro_radiusSq, altered, altered_fails⟩
  sensitivity := sensitivity arena.Law actual altered altered_fails
  dependence := by
    intro i
    refine ⟨(), fun _ => 1, 0, ?_⟩
    change purity (fun _ => 1) ≠ purity (fun _ => 0)
    norm_num [actual, DependentFamily.realize, purity, radiusSq, Fin.sum_univ_three, Pi.zero_apply]

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@limits_of_cesaro_radiusSq) (DependentFamily.Realization readoutSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.limits_of_cesaro_radiusSq.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PurityLimits.familyRegistration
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
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.PurityLimits
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.PurityLimits
