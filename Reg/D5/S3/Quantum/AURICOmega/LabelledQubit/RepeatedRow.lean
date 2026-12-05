import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.LabelledQubit.RepeatedRow


namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.RepeatedRow

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open Filter Topology Finset
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

abbrev readoutSignature := signature Row (fun _ => Population) (fun _ => ℝ)

def actual : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ j q => q j) (fun a => nomatch a)

@[reducible] def arena : DependentFamily.Arena where
  signature := readoutSignature
  Law X := ∀ (j : Row) {q : Population} (_h : physical q) (_ha : 0 < q j),
    Tendsto (fun t => X.readout () j (orbit (fun _ => j) q t)) atTop (𝓝 1)

def altered : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  let q : Population := fun i => if i = 0 then 1 else 0
  have hq : physical q := by
    constructor
    · intro i
      dsimp [q]
      split <;> norm_num
    · simp [radiusSq, q]
  have hc := h 0 hq (by simp [q])
  have he := tendsto_nhds_unique hc (tendsto_const_nhds (x := (0 : ℝ)))
  norm_num at he

abbrev sourceScope := type_of% (@repeat_tendsto_pole)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨repeat_tendsto_pole, altered, altered_fails⟩
  sensitivity := sensitivity arena.Law actual altered altered_fails
  dependence := by
    intro i
    refine ⟨(0 : Row), fun _ => 1, 0, ?_⟩
    change (1 : ℝ) ≠ 0
    norm_num [actual, DependentFamily.realize, Pi.zero_apply]

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@repeat_tendsto_pole) (DependentFamily.Realization readoutSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.repeat_tendsto_pole.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.RepeatedRow.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize readoutSignature (fun _ j q => q j)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.RepeatedRow
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
namespace Deficit

@[reducible] def arena : DependentFamily.Arena where
  signature := readoutSignature
  Law X := ∀ (j : Row) {q : Population} (_h : physical q) (t : ℕ),
    0 ≤ 1 - X.readout () j (orbit (fun _ => j) q t) ∧
    1 - orbit (fun _ => j) q t j ≤ (1 - q j) * (1 - q j / 2)^t

def overfull : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ _ => 2) (fun a => nomatch a)

theorem overfull_fails : ¬ arena.Law overfull := by
  intro h
  have hq : physical (0 : Population) := by simp [physical, radiusSq]
  have hc := (h 0 hq 0).1
  norm_num [overfull, DependentFamily.realize] at hc

abbrev sourceScope := type_of% (@repeat_deficit)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨repeat_deficit, overfull, overfull_fails⟩
  sensitivity := sensitivity arena.Law actual overfull overfull_fails
  dependence := by
    intro i
    refine ⟨(0 : Row), fun _ => 1, 0, ?_⟩
    change (1 : ℝ) ≠ 0
    norm_num

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@repeat_deficit) (DependentFamily.Realization readoutSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.repeat_deficit.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.RepeatedRow.Deficit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize readoutSignature (fun _ j q => q j)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.RepeatedRow
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Deficit
end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.RepeatedRow
