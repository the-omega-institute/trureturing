import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.LabelledQubit.Recurrence


namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Recurrence

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open Filter Topology Finset MeasureTheory
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

abbrev readoutSignature := signature Row (fun _ => Population) (fun _ => ℝ)

def actual : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ i q => q i) (fun a => nomatch a)

@[reducible] def arena : DependentFamily.Arena where
  signature := readoutSignature
  Law X := ∃ δ : ℝ, 0 < δ ∧
      ∀ (p : Row) (q : Population), physical q → (∃ i, 0 < q i) →
        ∀ᵐ rows ∂rowLaw p, ∀ m : ℕ,
          ∃ n ≥ m, ∃ i, δ ≤ X.readout () i (orbit rows q n)

def altered : DependentFamily.Realization readoutSignature :=
  DependentFamily.realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  obtain ⟨δ, hd, h⟩ := h
  let q : Population := fun i => if i = 0 then 1 else 0
  have hq : physical q := by
    constructor
    · intro i
      dsimp [q]
      split <;> norm_num
    · simp [radiusSq, q]
  obtain ⟨rows, hr⟩ := (h 0 q hq ⟨0, by simp [q]⟩).exists
  obtain ⟨_, _, _, hi⟩ := hr 0
  exact hd.not_ge hi

abbrev sourceScope := type_of% (@rowLaw_ae_returns_fixedBand)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rowLaw_ae_returns_fixedBand, altered, altered_fails⟩
  sensitivity := sensitivity arena.Law actual altered altered_fails
  dependence := by
    intro i
    refine ⟨(0 : Row), fun _ => 1, 0, ?_⟩
    change (1 : ℝ) ≠ 0
    norm_num [actual, DependentFamily.realize, Pi.zero_apply]

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@rowLaw_ae_returns_fixedBand) (DependentFamily.Realization readoutSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.rowLaw_ae_returns_fixedBand.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Recurrence.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize readoutSignature (fun _ i q => q i)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.Recurrence
    definition := none
    coordinates := #[8]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "body", "body", "fn", "arg", "body", "body", "arg", "body", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
namespace GenericBand
universe u

abbrev bandSignature := signature ℝ (fun _ => ℝ) (fun _ => Prop)

def actual : DependentFamily.Realization bandSignature :=
  DependentFamily.realize bandSignature (fun _ level y => y ≤ level) (fun a => nomatch a)

def rejected : DependentFamily.Realization bandSignature :=
  DependentFamily.realize bandSignature (fun _ _ _ => False) (fun a => nomatch a)

private abbrev testSpace : MeasurableSpace PUnit.{u+1} := ⊤
private local instance : MeasurableSpace PUnit.{u+1} := testSpace
private def testLaw : Measure PUnit.{u+1} := Measure.dirac PUnit.unit
private instance : IsProbabilityMeasure testLaw.{u} := by
  unfold testLaw
  infer_instance

private theorem testAdapted :
    StronglyAdapted (⊥ : Filtration ℕ testSpace.{u}) (fun _ _ => (1 : ℝ)) :=
  fun _ => stronglyMeasurable_const

private theorem testIntegrable (n : ℕ) :
    Integrable (fun _ : PUnit.{u+1} => Real.log 1) testLaw := integrable_const _

private theorem testStep (n : ℕ) (s : Set PUnit.{u+1})
    (_hs : MeasurableSet[(⊥ : Filtration ℕ testSpace.{u}) n] s)
    (hlarge : ∀ ω ∈ s, (1 : ℝ) < 1) :
    (∫ _ in s, Real.log 1 + (1 : ℝ) / 1 ^ 2 ∂testLaw) ≤ ∫ _ in s, Real.log 1 ∂testLaw := by
  have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun ω hω => (lt_irrefl _ (hlarge ω hω)))
  simp [hs]

namespace Hits

@[reducible] def arena : DependentFamily.Arena where
  signature := bandSignature
  Law X := ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {L d : ℝ} (_hd : 0 < d)
    (_hY : StronglyAdapted ℱ Y) (_hpos : ∀ n ω, 1 ≤ Y n ω)
    (_hint : ∀ n, Integrable (fun ω => Real.log (Y n ω)) μ)
    (_hstep : ∀ n (s : Set Ω), MeasurableSet[ℱ n] s → (∀ ω ∈ s, L < Y n ω) →
      (∫ ω in s, Real.log (Y (n + 1) ω) + d / (Y n ω) ^ 2 ∂μ) ≤
        ∫ ω in s, Real.log (Y n ω) ∂μ),
    ∀ᵐ ω ∂μ, ∃ n, X.readout () L (Y n ω)

theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  have hresult := @h PUnit.{u+1} testSpace testLaw inferInstance ⊥ (fun _ _ => 1) 1 1
    (by norm_num) testAdapted (fun _ _ => le_rfl) testIntegrable testStep
  obtain ⟨_, n, hn⟩ := hresult.exists
  exact hn

abbrev sourceScope := type_of% (@ae_hits_fixedBand_of_log_drift.{u})

def familyRegistration : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ae_hits_fixedBand_of_log_drift.{u}, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro i
    refine ⟨1, 1, 2, ?_⟩
    change ((1 : ℝ) ≤ 1) ≠ ((2 : ℝ) ≤ 1)
    simp

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@ae_hits_fixedBand_of_log_drift.{u}) (DependentFamily.Realization bandSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.ae_hits_fixedBand_of_log_drift.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Recurrence.GenericBand.Hits.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize bandSignature (fun _ level y => y ≤ level)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.Recurrence
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Hits

namespace Returns

@[reducible] def arena : DependentFamily.Arena where
  signature := bandSignature
  Law X := ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {L d : ℝ} (_hd : 0 < d)
    (_hY : StronglyAdapted ℱ Y) (_hpos : ∀ n ω, 1 ≤ Y n ω)
    (_hint : ∀ n, Integrable (fun ω => Real.log (Y n ω)) μ)
    (_hstep : ∀ n (s : Set Ω), MeasurableSet[ℱ n] s → (∀ ω ∈ s, L < Y n ω) →
      (∫ ω in s, Real.log (Y (n + 1) ω) + d / (Y n ω) ^ 2 ∂μ) ≤
        ∫ ω in s, Real.log (Y n ω) ∂μ),
    ∀ᵐ ω ∂μ, ∀ m : ℕ, ∃ n ≥ m, X.readout () L (Y n ω)

theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  have hresult := @h PUnit.{u+1} testSpace testLaw inferInstance ⊥ (fun _ _ => 1) 1 1
    (by norm_num) testAdapted (fun _ _ => le_rfl) testIntegrable testStep
  obtain ⟨_, hω⟩ := hresult.exists
  obtain ⟨_, _, hn⟩ := hω 0
  exact hn

abbrev sourceScope := type_of% (@ae_returns_fixedBand_of_log_drift.{u})

def familyRegistration : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ae_returns_fixedBand_of_log_drift.{u}, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro i
    refine ⟨1, 1, 2, ?_⟩
    change ((1 : ℝ) ≤ 1) ≠ ((2 : ℝ) ≤ 1)
    simp

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@ae_returns_fixedBand_of_log_drift.{u}) (DependentFamily.Realization bandSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.ae_returns_fixedBand_of_log_drift.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Recurrence.GenericBand.Returns.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize bandSignature (fun _ level y => y ≤ level)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.Recurrence
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Returns

end GenericBand

end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.Recurrence
