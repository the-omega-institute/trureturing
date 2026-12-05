import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalRadius

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalRadius

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open Filter Topology Finset MeasureTheory
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

abbrev radiusSignature := signature Unit (fun _ => Row → ℝ) (fun _ => ℝ)

def actual : DependentFamily.Realization radiusSignature :=
  DependentFamily.realize radiusSignature (fun _ _ v => blochRadius v) (fun a => nomatch a)

@[reducible] def arena : DependentFamily.Arena where
  signature := radiusSignature
  Law X := ∀ (previous : Row) (v : Row → ℝ)
    (_hv : v ≠ 0) (_hball : radiusSq (populations v) ≤ 1),
    ∀ᵐ rows ∂rowLaw previous,
      let R := fun n => X.readout () () (blochOrbit rows v n)
      let P := fun n => purity (populations (blochOrbit rows v n))
      limsup R atTop = 1 ∧ liminf R atTop = 0 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, R k ^ 2) / n) atTop (𝓝 0) ∧
      limsup P atTop = 1 / 2 ∧ liminf P atTop = 1 / 4 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, P k) / n) atTop (𝓝 (1 / 4))

private def pole (i : Row) : ℝ := if i = 0 then 1 else 0

private theorem pole_radius : radiusSq (populations pole) = 1 := by
  simp [radiusSq, populations, pole]

private theorem pole_ne_zero : pole ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Row)
  simp [pole] at h0

def erased : DependentFamily.Realization radiusSignature :=
  DependentFamily.realize radiusSignature (fun _ _ _ => 0) (fun a => nomatch a)

theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨rows, hrows⟩ := (h 0 pole pole_ne_zero pole_radius.le).exists
  have hlim := hrows.1
  norm_num [erased, DependentFamily.realize, Filter.limsup_const] at hlim

theorem radius_depends : blochRadius pole ≠ blochRadius 0 := by
  have hzero : radiusSq (populations (0 : Row → ℝ)) = 0 := by
    simp [radiusSq, populations]
  norm_num [blochRadius, pole_radius, hzero]

abbrev sourceScope := type_of% (@critical_bloch_radius_and_purity)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨critical_bloch_radius_and_purity, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := fun _ => ⟨(), pole, 0, radius_depends⟩

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@critical_bloch_radius_and_purity) (DependentFamily.Realization radiusSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.critical_bloch_radius_and_purity.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalRadius.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize radiusSignature (fun _ _ v => blochRadius v)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalRadius
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Center

@[reducible] def arena : DependentFamily.Arena where
  signature := radiusSignature
  Law X := ∀ (rows : ℕ → Row) (n : ℕ),
    blochOrbit rows 0 n = 0 ∧ X.readout () () (blochOrbit rows 0 n) = 0 ∧
      purity (populations (blochOrbit rows 0 n)) = 1/4

def altered : DependentFamily.Realization radiusSignature :=
  DependentFamily.realize radiusSignature (fun _ _ _ => 1) (fun a => nomatch a)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have hr := (h (fun _ => 0) 0).2.1
  norm_num [altered, DependentFamily.realize] at hr

abbrev sourceScope := type_of% (@center_fixed)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨center_fixed, altered, altered_fails⟩
  sensitivity := sensitivity arena.Law actual altered altered_fails
  dependence := fun _ => ⟨(), pole, 0, radius_depends⟩

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@center_fixed) (DependentFamily.Realization radiusSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.center_fixed.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalRadius.Center.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize radiusSignature (fun _ _ v => blochRadius v)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalRadius
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Center
end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalRadius
