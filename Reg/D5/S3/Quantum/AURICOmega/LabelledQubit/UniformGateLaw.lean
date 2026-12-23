import D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

open Filter MeasureTheory
open scoped Topology

noncomputable section

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw

private def pole : Row → ℝ := fun i => if i = 0 then 1 else 0

private theorem pole_ne_zero : pole ≠ 0 := by
  intro h
  have e := congrFun h 0
  norm_num [pole] at e

private theorem pole_ball : radiusSq (populations pole) ≤ 1 := by
  norm_num [radiusSq, populations, pole, Fin.sum_univ_three]

namespace Cylinder

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Set GateStream) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ event => gateLaw.real event) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ),
    r.readout () () {gates | ∀ k : Fin n, coMovingRows prior gates k = word k} =
      prefixMass prior word n

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h (Equiv.refl Row) (fun _ => 0) 0
  norm_num [erased, realize, prefixMass] at e

def family : Registration arena (type_of% @gateLaw_prefix) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gateLaw_prefix, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), ∅, Set.univ, by simp [actual, realize, Measure.real]⟩

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@gateLaw_prefix) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw.gateLaw_prefix.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw.Cylinder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ event => gateLaw.real event) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cylinder

namespace Pushforward

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => GateStream → (ℕ → Row)) (fun _ => Measure (ℕ → Row))

private def actual : Realization signature :=
  realize signature (fun _ _ rows => gateLaw.map rows) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (prior : Equiv.Perm Row), r.readout () () (coMovingRows prior) = rowLaw (prior 0)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := congrArg (fun μ : Measure (ℕ → Row) => μ Set.univ) (h (Equiv.refl Row))
  simp [erased, realize] at e

def family : Registration arena (type_of% @coMovingRows_map_eq_rowLaw) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coMovingRows_map_eq_rowLaw, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    let rows₀ : ℕ → Row := fun _ => 0
    let rows₁ : ℕ → Row := fun _ => 1
    refine ⟨(), fun _ => rows₀, fun _ => rows₁, ?_⟩
    intro h
    have hne : rows₁ ≠ rows₀ := by
      intro e
      have := congrFun e 0
      simp [rows₀, rows₁] at this
    have e := congrArg (fun μ : Measure (ℕ → Row) => μ {rows₀}) h
    simp [actual, realize, Measure.map_const, hne] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@coMovingRows_map_eq_rowLaw) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw.coMovingRows_map_eq_rowLaw.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw.Pushforward.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ rows => gateLaw.map rows) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pushforward

namespace AlmostSure

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Row → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ v => blochRadius v) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (prior : Equiv.Perm Row) (v : Row → ℝ)
    (_ : v ≠ 0) (_ : radiusSq (populations v) ≤ 1),
    ∀ᵐ gates ∂gateLaw,
      let R := fun n => r.readout () () (blochOrbit (coMovingRows prior gates) v n)
      let P := fun n => purity (populations (blochOrbit (coMovingRows prior gates) v n))
      limsup R atTop = 1 ∧ liminf R atTop = 0 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, R k ^ 2) / n) atTop (𝓝 0) ∧
      limsup P atTop = 1 / 2 ∧ liminf P atTop = 1 / 4 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, P k) / n) atTop (𝓝 (1 / 4))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨_, hgates⟩ := (h (Equiv.refl Row) pole pole_ne_zero pole_ball).exists
  have e := hgates.1
  norm_num [erased, realize, Filter.limsup_const] at e

def family : Registration arena (type_of% @critical_bloch_radius_and_purity_ae) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@critical_bloch_radius_and_purity_ae, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), fun _ => 0, pole, ?_⟩
    norm_num [actual, realize, blochRadius, radiusSq, populations, pole, Fin.sum_univ_three]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@critical_bloch_radius_and_purity_ae) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw.critical_bloch_radius_and_purity_ae.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw.AlmostSure.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => blochRadius v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw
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

end AlmostSure

end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw
