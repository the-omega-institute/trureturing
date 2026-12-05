import D5.S3.Quantum.AURICOmega.LabelledQubit.NativeMatrixLaw
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeMatrixLaw

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit
open Filter Topology Finset MeasureTheory
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw (GateStream coMovingRows gateLaw)

noncomputable section

private def pole : Row → ℝ := fun i => if i = 0 then 1 else 0

private theorem pole_ne_zero : pole ≠ 0 := by
  intro h
  have e := congrFun h 0
  norm_num [pole] at e

private theorem pole_ball : radiusSq (populations pole) ≤ 1 := by
  norm_num [radiusSq, populations, pole, Fin.sum_univ_three]

namespace Closed

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.trace) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (rows : ℕ → Row) (f : QubitFamily) (v : Row → ℝ)
    (_ : radiusSq (populations v) ≤ 1) (t : ℕ),
    let w := blochOrbit rows v t
    let ρ := matrixOrbit rows (density f v) t
    ρ = density f w ∧ radiusSq (populations w) ≤ 1 ∧ ρ.PosSemidef ∧ r.readout () () ρ = 1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := (h (fun _ => 0) (.row 0) pole pole_ball 0).2.2.2
  norm_num [erased, realize] at e

def family : Registration arena (type_of% @matrixOrbit_closed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@matrixOrbit_closed, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize, Matrix.trace_one]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@matrixOrbit_closed) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.matrixOrbit_closed.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeMatrixLaw.Closed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeMatrixLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Closed

namespace Purity

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.trace) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (prior : Equiv.Perm Row) (v : Row → ℝ) (_ : v ≠ 0) (_ : radiusSq (populations v) ≤ 1),
    ∀ᵐ gates ∂gateLaw, ∀ f : QubitFamily,
      let ρ := matrixOrbit (coMovingRows prior gates) (density f v)
      let P := fun t => r.readout () () (ρ t * ρ t)
      (∀ t, (ρ t).PosSemidef ∧ (ρ t).trace = 1) ∧ liminf P atTop = 1/4 ∧ limsup P atTop = 1/2 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, P k) / n) atTop (𝓝 (1/4))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨gates, hg⟩ := (h (Equiv.refl Row) pole pole_ne_zero pole_ball).exists
  have e := (hg (.row 0)).2.2.1
  norm_num [erased, realize, Filter.limsup_const] at e

def family : Registration arena (type_of% @native_matrix_purity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@native_matrix_purity, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize, Matrix.trace_one]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@native_matrix_purity) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.native_matrix_purity.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeMatrixLaw.Purity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeMatrixLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "body", "value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Purity

end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeMatrixLaw
