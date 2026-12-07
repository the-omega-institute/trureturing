import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat

/-! Source-bound equality observations for the complete heat certificates.
The residual conjunctions retain every bound, limit and cutoff assertion.
Current machine assessment is required separately from these typed proofs. -/

set_option autoImplicit false
noncomputable section

open _root_.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

def actual : Realization signature := realize _ (fun _ _ x y => x = y) (fun e => nomatch e)
def rejected : Realization signature := realize _ (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hf : (1 : ℝ) = 0 := Eq.mp (congrFun h 0) rfl
  exact one_ne_zero hf

namespace Total

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℝ) (c : ℕ → ℝ) (hb : 0 ≤ b) (h0 : ∀ k, 0 ≤ c k) (hc : Summable c),
    (∀ n, R.readout () () (totalMoment b c n) (b + moment c (fun k => dyadic (3 + k)) n)) ∧
    (type_of% ((total_energy_certificate b c hb h0 hc).2))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact (h 0 (fun _ => 0) (by norm_num) (fun _ => le_rfl) summable_zero).1 0

def family : Registration arena (type_of% (@total_energy_certificate)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@total_energy_certificate, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@total_energy_certificate) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat.Total.unit
  realizationName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat.Total.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Total

namespace Physical

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d b : ℝ) (c : ℕ → ℝ) (hb : 0 ≤ b) (h0 : ∀ k, 0 ≤ c k) (hc : Summable c),
    (∀ n, R.readout () () (shellMoment d b c n)
      (b + moment (shellMass c) (fun k => dyadic (1 + k)) n)) ∧
    (type_of% ((physical_shell_certificate d b c hb h0 hc).2))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact (h 0 0 (fun _ => 0) (by norm_num) (fun _ => le_rfl) summable_zero).1 0

def family : Registration arena (type_of% (@physical_shell_certificate)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_shell_certificate, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@physical_shell_certificate) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat.Physical.unit
  realizationName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat.Physical.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Physical
end Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DiscreteSpectralHeat
