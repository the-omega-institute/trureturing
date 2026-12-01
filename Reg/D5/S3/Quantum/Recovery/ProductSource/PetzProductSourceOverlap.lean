import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Recovery.ProductSource.PetzProductSourceOverlap
import Reg.Support.SingleDependentReadout

/-! Source-bound readout for the two comparisons from one physical overlap. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)
open _root_.D5.S3.Quantum.Information.NMLWMeasuredFidelitySeparation (uhlmann)
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceRight)
open _root_.D5.S3.Quantum.Recovery.SpectralTransposeRecovery (spectralInverseSqrt)
open _root_.D5.S3.Quantum.Recovery.PetzProductSourceOverlap
open _root_.D5.S3.Quantum.Recovery.BKMFlagRefinement (partialTracePetz)
open scoped ComplexOrder Kronecker MatrixOrder

namespace Reg.D5.S3.Quantum.Recovery.ProductSource.PetzProductSourceOverlap

universe u v

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × ℝ) (fun _ => (ℝ × ℝ) → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law read := ∀ {R : Type u} {E : Type v}
      [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]
      (P Q : Matrix R R ℂ) (κ : Matrix E E ℂ) (σ : Matrix (R × E) (R × E) ℂ),
      P.PosSemidef → P.trace = 1 → Q.PosDef → κ.PosDef → κ.trace = 1 →
      σ.PosSemidef → partialTraceRight σ = Q →
      let τ := P ⊗ₖ κ
      let z := (τ * cfc Real.sqrt σ * spectralInverseSqrt (Q ⊗ₖ κ)).trace
      read.readout () ()
        (traceNorm (τ - partialTracePetz σ P) ^ 2, ‖z‖)
        (4 * (1 - ‖z‖ ^ 2), uhlmann τ (partialTracePetz σ P))

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  classical
  intro bad
  let R := ULift.{u} Unit
  let E := ULift.{v} Unit
  have hp : (1 : Matrix R R ℂ).trace = 1 := by simp [R]
  have hk : (1 : Matrix E E ℂ).trace = 1 := by simp [E]
  have hm : partialTraceRight (1 : Matrix (R × E) (R × E) ℂ) = 1 := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [partialTraceRight, E]
  exact @bad R E _ _ _ _ 1 1 1 1 Matrix.PosSemidef.one hp Matrix.PosDef.one
    Matrix.PosDef.one hk Matrix.PosSemidef.one hm

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0, 0), (1, 0), ?_⟩
  intro he
  have h := congrFun he (0, 0)
  norm_num [actual, realize] at h

def family : Registration arena.{u,v} (type_of% @ordinaryPetz_trace_bound.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ordinaryPetz_trace_bound.{u,v}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@ordinaryPetz_trace_bound.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.PetzProductSourceOverlap.ordinaryPetz_trace_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProductSource.PetzProductSourceOverlap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Recovery.ProductSource.PetzProductSourceOverlap
