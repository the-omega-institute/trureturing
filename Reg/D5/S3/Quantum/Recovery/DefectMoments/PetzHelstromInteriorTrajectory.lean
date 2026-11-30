import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory

/-! Source-bound escape audits for PetzHelstromInteriorTrajectory. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped CStarAlgebra ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

open _root_.D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalHelstromDensity (helstromGap)

namespace Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory

open _root_.D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory


namespace InteriorTrajectory

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} {k : Type v} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (htr : ∀ X, (T X).trace = X.trace)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hin : ∀ v, σ *ᵥ v = 0 → ρ *ᵥ v = 0)
    (hout : ∀ v, T σ *ᵥ v = 0 → T ρ *ᵥ v = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    let ρt := (1 - t) • σ + t • ρ
    IntegrableOn (fun u => helstromGap T ρ σ u / (1 - t + t * u)) (Ioi 0) ∧
    L.readout () () (((ρt * (CFC.log ρt - CFC.log σ)).trace.re -
      (T ρt * (CFC.log (T ρt) - CFC.log (T σ))).trace.re) / t ^ 2) (∫ u in Ioi (0 : ℝ), helstromGap T ρ σ u / (1 - t + t * u))

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let n := ULift.{u} Empty
  let k := ULift.{v} Empty
  let T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ := 0
  have hpos (A : Matrix n n ℂ) (_ : A.PosSemidef) : (T A).PosSemidef :=
    Matrix.PosSemidef.zero
  have htr (A : Matrix n n ℂ) : (T A).trace = A.trace := by
    simp [T, Matrix.trace]
  have h0 : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have ht : (0 : ℝ) < 1/2 := by norm_num
  have ht1 : (1/2 : ℝ) < 1 := by norm_num
  exact (h T hpos htr h0 h0 (fun _ hw => hw) (fun _ hw => hw) ht ht1).2

def sourceRegistration : Registration arena.{u,v} (type_of% @_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory.relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory.relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    exact zero_ne_one (Eq.mp (congrFun h 0) rfl)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory.relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory.relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory.InteriorTrajectory.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InteriorTrajectory

end Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory
