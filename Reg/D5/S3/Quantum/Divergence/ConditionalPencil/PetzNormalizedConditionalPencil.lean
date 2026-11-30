import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil

/-! Source-bound escape audits for PetzNormalizedConditionalPencil. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped CStarAlgebra ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

open _root_.PetzFilledConditionalResolvent (filledRight pencil)
open _root_.PetzFilledPencilTail (residual squareIntegrand)
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceRight)
open scoped Kronecker

namespace Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil

open _root_.PetzNormalizedConditionalPencil


namespace NormalizedSquare

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {a : Type u} {e : Type v} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e]
    {X R : Matrix (a × e) (a × e) ℂ}
    (hX : X.PosSemidef) (hR : R.PosSemidef) {B v : ℝ}
    (hB : 1 ≤ B) (hDom : R ≤ B • X) (hv : 0 ≤ v),
    let Y := retainedReference hX
    let G := R - X
    let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
    let A := pencil Y (filledRight hX.isHermitian) v
    let C := pencil Z G v
    let U := normalizedOperator hX.isHermitian Y G Z B v
    let z := normalizedResidual hX.isHermitian Y G Z v
    0 ≤ A + C ∧ A + C ≤ B • A ∧ 0 ≤ U ∧ U ≤ 1 ∧
      L.readout () () (‖WithLp.toLp 2 z‖ ^ 2) (squareIntegrand hX.isHermitian Y G Z 0 v) ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        (1 - t) • A ≤ A + t • C ∧
        squareIntegrand hX.isHermitian Y G Z t v =
          (1 - t)⁻¹ * RHLinalg.hermForm (1 + (t * B / (1 - t)) • U)⁻¹ z

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let a := ULift.{u} Unit
  let e := ULift.{v} Unit
  let X : Matrix (a × e) (a × e) ℂ := 0
  have h0 : X.PosSemidef := Matrix.PosSemidef.zero
  have hdom : X ≤ (1 : ℝ) • X := by rw [one_smul]
  exact (h h0 h0 (v := 0) le_rfl hdom le_rfl).2.2.2.2.1

def sourceRegistration : Registration arena.{u,v} (type_of% @_root_.PetzNormalizedConditionalPencil.physical_normalized_square.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.PetzNormalizedConditionalPencil.physical_normalized_square.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    exact one_ne_zero (Eq.mp (congrFun h 0) rfl)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.PetzNormalizedConditionalPencil.physical_normalized_square.{u,v}) (Realization signature) Unit Unit where
  unitName := `PetzNormalizedConditionalPencil.physical_normalized_square.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil.NormalizedSquare.sourceRegistration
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
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn",
        "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormalizedSquare


namespace ResidualMass

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {X Y G Z : Matrix n n ℂ} (hX : X.IsHermitian)
    {v : ℝ} (hA : (pencil Y (filledRight hX) v).PosSemidef),
    L.readout () () (‖WithLp.toLp 2 (normalizedResidual hX Y G Z v)‖ ^ 2) (squareIntegrand hX Y G Z 0 v)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  have hX : (0 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_zero
  have hA : (pencil (1 : Matrix n n ℂ) (filledRight hX) 0).PosSemidef :=
    (PetzFilledConditionalResolvent.pencil_posDef Matrix.PosSemidef.zero Matrix.PosDef.one le_rfl).posSemidef
  exact h (G := 0) (Z := 0) hX hA

def sourceRegistration : Registration arena.{u} (type_of% @_root_.PetzNormalizedConditionalPencil.norm_normalizedResidual_sq.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.PetzNormalizedConditionalPencil.norm_normalizedResidual_sq.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    exact one_ne_zero (Eq.mp (congrFun h 0) rfl)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.PetzNormalizedConditionalPencil.norm_normalizedResidual_sq.{u}) (Realization signature) Unit Unit where
  unitName := `PetzNormalizedConditionalPencil.norm_normalizedResidual_sq.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil.ResidualMass.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResidualMass


namespace PencilCongruence

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {X Y G Z : Matrix n n ℂ} (hX : X.IsHermitian) {B v : ℝ}
    (hB : 0 < B) (hA : (pencil Y (filledRight hX) v).PosDef)
    (hEnd : 0 ≤ pencil Y (filledRight hX) v + pencil Z G v)
    (hUpper : pencil Y (filledRight hX) v + pencil Z G v ≤
      B • pencil Y (filledRight hX) v),
    let U := normalizedOperator hX Y G Z B v
    let z := normalizedResidual hX Y G Z v
    0 ≤ U ∧ U ≤ 1 ∧ ∀ t : ℝ, 0 ≤ t → t < 1 →
      L.readout () () (squareIntegrand hX Y G Z t v) ((1 - t)⁻¹ * RHLinalg.hermForm (1 + (t * B / (1 - t)) • U)⁻¹ z)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  have hX : (0 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_zero
  have hA : (pencil (1 : Matrix n n ℂ) (filledRight hX) 0).PosDef :=
    PetzFilledConditionalResolvent.pencil_posDef Matrix.PosSemidef.zero Matrix.PosDef.one le_rfl
  have hC : pencil (0 : Matrix n n ℂ) 0 0 = 0 := by simp [pencil]
  have hlo : 0 ≤ pencil (1 : Matrix n n ℂ) (filledRight hX) 0 + pencil 0 0 0 := by
    rw [hC, add_zero]
    exact hA.posSemidef.nonneg
  have hhi : pencil (1 : Matrix n n ℂ) (filledRight hX) 0 + pencil 0 0 0 ≤
      (1 : ℝ) • pencil (1 : Matrix n n ℂ) (filledRight hX) 0 := by rw [hC, add_zero, one_smul]
  exact (h hX zero_lt_one hA hlo hhi).2.2 0 le_rfl zero_lt_one

def sourceRegistration : Registration arena.{u} (type_of% @_root_.PetzNormalizedConditionalPencil.normalized_square.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.PetzNormalizedConditionalPencil.normalized_square.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    exact one_ne_zero (Eq.mp (congrFun h 0) rfl)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.PetzNormalizedConditionalPencil.normalized_square.{u}) (Realization signature) Unit Unit where
  unitName := `PetzNormalizedConditionalPencil.normalized_square.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil.PencilCongruence.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PencilCongruence


namespace PhysicalSupport

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ a : Type u, Type v)
    (fun p => ((p.1 × p.2) × (p.1 × p.2)) → ℂ)
    (fun p => (((p.1 × p.2) × (p.1 × p.2)) → ℂ) → Prop)

private def actual : Realization signature.{u,v} :=
  realize signature.{u,v} (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u,v} :=
  realize signature.{u,v} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law L := ∀ {a : Type u} {e : Type v} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e]
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (_ : R.PosSemidef) {B v : ℝ}
    (_ : R ≤ B • X) (_ : 0 ≤ v),
    let Y := retainedReference hX
    let G := R - X
    let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
    let P := physicalProjection hX
    P.IsHermitian ∧ P * P = P ∧
      L.readout () ⟨a, e⟩ (P *ᵥ residual hX.isHermitian Y G Z v)
        (residual hX.isHermitian Y G Z v) ∧
      P *ᵥ normalizedResidual hX.isHermitian Y G Z v =
        normalizedResidual hX.isHermitian Y G Z v ∧
      Commute P (normalizedOperator hX.isHermitian Y G Z B v)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let a := ULift.{u} Unit
  let e := ULift.{v} Unit
  let X : Matrix (a × e) (a × e) ℂ := 0
  have hX : X.PosSemidef := Matrix.PosSemidef.zero
  have hDom : X ≤ (1 : ℝ) • X := by rw [one_smul]
  exact (h hX hX (v := 0) hDom le_rfl).2.2.1

def sourceRegistration : Registration arena.{u,v} (type_of% @physical_projection_reduces.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_projection_reduces.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} Unit, ULift.{v} Unit⟩, 0, (fun _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun he ((⟨()⟩, ⟨()⟩), (⟨()⟩, ⟨()⟩))
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@physical_projection_reduces.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `PetzNormalizedConditionalPencil.physical_projection_reduces.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil.PhysicalSupport.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PhysicalSupport

end Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzNormalizedConditionalPencil
