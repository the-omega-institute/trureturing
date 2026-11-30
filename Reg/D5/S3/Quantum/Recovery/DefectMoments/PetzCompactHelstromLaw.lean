import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw

/-! Source-bound escape audits for PetzCompactHelstromLaw. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped CStarAlgebra ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

open _root_.D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalHelstromDensity (helstromGap)

namespace Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw

open _root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw


namespace HelstromTests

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
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef) (B : ℝ)
    (f : unitInterval → ℝ) (hf : Measurable f) :
    L.readout () () ((∫ x, f x ∂compactHelstromMeasure T R X B)) (∫ u in Icc (0 : ℝ) B, helstromGap T R X u * f (normalizedThreshold B u))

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
  exact h T hpos htr h0 h0 1 (fun _ => 0) measurable_const

def sourceRegistration : Registration arena.{u,v} (type_of% @_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_compactHelstromMeasure.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_compactHelstromMeasure.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    exact zero_ne_one (Eq.mp (congrFun h 0) rfl)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_compactHelstromMeasure.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_compactHelstromMeasure.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.HelstromTests.sourceRegistration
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
    owner := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HelstromTests


namespace HelstromResolvent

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
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef)
    {B : ℝ} (hB : 0 < B) (hDom : R ≤ B • X)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    L.readout () () ((∫ x : unitInterval, (1 + (t * B / (1 - t)) * (x : ℝ))⁻¹
        ∂compactHelstromMeasure T R X B)) ((1 - t) * (affineUmegakiLoss T R X t / t ^ 2))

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
  have hDom : (0 : Matrix n n ℂ) ≤ (1 : ℝ) • (0 : Matrix n n ℂ) := by rw [one_smul]
  have ht : (0 : ℝ) < 1/2 := by norm_num
  have ht1 : (1/2 : ℝ) < 1 := by norm_num
  exact h T hpos htr h0 h0 zero_lt_one hDom ht ht1

def sourceRegistration : Registration arena.{u,v} (type_of% @_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss_of_interior.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss_of_interior.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    exact zero_ne_one (Eq.mp (congrFun h 0) rfl)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss_of_interior.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss_of_interior.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.HelstromResolvent.sourceRegistration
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
    owner := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HelstromResolvent


namespace ThresholdIntegral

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
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef)
    {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) :
    L.readout () () ((∫ x : unitInterval, (1 + s * (x : ℝ))⁻¹ ∂compactHelstromMeasure T R X B)) (∫ u in Icc (0 : ℝ) B, helstromGap T R X u * (1 + s * (u / B))⁻¹)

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
  exact h T hpos htr h0 h0 zero_lt_one (s := 0) le_rfl

def sourceRegistration : Registration arena.{u,v} (type_of% @_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_threshold_integral.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_threshold_integral.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    exact zero_ne_one (Eq.mp (congrFun h 0) rfl)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_threshold_integral.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_threshold_integral.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.ThresholdIntegral.sourceRegistration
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
    owner := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThresholdIntegral


namespace PositiveResolvent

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
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef)
    {B : ℝ} (hB : 0 < B) (hDom : R ≤ B • X) (s : ℝ) (hs : 0 < s) :
    let t := s / (B + s)
    L.readout () () ((∫ x : unitInterval, (1 + s * (x : ℝ))⁻¹ ∂compactHelstromMeasure T R X B)) ((1 - t) * (affineUmegakiLoss T R X t / t ^ 2))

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
  have hDom : (0 : Matrix n n ℂ) ≤ (1 : ℝ) • (0 : Matrix n n ℂ) := by rw [one_smul]
  exact h T hpos htr h0 h0 zero_lt_one hDom 1 zero_lt_one

def sourceRegistration : Registration arena.{u,v} (type_of% @_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    exact zero_ne_one (Eq.mp (congrFun h 0) rfl)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.integral_resolvent_eq_affineUmegakiLoss.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.PositiveResolvent.sourceRegistration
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
    owner := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PositiveResolvent


namespace ThresholdCutoff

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
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef)
    {B u : ℝ} (hDom : R ≤ B • X) (hu : B ≤ u) : L.readout () () (helstromGap T R X u) (0)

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
  have hDom : (0 : Matrix n n ℂ) ≤ (1 : ℝ) • (0 : Matrix n n ℂ) := by rw [one_smul]
  exact h T hpos htr h0 h0 hDom le_rfl

def sourceRegistration : Registration arena.{u,v} (type_of% @_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.helstromGap_eq_zero_of_le.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.helstromGap_eq_zero_of_le.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    exact zero_ne_one (Eq.mp (congrFun h 0) rfl)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.helstromGap_eq_zero_of_le.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.helstromGap_eq_zero_of_le.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw.ThresholdCutoff.sourceRegistration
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
    owner := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThresholdCutoff

end Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw
