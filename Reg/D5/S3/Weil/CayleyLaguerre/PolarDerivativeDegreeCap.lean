import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
import Reg.Support.SingleDependentReadout

/-! Scalar readout registrations for polar derivative degree caps. -/

noncomputable section
open scoped Classical
open Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Zeros.Jensen.JensenPolynomialObstruction
open _root_.D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane
open _root_.D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
open LeanInformationAudit

namespace Reg.D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap

private def Upper (P : ℂ[X]) : Prop := ∀ z : ℂ, P.eval z = 0 → 0 ≤ z.im

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ y => decide (0 ≤ y)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (-1 : ℝ), (1 : ℝ), ?_⟩
  norm_num [actual, realize]

def arena : Arena where
  signature := signature
  Law R := ∀ (P : ℂ[X]) (a : ℂ) (D : ℝ) (_hD : 0 < D) (_ha : a.im < 0)
    (_hd : (P.natDegree : ℝ) ≤ D) (_hP : Upper P),
    ∀ z : ℂ, Polynomial.eval z
      (Polynomial.C (D : ℂ) * P -
        (Polynomial.X - Polynomial.C a) * Polynomial.derivative P) = 0 →
      R.readout () () z.im = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hP : Upper X := by
    intro z hz
    have hz0 : z = 0 := by simpa using hz
    simp [hz0]
  have hz : (C (2 : ℂ) * X -
      (X - C (-Complex.I)) * (X : ℂ[X]).derivative).eval Complex.I = 0 := by
    simp <;> ring
  have hn := h X (-Complex.I) 2 (by norm_num) (by norm_num) (by norm_num)
    hP Complex.I hz
  change false = true at hn
  cases hn

def family : Registration arena (type_of% @polar_derivative_upper) where
  actual := actual
  bridge := by simp only [arena, actual, realize, decide_eq_true_eq, Upper]
  variation := ⟨by
    intro P a D hD ha hd hP z hz
    exact decide_eq_true (polar_derivative_upper P a D hD ha hd hP z hz),
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@polar_derivative_upper) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap.unit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => decide (0 ≤ y)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def equivalenceArena : Arena where
  signature := signature
  Law R := ∀ (p : ℝ[X]) (D : ℝ) (_hd : (p.natDegree : ℝ) ≤ D),
    PolynomialHyperbolic p ↔
      ∀ z : ℂ, (polarCompanion p (C (D⁻¹) * p.derivative)).eval z = 0 →
        R.readout () () z.im = true

private theorem rejected_equivalence_law : ¬ equivalenceArena.Law rejected := by
  intro h
  have hP : PolynomialHyperbolic X := by
    intro z hz
    have hz0 : z = 0 := by simpa using hz
    simp [hz0]
  have hz : (polarCompanion X (C ((2 : ℝ)⁻¹) * (X : ℝ[X]).derivative)).eval
      Complex.I = 0 := by
    norm_num [polarCompanion] <;> ring
  have hn := (h X 2 (by norm_num)).mp hP Complex.I hz
  change false = true at hn
  cases hn

def equivalenceFamily : Registration equivalenceArena
    (type_of% @hyperbolic_iff_normalized_polar_upper) where
  actual := actual
  bridge := by simp only [equivalenceArena, actual, realize, decide_eq_true_eq, Upper]
  variation := ⟨by
    intro p D hd
    simpa only [actual, realize, decide_eq_true_eq, Upper] using
      hyperbolic_iff_normalized_polar_upper p D hd,
    rejected, rejected_equivalence_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    equivalenceArena.Law actual rejected rejected_equivalence_law
  dependence := actual_dependence

def equivalenceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hyperbolic_iff_normalized_polar_upper) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap.equivalenceUnit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap.equivalenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨equivalenceArena⟩
  objectArena := .source ⟨equivalenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source equivalenceArena ⟨equivalenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => decide (0 ≤ y)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
#print axioms equivalenceFamily
#print axioms equivalenceRegistration

end Reg.D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
