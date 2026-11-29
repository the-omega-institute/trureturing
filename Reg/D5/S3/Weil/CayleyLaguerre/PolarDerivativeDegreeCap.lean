import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
import Reg.Support.SingleDependentReadout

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
    (fun _ => ℂ[X]) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ P => decide (Upper P)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature actual := by
  have hzero : ¬ Upper 0 := by
    intro h
    have hn := h (-Complex.I) (by simp)
    norm_num at hn
  have hone : Upper 1 := by intro z hz; simp at hz
  intro i
  refine ⟨(), (0 : ℂ[X]), (1 : ℂ[X]), ?_⟩
  simp [actual, realize, hzero, hone]

def arena : Arena where
  signature := signature
  Law R := ∀ (P : ℂ[X]) (a : ℂ) (D : ℝ) (_hD : 0 < D) (_ha : a.im < 0)
    (_hd : (P.natDegree : ℝ) ≤ D) (_hP : Upper P),
    R.readout () () (C (D : ℂ) * P - (X - C a) * P.derivative) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hP : Upper 1 := by intro z hz; simp at hz
  have hn := h 1 (-Complex.I) 1 (by norm_num) (by norm_num) (by simp) hP
  change false = true at hn
  cases hn

def family : Registration arena (type_of% @polar_derivative_upper) where
  actual := actual
  bridge := by simp only [arena, actual, realize, decide_eq_true_eq, Upper]
  variation := ⟨by
    intro P a D hD ha hd hP
    exact decide_eq_true (polar_derivative_upper P a D hD ha hd hP),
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
  readout := some (realize signature (fun _ _ P => decide (Upper P)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def equivalenceArena : Arena where
  signature := signature
  Law R := ∀ (p : ℝ[X]) (D : ℝ) (_hD : 0 < D) (_hd : (p.natDegree : ℝ) ≤ D),
    PolynomialHyperbolic p ↔
      R.readout () () (polarCompanion p (C (D⁻¹) * p.derivative)) = true

private theorem rejected_equivalence_law : ¬ equivalenceArena.Law rejected := by
  intro h
  have hP : PolynomialHyperbolic 1 := by intro z hz; simp at hz
  have hn := (h 1 1 (by norm_num) (by simp)).mp hP
  change false = true at hn
  cases hn

def equivalenceFamily : Registration equivalenceArena
    (type_of% @hyperbolic_iff_normalized_polar_upper) where
  actual := actual
  bridge := by simp only [equivalenceArena, actual, realize, decide_eq_true_eq, Upper]
  variation := ⟨by
    intro p D hD hd
    simpa only [actual, realize, decide_eq_true_eq, Upper] using
      hyperbolic_iff_normalized_polar_upper p D hD hd,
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
  readout := some (realize signature (fun _ _ P => decide (Upper P)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
#print axioms equivalenceFamily
#print axioms equivalenceRegistration

end Reg.D5.S3.Weil.CayleyLaguerre.PolarDerivativeDegreeCap
