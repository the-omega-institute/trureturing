import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.CayleyLaguerre.CosineJensenSecant
import Reg.Support.SingleDependentReadout

noncomputable section
open scoped Classical
open Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Zeros.Jensen.JensenPolynomialObstruction
open _root_.D5.S3.Weil.CayleyLaguerre.CosineJensenHeatObstruction
open _root_.D5.S3.Weil.CayleyLaguerre.CosineJensenSecant
open LeanInformationAudit

namespace Reg.D5.S3.Weil.CayleyLaguerre.CosineJensenSecant

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ[X]) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ p => decide (PolynomialHyperbolic p)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (c t : ℝ) (_hc : -Real.exp t ≤ c) (m : ℕ) (_hm : 0 < m)
    (_hcut : c * Real.cos (Real.pi / m) ^ m ≤ Real.exp t),
    R.readout () () (jensenPolynomial (cosineHeatJet c t) (m + 1) 0) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hn := h 1 0 (by norm_num) 1 (by omega)
    (by norm_num [Real.cos_pi, Real.exp_zero])
  change false = true at hn
  cases hn

private theorem actual_dependence : ObservationalDependence signature actual := by
  have hzero : ¬ PolynomialHyperbolic (0 : ℝ[X]) := by
    intro h
    have hn := h Complex.I (by simp)
    norm_num at hn
  have hone : PolynomialHyperbolic (1 : ℝ[X]) := by
    intro z hz
    simp at hz
  intro i
  refine ⟨(), (0 : ℝ[X]), (1 : ℝ[X]), ?_⟩
  simp [actual, realize, hzero, hone]

def family : Registration arena (type_of% @cosine_jensen_secant_hyperbolic) where
  actual := actual
  bridge := by simp only [arena, actual, realize, decide_eq_true_eq]
  variation := ⟨by
    intro c t hc m hm hcut
    exact decide_eq_true (cosine_jensen_secant_hyperbolic c t hc m hm hcut),
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosine_jensen_secant_hyperbolic) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.CayleyLaguerre.CosineJensenSecant.unit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.CosineJensenSecant.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p => decide (PolynomialHyperbolic p)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.CayleyLaguerre.CosineJensenSecant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

namespace Classification

def arena : Arena where
  signature := signature
  Law R := ∀ (c t : ℝ) (m : ℕ) (_hm : 0 < m),
    R.readout () () (jensenPolynomial (cosineHeatJet c t) (m + 1) 0) =
      decide (-Real.exp t ≤ c ∧ c * Real.cos (Real.pi / m) ^ m ≤ Real.exp t)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hn := h 0 0 1 (by omega)
  norm_num [rejected, realize, Real.exp_zero, Real.cos_pi] at hn

def family : Registration arena (type_of% @cosine_jensen_secant_iff) where
  actual := actual
  bridge := by simp only [arena, actual, realize, decide_eq_decide]
  variation := ⟨by
    intro c t m hm
    exact decide_eq_decide.mpr (cosine_jensen_secant_iff c t m hm),
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosine_jensen_secant_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.CayleyLaguerre.CosineJensenSecant.Classification.unit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.CosineJensenSecant.Classification.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p => decide (PolynomialHyperbolic p)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.CayleyLaguerre.CosineJensenSecant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end Classification

end Reg.D5.S3.Weil.CayleyLaguerre.CosineJensenSecant
