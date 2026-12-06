import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.CayleyLaguerre.CosineJensenAllDegree
import Reg.Support.SingleDependentReadout

/-! Boolean observations of the complete cosine Jensen tower. -/

noncomputable section
open scoped Classical
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Zeros.Jensen.JensenPolynomialObstruction
open _root_.D5.S3.Weil.CayleyLaguerre.CosineJensenHeatObstruction
open _root_.D5.S3.Weil.CayleyLaguerre.CosineJensenAllDegree
open LeanInformationAudit

namespace Reg.D5.S3.Weil.CayleyLaguerre.CosineJensenAllDegree

abbrev State := ℝ × ℝ

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => State) (fun _ => Bool)

def tower (x : State) : Prop := ∀ m : ℕ, 0 < m →
  PolynomialHyperbolic (jensenPolynomial (cosineHeatJet x.1 x.2) (m + 1) 0)

def actual : Realization signature :=
  realize signature (fun _ _ x => decide (tower x)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ c t : ℝ, R.readout () () (c, t) = decide (|c| ≤ Real.exp t)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hn := h 0 0
  norm_num [rejected, realize, Real.exp_zero] at hn

private theorem actual_dependence : ObservationalDependence signature actual := by
  have hgood : tower (0, 0) :=
    (all_shift_zero_cosine_jensen_iff 0 0).mpr (by norm_num)
  have hbad : ¬ tower (2, 0) := by
    intro h
    have hn := (all_shift_zero_cosine_jensen_iff 2 0).mp h
    norm_num at hn
  intro i
  refine ⟨(), (0, 0), (2, 0), ?_⟩
  simp [actual, realize, hgood, hbad]

def family : Registration arena (type_of% @all_shift_zero_cosine_jensen_iff) where
  actual := actual
  bridge := by
    constructor
    · intro h c t
      exact decide_eq_decide.mpr (h c t)
    · intro h c t
      exact decide_eq_decide.mp (h c t)
  variation := ⟨by
    intro c t
    exact decide_eq_decide.mpr (all_shift_zero_cosine_jensen_iff c t),
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@all_shift_zero_cosine_jensen_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.CayleyLaguerre.CosineJensenAllDegree.unit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.CosineJensenAllDegree.family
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
    (fun _ _ x => decide (tower x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.CayleyLaguerre.CosineJensenAllDegree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end Reg.D5.S3.Weil.CayleyLaguerre.CosineJensenAllDegree
