import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
import D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveStability

/-! A source-bound height readout for the two active first-prime responses. -/

noncomputable section

open Real LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity

namespace Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity

abbrev signature : Signature where
  Params := Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p t => chordHeight p.1 p.2.1 p.2.2.1 p.2.2.2 t)
    (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b d t x : ℝ}, 0 < a → a < b → 0 < d → 0 < t →
    log 2 < a*t → b*(t+d) < log 3 →
    sinh (a*t-log 2) < x → x < sinh (b*t-log 2) →
    let read := fun v => R.readout () ⟨a,b,d,x⟩ v
    deriv read t < 0

private theorem bridge : (type_of% @derivative_neg) ↔ arena.Law actual := Iff.rfl

private def sampleAbscissa : ℝ :=
  (sinh ((4/5) * 1 - log 2) + sinh ((9/10) * 1 - log 2))/2

private theorem sample_bracket :
    sinh ((4/5) * 1 - log 2) < sampleAbscissa ∧
    sampleAbscissa < sinh ((9/10) * 1 - log 2) := by
  have h := Real.sinh_strictMono (show (4/5 : ℝ)*1-log 2 < (9/10)*1-log 2 by linarith)
  unfold sampleAbscissa
  constructor <;> linarith

private theorem sample_law (R : Realization signature) (h : arena.Law R) :
    deriv (fun v => R.readout () ⟨4/5,9/10,1/10,sampleAbscissa⟩ v) 1 < 0 := by
  exact h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [Real.log_two_lt_d9]) (by linarith only [Real.log_three_gt_d9])
    sample_bracket.1 sample_bracket.2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := sample_law rejected h
  simpa [rejected,realize] using hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  by_contra! h
  let p : signature.Params := ⟨4/5,9/10,1/10,sampleAbscissa⟩
  have eq : (fun t => actual.readout () p t) = fun _ => actual.readout () p 0 := by
    funext t
    have hi : i = () := Subsingleton.elim _ _
    simpa [hi] using h p t 0
  have hs : deriv (fun t => actual.readout () p t) 1 < 0 :=
    sample_law actual (bridge.mp (@derivative_neg))
  rw [eq,deriv_const] at hs
  exact lt_irrefl _ hs

def source : Registration arena (type_of% @derivative_neg) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@derivative_neg), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@derivative_neg) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "value", "body"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
