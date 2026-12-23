import D5.S3.Quantum.Analysis.NullConeGravity.VorticityVarianceThreshold
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! The variance threshold depends on the quadratic mode uncertainty predicate. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.VorticityVarianceThreshold
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.VorticityVarianceThreshold

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ)
    (fun _ => (ℕ → ℝ) → (ℕ → ℝ) → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ b => uncertainty b) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let law : ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop := R.readout () ()
    ∀ b s t : ℝ, 0 < b →
      ((∃ a v : ℕ → ℝ, law b a v ∧ Summable (weighted s a) ∧ Summable (weighted t v)) ↔
        s+t < -3) ∧
      (s+t < -3 → law b (balanced b s t) (balanced b t s) ∧
        Summable (weighted s (balanced b s t)) ∧
        Summable (weighted t (balanced b t s)) ∧
        ∀ n, 4 * balanced b s t n * balanced b t s n = b^2 * frequency n^4)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hlaw := (h 1 0 0 (by norm_num)).1
  have zeroSeries : Summable (weighted 0 (fun _ => 0)) := by
    have hzero : weighted 0 (fun _ => 0) = (fun _ : ℕ => (0 : ℝ)) := by
      funext n
      simp [weighted]
    rw [hzero]
    exact summable_zero
  have contradiction := hlaw.1 ⟨fun _ => 0, fun _ => 0, trivial, zeroSeries, zeroSeries⟩
  norm_num at contradiction

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hlaw : uncertainty 0 (fun _ => 0) (fun _ => 0) =
      uncertainty 1 (fun _ => 0) (fun _ => 0) :=
    congrFun (congrFun h (fun _ : ℕ => (0 : ℝ))) (fun _ : ℕ => (0 : ℝ))
  have hzero : uncertainty 0 (fun _ => 0) (fun _ => 0) := by simp [uncertainty]
  have hone := hlaw.mp hzero
  have hbad := (hone 0).2.2
  norm_num [frequency] at hbad

def source : Registration arena (type_of% @variance_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@variance_threshold, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@variance_threshold) (Realization signature) Unit Unit where
  unitName :=
    Lean.Name.str ``variance_threshold "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b => uncertainty b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.VorticityVarianceThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.VorticityVarianceThreshold
