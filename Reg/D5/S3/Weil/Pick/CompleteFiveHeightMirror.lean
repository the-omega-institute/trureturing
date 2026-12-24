import D5.S3.Weil.Pick.CompleteFiveHeightMirror
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The complete finite-measure and complex-node source family. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Weil.Pick.CompleteFiveHeightMirror

open _root_.D5.S3.Weil.Pick.CompleteFiveHeightMirror
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped ComplexOrder

abbrev signature : Signature where
  Params := Σ _ : ℝ, Measure ℝ
  State _ := Fin 5 → ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p e => quadratic (completeGram p.1 p.2 e)) (fun e => nomatch e)

def zeroed : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (beta : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (e : Fin 5 → ℂ),
    μ.real univ ≤ 1 → (∀ j, |(e j).im| ≤ 3 / 10000) →
      R.readout () ⟨beta, μ⟩ e ≤ -57119188081 / 48443850000 ∧
        ¬ (completeGram beta μ e).PosSemidef

private theorem rejected_law : ¬ arena.Law zeroed := by
  intro h
  have he : ∀ j : Fin 5, |((0 : Fin 5 → ℂ) j).im| ≤ 3 / 10000 := by
    intro j
    norm_num
  have hh := (h 0 0 0 (by simp) he).1
  change (0 : ℝ) ≤ -57119188081 / 48443850000 at hh
  norm_num at hh

set_option maxRecDepth 8192 in
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0, 0⟩, 0, (fun _ => Complex.I), ?_⟩
  intro h
  change quadratic (completeGram 0 0 0) =
    quadratic (completeGram 0 0 (fun _ => Complex.I)) at h
  have hd : quadratic (completeGram 0 0 (fun _ => Complex.I)) -
      quadratic (completeGram 0 0 0) = -2018750 / 507 + 15212008 / 845 -
        107695610 / 3549 + 133865336 / 5915 - 3196655 / 507 := by
    simp only [completeGram, quadratic, Matrix.add_apply, Complex.add_re,
      mul_add, Finset.sum_add_distrib, integral_zero_measure]
    norm_num [nodalError, weight, height, Fin.sum_univ_succ,
      Complex.star_def, Complex.div_re, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im]
  rw [h, sub_self] at hd
  norm_num at hd

private theorem sensitive : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨zeroed, ?_, ?_⟩
    · intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · constructor
      · funext e
        exact isEmptyElim e
      · exact rejected_law
  · intro e
    exact isEmptyElim e

def family : Registration arena (type_of% five_height_complete_obstruction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨five_height_complete_obstruction, zeroed, rejected_law⟩
  sensitivity := sensitive
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    five_height_complete_obstruction (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Pick.CompleteFiveHeightMirror.five_height_complete_obstruction.__information_unit
  realizationName := `Reg.D5.S3.Weil.Pick.CompleteFiveHeightMirror.family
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
    (fun _ p e => quadratic (completeGram p.1 p.2 e)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Pick.CompleteFiveHeightMirror
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  familyRecord := none
  continuation := .unknown
  options := #[]

end Reg.D5.S3.Weil.Pick.CompleteFiveHeightMirror
