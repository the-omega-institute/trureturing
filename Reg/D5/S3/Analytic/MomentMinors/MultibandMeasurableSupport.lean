import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.MomentMinors.MultibandMeasurableSupport
import Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the uniform measurable support criterion. -/

namespace Reg.D5.S3.Analytic.MomentMinors.MultibandMeasurableSupport

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.MomentMinors.MultibandMeasurableSupport
open _root_.D5.S3.Analytic.MomentMinors.MultibandProbePositivity
open _root_.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity (normalization)
open _root_.Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
  (box box_memLp box_normalization box_support)
open MeasureTheory
open scoped ComplexConjugate ComplexOrder

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ → ℂ)
    (fun n => ℝ → ℕ → (ℤ → ℂ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ)

private def actual : Realization signature :=
  realize signature (fun _ n u => @gram n u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law reading := ∀ {L : ℝ} (_hL : 0 < L) {S : Set ℝ} (_hS : NullMeasurableSet S volume),
    (∀ k : ℤ, k ≠ 0 → volume {x | x ∈ S ∧ x + (k : ℝ) * L ∈ S} = 0) ↔
      ∀ {n : ℕ} (hn : 0 < n) {u : ℝ → ℂ}, MemLp u 2 volume → 0 < normalization u →
        (∀ᵐ x : ℝ, x ∉ S → u x = 0) →
        ∀ (q : ℕ) (a : ℤ → ℂ), (∀ j, (q : ℤ) < |j| → a j = 0) →
          (∀ j, a (-j) = conj (a j)) →
          ((∀ t : Fin n → ℝ, (reading.readout () n u L q a t).PosSemidef) ↔
            ∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
              (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) →
                (sectionMatrix a p).PosSemidef)

private def negativeCenter (j : ℤ) : ℂ := if j = 0 then -1 else 0

private theorem negativeCenter_support (j : ℤ) (hj : (0 : ℤ) < |j|) :
    negativeCenter j = 0 := by
  rw [abs_pos] at hj
  simp [negativeCenter, hj]

private theorem negativeCenter_symmetry (j : ℤ) :
    negativeCenter (-j) = conj (negativeCenter j) := by
  by_cases h : j = 0 <;> simp [negativeCenter, h]

private theorem box_null_period_overlaps (k : ℤ) (hk : k ≠ 0) :
    volume {x : ℝ | x ∈ Set.Icc 0 1 ∧ x + (k : ℝ) * 2 ∈ Set.Icc 0 1} = 0 := by
  have hEmpty : {x : ℝ | x ∈ Set.Icc 0 1 ∧ x + (k : ℝ) * 2 ∈ Set.Icc 0 1} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    by_cases hkn : k < 0
    · have hcast : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith
    · have hcast : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith
  rw [hEmpty, measure_empty]

private theorem no_positive_sections (reading : Realization signature) (h : arena.Law reading) :
    ¬ ∀ t : Fin 1 → ℝ, (reading.readout () 1 box 2 0 negativeCenter t).PosSemidef := by
  intro hall
  have hbox : 0 < normalization box := by rw [box_normalization]; norm_num
  have hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc 0 1 → box x = 0 := by simpa using box_support
  have hsections := ((@h 2 (by norm_num) (Set.Icc 0 1)
    measurableSet_Icc.nullMeasurableSet).mp box_null_period_overlaps
    (n := 1) (u := box) (by decide) box_memLp hbox hsupp
    0 negativeCenter negativeCenter_support negativeCenter_symmetry).mp hall
  have hsection := hsections (fun _ => 0) rfl
    (fun _ _ hij => (not_lt_of_ge (Subsingleton.elim _ _).ge hij).elim)
    (by simp)
  have hre := (Complex.nonneg_iff.mp (hsection.diag_nonneg (i := 0))).1
  norm_num [sectionMatrix, negativeCenter] at hre

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  apply no_positive_sections rejected h
  intro t
  exact Matrix.PosSemidef.zero

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1, fun _ => 0, box, ?_⟩
  intro h
  apply no_positive_sections actual @uniform_bounded_patterns_iff_null_period_overlaps
  intro t
  have he := congrFun (congrFun (congrFun (congrFun h 2) 0) negativeCenter) t
  change gram (fun _ => 0) 2 0 negativeCenter t = gram box 2 0 negativeCenter t at he
  change (gram box 2 0 negativeCenter t).PosSemidef
  rw [← he]
  have hzero : gram (fun _ => 0) 2 0 negativeCenter t = 0 := by
    ext i j
    simp [gram, kernel, normalization]
  rw [hzero]
  exact Matrix.PosSemidef.zero

def source : Registration arena (type_of% @uniform_bounded_patterns_iff_null_period_overlaps) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_bounded_patterns_iff_null_period_overlaps, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@uniform_bounded_patterns_iff_null_period_overlaps) (Realization signature) Unit Unit where
  unitName := `MultibandMeasurableSupport.uniformCriterion.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.MultibandMeasurableSupport.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n u => @gram n u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.MultibandMeasurableSupport
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "arg", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.MomentMinors.MultibandMeasurableSupport
