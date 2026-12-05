import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.MomentMinors.MultibandCriticalSupport
import Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
import Reg.Support.SingleDependentReadout

/-! Source-bound audits for the sharp uniform support width. -/

namespace Reg.D5.S3.Analytic.MomentMinors.MultibandCriticalSupport

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.MomentMinors.MultibandProbePositivity
open _root_.D5.S3.Analytic.MomentMinors.MultibandCriticalSupport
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
  Law reading := ∀ {n : ℕ} (hn : 0 < n) {u : ℝ → ℂ} (_hu : MemLp u 2 volume)
    (_hU : 0 < normalization u) {L w b : ℝ} (_hL : 0 < L) (_hw : w ≤ L)
    (_hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (q : ℕ) (a : ℤ → ℂ) (_ha : ∀ j, (q : ℤ) < |j| → a j = 0)
    (_hconj : ∀ j, a (-j) = conj (a j)),
    (∀ t : Fin n → ℝ, (reading.readout () n u L q a t).PosSemidef) ↔
      (∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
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

private theorem no_positive_sections (reading : Realization signature) (h : arena.Law reading) :
    ¬ ∀ t : Fin 1 → ℝ, (reading.readout () 1 box 2 0 negativeCenter t).PosSemidef := by
  intro hall
  have hbox : 0 < normalization box := by rw [box_normalization]; norm_num
  have hsections := (@h 1 (by decide) box box_memLp hbox 2 1 0 (by norm_num) (by norm_num)
    box_support 0 negativeCenter negativeCenter_support negativeCenter_symmetry).mp hall
  have hsection := hsections (fun _ => 0) rfl
    (fun _ _ hij => (not_lt_of_ge (Subsingleton.elim _ _).ge hij).elim)
    (by simp)
  have hdiag := (hsection.diag_nonneg (i := 0))
  have hre := (Complex.nonneg_iff.mp hdiag).1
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
  apply no_positive_sections actual @all_probes_posSemidef_iff_bounded_patterns_at_critical_width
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

def source : Registration arena (type_of% @all_probes_posSemidef_iff_bounded_patterns_at_critical_width) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@all_probes_posSemidef_iff_bounded_patterns_at_critical_width, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@all_probes_posSemidef_iff_bounded_patterns_at_critical_width) (Realization signature) Unit Unit where
  unitName := `MultibandCriticalSupport.patterns.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.MultibandCriticalSupport.source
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
    owner := `D5.S3.Analytic.MomentMinors.MultibandCriticalSupport
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "arg", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace AboveSpacing

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℂ)
    (fun _ => ℝ → ℕ → (ℤ → ℂ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ u => @gram 2 u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law reading := ∀ {L w : ℝ} (_hL : 0 < L) (_hw : L < w),
    ∃ (u : ℝ → ℂ) (a : ℤ → ℂ),
      MemLp u 2 volume ∧ 0 < normalization u ∧
      (∀ᵐ x : ℝ, x ∉ Set.Icc 0 w → u x = 0) ∧ a 0 = 1 ∧
      (∀ j, (1 : ℤ) < |j| → a j = 0) ∧ (∀ j, a (-j) = conj (a j)) ∧
      (∀ p : Fin 2 → ℤ, p 0 = 0 → StrictMono p →
        (∀ i j : Fin 2, j.val = i.val + 1 → p j - p i ≤ (1 : ℤ) + 1) →
        (sectionMatrix a p).PosSemidef) ∧
      ∃ t : Fin 2 → ℝ, ¬ (reading.readout () () u L 1 a t).PosSemidef

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨u, a, _, _, _, _, _, _, _, t, ht⟩ :=
    @h 1 2 (by norm_num) (by norm_num)
  exact ht Matrix.PosSemidef.zero

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨u, a, _, _, _, _, _, _, _, t, ht⟩ :=
    @bounded_pattern_test_fails_above_spacing 1 2 (by norm_num) (by norm_num)
  refine ⟨(), (fun _ => 0), u, ?_⟩
  intro h
  have he := congrFun (congrFun (congrFun (congrFun h 1) 1) a) t
  change gram (fun _ => 0) 1 1 a t = gram u 1 1 a t at he
  apply ht
  rw [← he]
  have hzero : gram (fun _ => 0) 1 1 a t = 0 := by
    ext i j
    simp [gram, kernel, normalization]
  rw [hzero]
  exact Matrix.PosSemidef.zero

def source : Registration arena (type_of% @bounded_pattern_test_fails_above_spacing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bounded_pattern_test_fails_above_spacing, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@bounded_pattern_test_fails_above_spacing) (Realization signature) Unit Unit where
  unitName := `MultibandCriticalSupport.aboveSpacing.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.MultibandCriticalSupport.AboveSpacing.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => @gram 2 u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.MultibandCriticalSupport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "arg", "body", "arg", "arg", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AboveSpacing

end

end Reg.D5.S3.Analytic.MomentMinors.MultibandCriticalSupport
