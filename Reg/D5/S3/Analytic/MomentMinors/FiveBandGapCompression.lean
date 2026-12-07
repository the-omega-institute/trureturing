import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.MomentMinors.FiveBandGapCompression
import Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for the finite positivity criterion without isolated unit gaps. -/

namespace Reg.D5.S3.Analytic.MomentMinors.FiveBandGapCompression

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.MomentMinors.MultibandProbePositivity
open _root_.D5.S3.Analytic.MomentMinors.FiveBandGapCompression
open _root_.D5.S3.Analytic.MomentMinors.FiveBandFourProbeSharpSymbol (attainingCoefficients)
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
    (_hU : 0 < normalization u) {L w b : ℝ} (_hL : 0 < L) (_hw : w < L)
    (_hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    {x r : ℝ} (_hx : 0 ≤ x) (_hxr : x ≤ r),
    let a := attainingCoefficients x r
    (∀ t : Fin n → ℝ, (reading.readout () n u L 2 a t).PosSemidef) ↔
      (∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
        (∀ k, k + 1 < n → successiveGap p k ≤ 2) →
        (∀ k, successiveGap p k = 1 → belongsToUnitPair (successiveGap p) k) →
        (sectionMatrix a p).PosSemidef)

private theorem no_positive_sections (reading : Realization signature) (h : arena.Law reading) :
    ¬ ∀ t : Fin 2 → ℝ, (reading.readout () 2 box 2 2 (attainingCoefficients 0 2) t).PosSemidef := by
  intro hall
  have hbox : 0 < normalization box := by rw [box_normalization]; norm_num
  have hsections := (@h 2 (by decide) box box_memLp hbox 2 1 0 (by norm_num) (by norm_num)
    box_support 0 2 (by norm_num) (by norm_num)).mp hall
  let p : Fin 2 → ℤ := fun i => 2 * i.val
  have hp : StrictMono p := by
    intro i j hij
    have hijval : i.val < j.val := hij
    dsimp [p]
    omega
  have hgap (k : ℕ) (hk : k + 1 < 2) : successiveGap p k = 2 := by
    have : k = 0 := by omega
    subst k
    norm_num [successiveGap, p]
  have hsection := hsections p rfl hp (fun k hk => (hgap k hk).le) (by
    intro k hk
    by_cases hb : k + 1 < 2
    · have hh := hgap k hb
      omega
    · simp [successiveGap, hb] at hk)
  have hform := hsection.dotProduct_mulVec_nonneg (fun _ => 1)
  have hre := (Complex.nonneg_iff.mp hform).1
  norm_num [Matrix.mulVec, dotProduct, sectionMatrix, attainingCoefficients, p,
    Fin.sum_univ_two, Complex.add_re] at hre

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact no_positive_sections rejected h (fun _ => Matrix.PosSemidef.zero)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨2, fun _ => 0, box, ?_⟩
  intro h
  apply no_positive_sections actual @all_probes_posSemidef_iff_no_isolated_unit_gap
  intro t
  have he := congrFun (congrFun (congrFun (congrFun h 2) 2) (attainingCoefficients 0 2)) t
  change gram (fun _ => 0) 2 2 (attainingCoefficients 0 2) t =
    gram box 2 2 (attainingCoefficients 0 2) t at he
  change (gram box 2 2 (attainingCoefficients 0 2) t).PosSemidef
  rw [← he]
  have hzero : gram (fun _ => 0) 2 2 (attainingCoefficients 0 2) t = 0 := by
    ext i j
    simp [gram, kernel, normalization]
  rw [hzero]
  exact Matrix.PosSemidef.zero

def source : Registration arena (type_of% @all_probes_posSemidef_iff_no_isolated_unit_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@all_probes_posSemidef_iff_no_isolated_unit_gap, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@all_probes_posSemidef_iff_no_isolated_unit_gap) (Realization signature) Unit Unit where
  unitName := `FiveBandGapCompression.patterns.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.FiveBandGapCompression.source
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
    owner := `D5.S3.Analytic.MomentMinors.FiveBandGapCompression
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "arg", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.MomentMinors.FiveBandGapCompression
