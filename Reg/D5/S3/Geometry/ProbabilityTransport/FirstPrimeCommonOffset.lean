import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset

/-! The common-offset region evaluated at a variable final time. -/

noncomputable section

open Real LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity (response sweptVertices)
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary (lower_boundary)
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset (commonOffsetRegion commonOffsetSet common_offset_eq)

namespace Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset

abbrev signature : Signature where
  Params := Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set (ℝ × ℝ)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p t₁ => commonOffsetRegion p.1 p.2.1 p.2.2.1 p.2.2.2 t₁)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {rates : Set ℝ} {a b d t₀ t₁ : ℝ},
    0 < d → 0 < t₀ → t₀ ≤ t₁ → log 2 < a*t₀ → b*(t₁+d) < log 3 →
    a ∈ rates → b ∈ rates → rates ⊆ Set.Icc a b →
    commonOffsetSet rates d t₀ t₁ = R.readout () ⟨a,b,d,t₀⟩ t₁

private theorem bridge : (type_of% @common_offset_eq) ↔ arena.Law actual := Iff.rfl

private def parameters : signature.Params := ⟨4/5, 9/10, 1/10, 1⟩

private theorem sample_bounds : ({4/5,9/10} : Set ℝ) ⊆ Set.Icc (4/5) (9/10) := by
  intro s hs
  rcases hs with rfl | rfl <;> norm_num

private theorem sample_identity (R : Realization signature) (h : arena.Law R) :
    commonOffsetSet ({4/5,9/10} : Set ℝ) (1/10) 1 1 =
      R.readout () parameters 1 :=
  h (rates := {4/5,9/10}) (a := 4/5) (b := 9/10) (d := 1/10) (t₀ := 1) (t₁ := 1)
    (by norm_num) (by norm_num) le_rfl (by linarith only [Real.log_two_lt_d9])
    (by linarith only [Real.log_three_gt_d9]) (by simp) (by simp) sample_bounds

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero : (0 : ℝ × ℝ) ∈ commonOffsetSet ({4/5,9/10} : Set ℝ) (1/10) 1 1 :=
    Set.mem_iUnion₂.mpr ⟨1, ⟨le_rfl, le_rfl⟩, subset_convexHull ℝ _ (Set.mem_insert 0 _)⟩
  rw [sample_identity rejected h] at hzero
  exact hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨parameters, 1, 21/20, ?_⟩
  intro eq
  have hi : i = () := Subsingleton.elim _ _
  subst i
  change commonOffsetRegion (4/5) (9/10) (1/10) 1 1 =
    commonOffsetRegion (4/5) (9/10) (1/10) 1 (21/20) at eq
  let fast := response (9/10) (1/10) (21/20)
  have hmem : fast ∈ commonOffsetRegion (4/5) (9/10) (1/10) 1 (21/20) :=
    Or.inr (Set.mem_iUnion₂.mpr ⟨21/20, ⟨by norm_num, le_rfl⟩, right_mem_segment ℝ _ _⟩)
  have hold := eq.symm ▸ hmem
  have hidentity := sample_identity actual (bridge.mp (@common_offset_eq))
  change commonOffsetSet ({4/5,9/10} : Set ℝ) (1/10) 1 1 =
    commonOffsetRegion (4/5) (9/10) (1/10) 1 1 at hidentity
  have hcommon := hidentity.symm ▸ hold
  obtain ⟨t, ht, htmem⟩ := Set.mem_iUnion₂.mp hcommon
  have ht1 : t = 1 := le_antisymm ht.2 ht.1
  subst t
  have hlower := lower_boundary (rates := {4/5,9/10}) (a := 4/5) (b := 9/10)
    (d := 1/10) (t₀ := 1) (t₁ := 1) (by norm_num) (by norm_num) le_rfl
    (by linarith only [Real.log_two_lt_d9]) (by linarith only [Real.log_three_gt_d9])
    (by simp) sample_bounds
  have hbound := (hlower.2.1 _ htmem).1.2
  have hlt : (response (9/10) (1/10) 1).1 < fast.1 := by
    change sinh ((9/10 : ℝ)*1-log 2) < sinh ((9/10 : ℝ)*(21/20)-log 2)
    exact sinh_strictMono (by linarith)
  exact (not_le_of_gt hlt) hbound

def source : Registration arena (type_of% @common_offset_eq) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@common_offset_eq), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_offset_eq) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset.source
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
    owner := `D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset
    definition := none
    coordinates := #[1, 2, 3, 4]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset
