import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate
import D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint

/-! The certified readout region evaluated at a variable final time. -/

noncomputable section

open Real Set LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
  (response sweptVertices startVertices)
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset
  (commonOffsetSet commonOffsetRegion common_offset_eq)
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate
  (certificateRegion exactly_two)
open _root_.D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
  (midpoint_sinh)

namespace Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate

private def hyperbolaForm (d x y : ℝ) : ℝ :=
  (y - cosh d * x)^2 - sinh d^2 * x^2

private theorem hyperbola_form_sinh (d t c : ℝ) :
    hyperbolaForm d (c * sinh t) (c * sinh (t+d)) = c^2 * sinh d^2 := by
  unfold hyperbolaForm
  rw [Real.sinh_add]
  calc
    _ = c^2 * sinh d^2 * (cosh t^2 - sinh t^2) := by ring
    _ = _ := by rw [cosh_sq_sub_sinh_sq, mul_one]

abbrev signature : Signature where
  Params := Σ _ : Set ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set (ℝ × ℝ)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p t₁ => certificateRegion p.1 p.2.1 p.2.2.1 p.2.2.2 t₁)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {rates : Set ℝ} {a b d t₀ t₁ : ℝ},
    0 < d → 0 < t₀ → t₀ ≤ t₁ → log 2 < a*t₀ → b*(t₁+d) < log 3 →
    a ∈ rates → b ∈ rates → rates ⊆ Icc a b →
    convexHull ℝ (sweptVertices rates d t₀ t₁) \ commonOffsetSet rates d t₀ t₁ =
      R.readout () ⟨rates,b,d,t₀⟩ t₁

private theorem bridge : (type_of% @exactly_two) ↔ arena.Law actual := Iff.rfl

private def δ : ℝ := 1/20
private def τ₀ : ℝ := log 2 + δ
private def τ₁ : ℝ := log 2 + 3*δ
private def rates : Set ℝ := {1}
private def parameters : signature.Params := ⟨rates,1,δ,τ₀⟩
private def reading : ℝ × ℝ := (cosh δ * sinh (2*δ), cosh δ * sinh (3*δ))

private theorem δ_pos : 0 < δ := by norm_num [δ]
private theorem τ₀_pos : 0 < τ₀ := add_pos (log_pos (by norm_num)) δ_pos
private theorem τ_order : τ₀ ≤ τ₁ := by unfold τ₀ τ₁; linarith [δ_pos]
private theorem window_lo : log 2 < (1 : ℝ)*τ₀ := by unfold τ₀; linarith [δ_pos]
private theorem window_hi : (1 : ℝ)*(τ₁+δ) < log 3 := by
  unfold τ₁ δ
  linarith only [Real.log_two_lt_d9,Real.log_three_gt_d9]
private theorem rates_in : (1 : ℝ) ∈ rates := rfl
private theorem rates_sub : rates ⊆ Icc (1 : ℝ) 1 := by simp [rates]

private theorem reading_sweep : reading ∈ convexHull ℝ (sweptVertices rates δ τ₀ τ₁) := by
  have h0 : response 1 δ τ₀ ∈ sweptVertices rates δ τ₀ τ₁ :=
    mem_insert_of_mem _ ⟨1,rates_in,τ₀,⟨le_rfl,τ_order⟩,rfl⟩
  have h1 : response 1 δ τ₁ ∈ sweptVertices rates δ τ₀ τ₁ :=
    mem_insert_of_mem _ ⟨1,rates_in,τ₁,⟨τ_order,le_rfl⟩,rfl⟩
  have hm := segment_subset_convexHull (𝕜 := ℝ) h0 h1
    (lineMap_mem_segment ℝ (response 1 δ τ₀) (response 1 δ τ₁)
      (show (1/2 : ℝ) ∈ Icc 0 1 from by norm_num))
  have he : AffineMap.lineMap (response 1 δ τ₀) (response 1 δ τ₁) (1/2 : ℝ) = reading := by
    rw [AffineMap.lineMap_apply_module]
    have hsub : 2*δ-δ = δ := by ring
    have hadd : 2*δ+δ = 3*δ := by ring
    have hsub' : 3*δ-δ = 2*δ := by ring
    have hadd' : 3*δ+δ = 4*δ := by ring
    have hmid := midpoint_sinh δ (2*δ)
    have hmid' := midpoint_sinh δ (3*δ)
    rw [hsub,hadd] at hmid
    rw [hsub',hadd'] at hmid'
    apply Prod.ext
    · change (1 - 1/2)*(response 1 δ τ₀).1 + (1/2)*(response 1 δ τ₁).1 = cosh δ*sinh (2*δ)
      rw [show (response 1 δ τ₀).1 = sinh δ by
        change sinh (1*τ₀-log 2) = _
        unfold τ₀
        congr 1
        ring,
        show (response 1 δ τ₁).1 = sinh (3*δ) by
          change sinh (1*τ₁-log 2) = _
          unfold τ₁
          congr 1
          ring]
      linarith only [hmid]
    · change (1 - 1/2)*(response 1 δ τ₀).2 + (1/2)*(response 1 δ τ₁).2 = cosh δ*sinh (3*δ)
      rw [show (response 1 δ τ₀).2 = sinh (2*δ) by
        change sinh (1*(τ₀+δ)-log 2) = _
        unfold τ₀
        congr 1
        ring,
        show (response 1 δ τ₁).2 = sinh (4*δ) by
          change sinh (1*(τ₁+δ)-log 2) = _
          unfold τ₁
          congr 1
          ring]
      linarith only [hmid']
  exact he ▸ hm

private theorem reading_not_segment (t : ℝ) : reading ∉ segment ℝ 0 (response 1 δ t) := by
  intro h
  rw [segment_eq_image_lineMap] at h
  obtain ⟨c,hc,he⟩ := h
  have hc₀ := hc.1
  have hc₁ := hc.2
  rw [AffineMap.lineMap_apply_module, smul_zero, zero_add] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change c * (response 1 δ t).1 = cosh δ * sinh (2*δ) at hx
  change c * (response 1 δ t).2 = cosh δ * sinh (3*δ) at hy
  have hy₁ : (response 1 δ t).2 = sinh ((t-log 2)+δ) := by
    change sinh (1*(t+δ)-log 2) = _
    congr 1
    ring
  have hx₁ : (response 1 δ t).1 = sinh (t-log 2) := by change sinh (1*t-log 2) = _; rw [one_mul]
  have h₁ := hyperbola_form_sinh δ (t-log 2) c
  rw [← hx₁, ← hy₁, hx, hy] at h₁
  have h₂ := hyperbola_form_sinh δ (2*δ) (cosh δ)
  rw [show 2*δ+δ = 3*δ by ring] at h₂
  have hneq : sinh δ ^ 2 ≠ 0 := pow_ne_zero _ (sinh_pos_iff.mpr δ_pos).ne'
  have heq := mul_right_cancel₀ hneq (h₂.symm.trans h₁)
  have hc_sq : c^2 ≤ 1 := by nlinarith only [hc₁,hc₀,mul_nonneg hc₀ (sub_nonneg.mpr hc₁)]
  have hcosh : 1 < cosh δ := one_lt_cosh.mpr δ_pos.ne'
  nlinarith only [heq,hc_sq,hcosh,sq_nonneg (cosh δ - 1)]

private theorem reading_unattainable : reading ∉ commonOffsetSet rates δ τ₀ τ₁ := by
  rw [common_offset_eq δ_pos τ₀_pos τ_order window_lo window_hi rates_in rates_in rates_sub]
  intro h
  rcases h with ht | hu
  · have he : startVertices 1 1 δ τ₀ = {0,response 1 δ τ₀} := by
      ext q
      simp [startVertices]
    have ht' : reading ∈ convexHull ℝ ({0,response 1 δ τ₀} : Set (ℝ × ℝ)) := he ▸ ht
    rw [convexHull_pair] at ht'
    exact reading_not_segment _ ht'
  · obtain ⟨t,_,ht⟩ := mem_iUnion₂.mp hu
    exact reading_not_segment _ ht

private theorem sample_law (R : Realization signature) (h : arena.Law R) :
    reading ∈ R.readout () parameters τ₁ := by
  unfold parameters
  rw [← h (rates := rates) (a := 1) (b := 1) (d := δ) (t₀ := τ₀) (t₁ := τ₁)
    δ_pos τ₀_pos τ_order window_lo window_hi rates_in rates_in rates_sub]
  exact ⟨reading_sweep, reading_unattainable⟩

private theorem rejected_law : ¬ arena.Law rejected := fun h => sample_law rejected h

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨parameters, τ₀, τ₁, ?_⟩
  intro eq
  have hi : i = () := Subsingleton.elim _ _
  subst i
  have hm := sample_law actual (bridge.mp (@exactly_two))
  rw [← eq] at hm
  change reading ∈ certificateRegion rates 1 δ τ₀ τ₀ at hm
  obtain ⟨⟨_,ht,_,_,_⟩,_⟩ := hm
  exact (lt_irrefl τ₀) (ht.1.trans ht.2)

def source : Registration arena (type_of% @exactly_two) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@exactly_two), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exactly_two) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate.source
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
    owner := `D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate
    definition := none
    coordinates := #[0, 2, 3, 4]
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

end Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate
