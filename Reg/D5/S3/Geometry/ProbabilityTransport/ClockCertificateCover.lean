import D5.S3.Geometry.ProbabilityTransport.ClockCertificateCover
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The clipped split depends on the observed first-coordinate cap. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ClockCertificateCover

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport
open ClockCertificateCover ClockOffsetHull ClockOffsetSeparation
open LeanInformationAudit Real Set

noncomputable section

abbrev signature : Signature where
  Params := Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ jd x => splitAt jd.1 jd.2 x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (J d : ℝ), 0 < J → 0 < d →
    ∀ l u : Fin 2 → ℝ, l ≤ u → Disjoint (Icc l u) (attainable J d) →
    let t₀ := R.readout () ⟨J, d⟩ (u 0)
    t₀ ∈ Icc d (3*d) ∧ ∃ wEarly wLate : Fin 2 → ℝ,
      (∀ t ∈ Icc d t₀, ∀ p ∈ Icc (0 : ℝ) 1,
        ∀ r ∈ Icc l u, pairing wEarly (p • response J d t) < pairing wEarly r) ∧
      (∀ t ∈ Icc t₀ (3*d), ∀ p ∈ Icc (0 : ℝ) 1,
        ∀ r ∈ Icc l u, pairing wLate (p • response J d t) < pairing wLate r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let r : Fin 2 → ℝ := fun _ => -1
  have hdis : Disjoint (Icc r r) (attainable 1 1) := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨t,ht,p,hp,rfl⟩
    have hnonneg : 0 ≤ p * sinh t :=
      mul_nonneg hp.1 (sinh_nonneg_iff.mpr ((by norm_num : 0 ≤ (1 : ℝ)).trans ht.1))
    have hle : p * sinh t ≤ -1 := by simpa [r, response] using hz.2 0
    linarith
  have hbad := (h 1 1 one_pos one_pos r r le_rfl hdis).1.1
  change (1 : ℝ) ≤ 0 at hbad
  exact (not_le_of_gt one_pos) hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1,1⟩, 0, sinh 3, ?_⟩
  change splitAt 1 1 0 ≠ splitAt 1 1 (sinh 3)
  norm_num [splitAt, arsinh_sinh, arsinh_zero]

def source : Registration arena (type_of% @disjoint_box_has_two_interval_certificates) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨disjoint_box_has_two_interval_certificates, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@disjoint_box_has_two_interval_certificates) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockCertificateCover.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockCertificateCover.source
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
    owner := `D5.S3.Geometry.ProbabilityTransport.ClockCertificateCover
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.ClockCertificateCover
