import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate
import D5.S3.Geometry.ProbabilityTransport.FirstPrimeRectangleCertificate
import Batteries.Tactic.OpenPrivate

/-! The uniform certificate classification as a readout of the final time. -/

noncomputable section

open Real Set LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity (sweptVertices)
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset (commonOffsetSet)
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeRectangleCertificate
  (TwoUniformCertificates exactly_two_uniform)

namespace Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeRectangleCertificate

open private δ τ₀ τ₁ rates reading δ_pos τ₀_pos τ_order window_lo window_hi rates_in rates_sub
  reading_sweep reading_unattainable from
  Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate

abbrev signature : Signature where
  Params := (Set ℝ) × ℝ × ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ ⟨rates,b,d,t₀,l,r⟩ t₁ => TwoUniformCertificates rates b d t₀ t₁ l r)
    Empty.elim

def rejected : Realization signature := realize signature (fun _ _ _ => False) Empty.elim

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {rates : Set ℝ} {a b d t₀ t₁ : ℝ},
    0 < d → 0 < t₀ → t₀ ≤ t₁ → log 2 < a*t₀ → b*(t₁+d) < log 3 →
    a ∈ rates → b ∈ rates → rates ⊆ Icc a b → ∀ l r : ℝ × ℝ,
    (Disjoint (Icc l r) (commonOffsetSet rates d t₀ t₁) ∧
      ¬ Disjoint (Icc l r) (convexHull ℝ (sweptVertices rates d t₀ t₁))) ↔
    R.readout () ⟨rates,b,d,t₀,l,r⟩ t₁

private theorem bridge : (type_of% @exactly_two_uniform) ↔ arena.Law actual := Iff.rfl

private theorem sample (R : Realization signature) (h : arena.Law R) :
    R.readout () ⟨rates,1,δ,τ₀,reading,reading⟩ τ₁ := by
  apply (h δ_pos τ₀_pos τ_order window_lo window_hi rates_in rates_in rates_sub reading reading).mp
  simp only [Icc_self, disjoint_singleton_left, not_not]
  exact ⟨reading_unattainable, reading_sweep⟩

private theorem rejected_law : ¬ arena.Law rejected := fun h => sample rejected h

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨⟨rates,1,δ,τ₀,reading,reading⟩,τ₀,τ₁,?_⟩
  intro h
  have hh := sample actual (bridge.mp (@exactly_two_uniform))
  rw [← h] at hh
  change TwoUniformCertificates rates 1 δ τ₀ τ₀ reading reading at hh
  obtain ⟨⟨_,hu,_,_,_⟩,_⟩ := hh
  exact (lt_irrefl τ₀) (hu.1.trans hu.2)

def source : Registration arena (type_of% @exactly_two_uniform) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@exactly_two_uniform), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exactly_two_uniform) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeRectangleCertificate.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeRectangleCertificate.source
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
    owner := `D5.S3.Geometry.ProbabilityTransport.FirstPrimeRectangleCertificate
    definition := none
    coordinates := #[0, 2, 3, 4, 14, 15]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeRectangleCertificate
