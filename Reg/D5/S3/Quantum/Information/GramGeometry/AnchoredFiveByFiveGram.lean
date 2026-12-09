import D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
  (ordered_gram_anchored_rank_and_trace)
open _root_.Reg.Support

noncomputable section
universe u

private abbrev Input := Fin 5
private abbrev Factor (ρ : Type u) := Matrix ρ (Input × Input) ℝ
private abbrev Carrier := Σ ρ : Type u, Fintype ρ
private abbrev ProbeIndex := ULift.{u} Unit
private abbrev ProductExpectation := (Input → ℝ) → (Input → ℝ) → ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Carrier.{u} (fun p => Factor p.1) (fun _ => ProductExpectation)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A x y =>
    letI := p.2
    let z := A *ᵥ productVector x y
    z ⬝ᵥ z) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ x y => (x ⬝ᵥ x) * (y ⬝ᵥ y)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ρ : Type u} [ft : Fintype ρ] (G : Factor ρ) (v : Input × Input → ℝ),
    (v ⬝ᵥ v = 1) → ((Gᵀ * G) *ᵥ v = (5 : ℝ) • v) →
    let productExpectation := fun A : Factor ρ => model.readout () ⟨ρ, ft⟩ A
    (∀ x y : Input → ℝ, productExpectation G x y = (x ⬝ᵥ x) * (y ⬝ᵥ y)) →
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 2 ∧
      (Gᵀ * G).rank = (if q = 2 then 8 else 11) ∧
      ((Gᵀ * G) * (Gᵀ * G)).trace = 65 + 6 * q^2

/-- A single nonzero ordered column supplies a unit eigenvector at eigenvalue five. -/
private def probe : Factor ProbeIndex.{u} :=
  fun _ ij => if ij = (0, 0) then Real.sqrt 5 else 0

private def probeVector : Input × Input → ℝ := Pi.single (0, 0) 1

private theorem probe_root_sq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)

private theorem probe_eigen :
    (probe.{u}ᵀ * probe.{u}) *ᵥ probeVector = (5 : ℝ) • probeVector := by
  rw [← Matrix.mulVec_mulVec, show probeVector = Pi.single (0, 0) 1 from rfl,
    Matrix.mulVec_single_one]
  funext ij
  change ∑ k : ProbeIndex.{u}, probe k ij * probe k (0, 0) =
    (5 : ℝ) * (Pi.single (0, 0) (1 : ℝ) : Input × Input → ℝ) ij
  by_cases h : ij = (0, 0)
  · subst ij
    simp [probe, ← pow_two]
  · simp [probe, h]

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hv : probeVector ⬝ᵥ probeVector = 1 := by simp [probeVector]
  obtain ⟨q, _, _, hRank, _⟩ :=
    h probe.{u} probeVector hv probe_eigen (fun _ _ => rfl)
  have hle : (probe.{u}ᵀ * probe.{u}).rank ≤ 1 := by
    rw [Matrix.rank_transpose_mul_self]
    simpa using probe.{u}.rank_le_card_height
  split at hRank <;> omega

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  refine ⟨⟨ProbeIndex.{u}, inferInstance⟩, probe, 0, ?_⟩
  intro h
  let e : Input → ℝ := Pi.single 0 1
  have hp : productVector e e = Pi.single (0, 0) 1 := by
    funext ⟨i,j⟩
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [e, productVector, Prod.mk.injEq, hi, hj]
  have he := congrFun (congrFun h e) e
  change (probe.{u} *ᵥ productVector e e) ⬝ᵥ (probe.{u} *ᵥ productVector e e) =
    ((0 : Factor ProbeIndex.{u}) *ᵥ productVector e e) ⬝ᵥ
      ((0 : Factor ProbeIndex.{u}) *ᵥ productVector e e) at he
  rw [hp, Matrix.mulVec_single_one, Matrix.zero_mulVec] at he
  norm_num [dotProduct, Matrix.col_apply, probe, Fintype.sum_unique, ← pow_two, probe_root_sq] at he

def source : Registration arena.{u} (type_of% @ordered_gram_anchored_rank_and_trace.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ordered_gram_anchored_rank_and_trace.{u}, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordered_gram_anchored_rank_and_trace.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram.ordered_gram_anchored_rank_and_trace.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A x y =>
    letI := p.2
    let z := A *ᵥ productVector x y
    z ⬝ᵥ z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end
end Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
