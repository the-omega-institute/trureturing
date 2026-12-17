import D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
import D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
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

namespace Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram.AlternatingPairing

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram
  (productVector exists_rank_gram_of_flat)
open _root_.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
  (ordered_gram_anchored_alternating_pairing)
open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (sharp_normalized_flat_five_by_five_purity raw_spectrum_of_maximal_flat_purity)
open _root_.Reg.Support

noncomputable section
universe u

private abbrev Joint := Input × Input
private abbrev Gram := Matrix Joint Joint ℝ
private abbrev Alignment := Matrix Input Input ℝ
private abbrev InputVector := Input → ℝ
private abbrev Parameters :=
  Σ ρ : Type u, Σ _ : Fintype ρ, Σ _ : Alignment, Σ _ : InputVector,
    Σ _ : InputVector, Σ _ : InputVector, InputVector

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Parameters.{u} (fun _ => Gram) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, M, a, b, c, d⟩ A =>
    productVector (M *ᵥ a) b ⬝ᵥ (A *ᵥ productVector (M *ᵥ c) d)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ρ : Type u} [ft : Fintype ρ] (G : Factor ρ) (v : Joint → ℝ)
    (_hv : v ⬝ᵥ v = 1) (_heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (_hflat : ∀ x y : InputVector, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (_hpurity : ((Gᵀ * G) * (Gᵀ * G)).trace = 89),
    ∃ (M : Alignment) (φ : InputVector [⋀^Fin 4]→ₗ[ℝ] ℝ),
      Mᵀ * M = 1 ∧
      (let n : InputVector := fun i => (-1 : ℝ) ^ (i : ℕ) *
        φ (fun j => (Pi.basisFun ℝ Input) (i.succAbove j))
       n ⬝ᵥ n = 4) ∧
      ∀ a b c d : InputVector,
        model.readout () ⟨ρ, ft, M, a, b, c, d⟩ (Gᵀ * G) =
          (a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) -
            (a ⬝ᵥ d) * (b ⬝ᵥ c) - φ ![a, b, c, d] / 2

private theorem maximizing_anchor :
    ∃ (ρ : Type u) (ft : Fintype ρ) (G : Factor ρ) (v : Joint → ℝ),
      letI := ft
      v ⬝ᵥ v = 1 ∧ (Gᵀ * G) *ᵥ v = (5 : ℝ) • v ∧
      (∀ x y : InputVector, let z := G *ᵥ productVector x y
        z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)) ∧
      ((Gᵀ * G) * (Gᵀ * G)).trace = 89 := by
  obtain ⟨B, hB, _, hflat, he⟩ := sharp_normalized_flat_five_by_five_purity.1
  obtain ⟨H, hH, _, hn⟩ := exists_rank_gram_of_flat B hB (by simpa using hflat)
  let e : ULift.{u} (Fin B.rank) ≃ Fin B.rank := Equiv.ulift
  let G := H.submatrix e id
  have hG : Gᵀ * G = (25 : ℝ) • B := by
    change Hᵀ.submatrix id e * H.submatrix e id = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    simpa using hH.symm
  let hC : ((25 : ℝ) • B).IsHermitian := (hB.smul (by norm_num)).isHermitian
  let i : Joint := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Joint))
    (Fin.cast (by decide : 25 = Fintype.card Joint) 0)
  have hi : hC.eigenvalues i = 5 := by
    rw [show hC.eigenvalues i = hC.eigenvalues₀
      (Fin.cast (by decide : 25 = Fintype.card Joint) 0) by
      simp only [i, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]]
    exact raw_spectrum_of_maximal_flat_purity B hB hflat he 0
  let v := hC.eigenvectorBasis i
  have hv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (hC.eigenvectorBasis.orthonormal.1 i)
    rw [EuclideanSpace.real_norm_sq_eq, one_pow] at h
    simpa only [v, dotProduct, pow_two] using h
  refine ⟨ULift.{u} (Fin B.rank), inferInstance, G, v.ofLp, hv, ?_, ?_, ?_⟩
  · simpa only [hG, ← hi] using hC.mulVec_eigenvectorBasis i
  · intro x y
    dsimp only
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hG,
      (show (25 : ℝ) • B = Hᵀ * H by simpa using hH),
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    exact hn x y
  · rw [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      show (B * B).trace = (89 : ℝ) / 625 from by simpa only [pow_two] using he]
    norm_num

private def e₀ : InputVector := Pi.single 0 1

private theorem e₀_unit : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]

private theorem rejects_zero : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨ρ, ft, G, v, hv, heigen, hflat, hpurity⟩ := maximizing_anchor.{u}
  obtain ⟨_, φ, _, _, hp⟩ := @law ρ ft G v hv heigen hflat hpurity
  have hφ : φ ![e₀, e₀, e₀, e₀] = 0 :=
    φ.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
  have h := hp e₀ e₀ e₀ e₀
  change (0 : ℝ) = _ at h
  norm_num [e₀_unit, hφ] at h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  rintro ⟨⟩
  refine ⟨⟨PUnit.{u+1}, inferInstance, 1, e₀, e₀, e₀, e₀⟩, 1, 0, ?_⟩
  have hp : productVector e₀ e₀ = Pi.single (0, 0) 1 := by
    funext ⟨i, j⟩
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [e₀, productVector, Prod.mk.injEq, hi, hj]
  change productVector ((1 : Alignment) *ᵥ e₀) e₀ ⬝ᵥ
      ((1 : Gram) *ᵥ productVector ((1 : Alignment) *ᵥ e₀) e₀) ≠
    productVector ((1 : Alignment) *ᵥ e₀) e₀ ⬝ᵥ
      ((0 : Gram) *ᵥ productVector ((1 : Alignment) *ᵥ e₀) e₀)
  simp [hp]

def source : Registration arena.{u} (type_of% @ordered_gram_anchored_alternating_pairing.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ordered_gram_anchored_alternating_pairing.{u}, rejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordered_gram_anchored_alternating_pairing.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram.ordered_gram_anchored_alternating_pairing.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram.AlternatingPairing.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_, _, M, a, b, c, d⟩ A =>
    productVector (M *ᵥ a) b ⬝ᵥ (A *ᵥ productVector (M *ᵥ c) d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
    definition := none
    coordinates := #[0, 8, 10, 11, 12, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end
end Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram.AlternatingPairing
