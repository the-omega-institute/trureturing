import D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition
  (trace_and_rank_of_rank_four_core)
open _root_.Reg.Support

noncomputable section
universe u

private abbrev Input := Fin 4 ⊕ Unit
private abbrev Factor (ρ : Type u) := Matrix ρ (Input × Input) ℝ
private abbrev Carrier := Σ ρ : Type u, Fintype ρ
private abbrev ProbeIndex := ULift.{u} (Fin 4)
private abbrev ProductExpectation := (Input → ℝ) → (Input → ℝ) → ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Carrier.{u} (fun p => Factor p.1) (fun _ => ProductExpectation)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A u v =>
    letI := p.2
    let w := A *ᵥ productVector u v
    w ⬝ᵥ w) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ u v => (u ⬝ᵥ u) * (v ⬝ᵥ v)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ρ : Type u} [ft : Fintype ρ] (G : Factor ρ),
    let productExpectation := fun A : Factor ρ => model.readout () ⟨ρ, ft⟩ A
    (∀ u v : Input → ℝ, productExpectation G u v = (u ⬝ᵥ u) * (v ⬝ᵥ v)) →
    (G.submatrix id (fun ij : Fin 4 × Fin 4 => (Sum.inl ij.1, Sum.inl ij.2))).rank = 4 →
    let U : Matrix ρ (Fin 4) ℝ := G.submatrix id (fun j => (Sum.inl 0, Sum.inl j))
    let p := Uᵀ *ᵥ G.col (Sum.inr (), Sum.inr ())
    let θ := Real.sqrt (p ⬝ᵥ p)
    0 ≤ θ ∧ θ ≤ 1 ∧ ((Gᵀ * G) * (Gᵀ * G)).trace = 73 + 16*θ^2 ∧
      (Gᵀ * G).rank = if θ = 1 then 8 else 13

/-- Four orthonormal core columns in one slice, with all other columns zero. -/
private def probe : Factor ProbeIndex.{u} :=
  fun i ij => if ij = (Sum.inl 0, Sum.inl i.down) then 1 else 0

private theorem probe_core_rank :
    (probe.{u}.submatrix id (fun ij : Fin 4 × Fin 4 => (Sum.inl ij.1, Sum.inl ij.2))).rank = 4 := by
  let C := probe.{u}.submatrix id (fun ij : Fin 4 × Fin 4 => (Sum.inl ij.1, Sum.inl ij.2))
  have hSlice : C.submatrix ULift.up (fun j : Fin 4 => (0, j)) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    change (if (Sum.inl (0 : Fin 4), Sum.inl j) = ((Sum.inl (0 : Fin 4) : Input), (Sum.inl i : Input))
      then (1 : ℝ) else 0) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    simp [Matrix.one_apply, eq_comm]
  have hLower := Matrix.rank_submatrix_le C ULift.up (fun j : Fin 4 => (0,j))
  rw [hSlice, Matrix.rank_one, Fintype.card_fin] at hLower
  change C.rank = 4
  refine Nat.le_antisymm ?_ hLower
  simpa using Matrix.rank_le_card_height C

private theorem probe_covariance : probe.{u} * probeᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, probe]
  by_cases hij : i = j
  · subst j
    simp
  · have hpair : (Sum.inl 0, Sum.inl i.down) ≠ ((Sum.inl 0 : Input), (Sum.inl j.down : Input)) := by
      simpa using (show i.down ≠ j.down from fun h => hij (ULift.ext h))
    rw [Matrix.one_apply_ne hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : k = (Sum.inl 0, Sum.inl i.down)
    · subst k
      simp [hpair]
    · simp [hi]

private theorem probe_square_trace : ((probeᵀ * probe.{u}) * (probeᵀ * probe.{u})).trace = 4 := by
  have h : ((probe.{u} * probeᵀ) * (probe.{u} * probeᵀ)).trace =
      ((probeᵀ * probe.{u}) * (probeᵀ * probe.{u})).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm probe.{u}]
    simp only [Matrix.mul_assoc]
  rw [← h, probe_covariance.{u}, Matrix.one_mul, Matrix.trace_one, Fintype.card_ulift, Fintype.card_fin]
  rfl

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hStatistic := (h probe.{u} (fun _ _ => rfl) probe_core_rank.{u}).2.2.1
  rw [probe_square_trace.{u}] at hStatistic
  let U : Matrix ProbeIndex.{u} (Fin 4) ℝ := probe.{u}.submatrix id (fun j => (Sum.inl 0, Sum.inl j))
  let p := Uᵀ *ᵥ probe.{u}.col (Sum.inr (), Sum.inr ())
  let θ := Real.sqrt (p ⬝ᵥ p)
  change 4 = 73 + 16 * θ^2 at hStatistic
  nlinarith only [hStatistic, sq_nonneg θ]

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  refine ⟨⟨ProbeIndex.{u}, inferInstance⟩, probe.{u}, 0, ?_⟩
  intro h
  let e : Input → ℝ := Pi.single (Sum.inl (0 : Fin 4)) 1
  have hp : productVector e e = Pi.single ((Sum.inl 0 : Input), (Sum.inl 0 : Input)) 1 := by
    rw [← Matrix.vec_single (Sum.inl 0 : Input) (Sum.inl 0 : Input) (1 : ℝ),
      Matrix.single_eq_single_vecMulVec_single]
    funext ⟨i, j⟩
    exact mul_comm (e i) (e j)
  have hc : probe.{u}.col ((Sum.inl 0 : Input), (Sum.inl 0 : Input)) =
      Pi.single (ULift.up (0 : Fin 4) : ProbeIndex.{u}) (1 : ℝ) := by
    funext i
    cases i
    simp [probe, Matrix.col_apply, Pi.single_apply, eq_comm]
  have he := congrFun (congrFun h e) e
  change (probe.{u} *ᵥ productVector e e) ⬝ᵥ (probe.{u} *ᵥ productVector e e) =
    ((0 : Factor ProbeIndex.{u}) *ᵥ productVector e e) ⬝ᵥ ((0 : Factor ProbeIndex.{u}) *ᵥ productVector e e) at he
  have hz : (0 : Factor ProbeIndex.{u}).col ((Sum.inl 0 : Input), (Sum.inl 0 : Input)) = 0 := rfl
  simp only [hp, Matrix.mulVec_single_one, hc, hz,
    single_one_dotProduct, Pi.single_eq_same, zero_dotProduct] at he
  norm_num at he

def source : Registration arena.{u} (type_of% @trace_and_rank_of_rank_four_core.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_and_rank_of_rank_four_core.{u}, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@trace_and_rank_of_rank_four_core.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition.trace_and_rank_of_rank_four_core.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A u v =>
    letI := p.2
    let w := A *ᵥ productVector u v
    w ⬝ᵥ w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end
end Reg.D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition
