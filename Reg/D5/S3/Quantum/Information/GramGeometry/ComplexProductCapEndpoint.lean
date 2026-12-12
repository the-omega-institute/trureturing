import D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint

namespace Reg.D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint

noncomputable section

private abbrev Bipartite (m n : ℕ) := Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ

private abbrev UniqueParams :=
  Σ m : ℕ, Σ n : ℕ, Σ _ : Bipartite m n, EuclideanSpace ℂ (Fin m)

private abbrev uniqueSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature UniqueParams
    (fun p => EuclideanSpace ℂ (Fin p.2.1)) (fun _ => ℝ)

private def uniqueActual : Realization uniqueSignature :=
  realize uniqueSignature (fun _ p y => productExpectation p.2.2.1 p.2.2.2 y) (fun e => nomatch e)

private def uniqueRejected : Realization uniqueSignature :=
  realize uniqueSignature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Retain Hermiticity, trace one, the normalized product cap, and the full matrix conclusion. -/
private abbrev uniqueArena : Arena where
  signature := uniqueSignature
  Law r := ∀ {m n : ℕ} (A : Bipartite m n), A.IsHermitian → A.trace = 1 →
    (∀ (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)),
      ‖x‖ = 1 → ‖y‖ = 1 → r.readout () ⟨m, n, A, x⟩ y ≤ 1 / ((m : ℝ) * (n : ℝ))) →
    A = maximallyMixed m n

private def basisVector (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun j => if j = i then 1 else 0)

/-- The projector onto the product basis vector indexed by `(0, 0)`. -/
private def pureProjector : Bipartite 2 2 :=
  Matrix.diagonal (fun p => if p = (0, 0) then 1 else 0)

private theorem pureProjector_hermitian : pureProjector.IsHermitian := by
  change pureProjectorᴴ = pureProjector
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = (0, 0) <;> simp [pureProjector, hi]
  · simp [pureProjector, hij, Ne.symm hij]

private theorem pureProjector_trace : pureProjector.trace = 1 := by
  norm_num [pureProjector, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem pureProjector_ne_mixed : pureProjector ≠ maximallyMixed 2 2 := by
  intro h
  have hentry := congrArg (fun A : Bipartite 2 2 => A (0, 1) (0, 1)) h
  norm_num [pureProjector, maximallyMixed] at hentry

private theorem unique_rejects : ¬ uniqueArena.Law uniqueRejected := by
  intro h
  apply pureProjector_ne_mixed
  apply h pureProjector pureProjector_hermitian pureProjector_trace
  intro x y hx hy
  change (0 : ℝ) ≤ 1 / ((2 : ℝ) * (2 : ℝ))
  norm_num

private theorem basisVector_normalized (i : Fin 2) : ‖basisVector i‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  fin_cases i <;> norm_num [basisVector, Fin.sum_univ_two]

private theorem basis_pair_witness :
    ‖basisVector 0‖ = 1 ∧ ‖basisVector 1‖ = 1 ∧
    productExpectation pureProjector (basisVector 0) (basisVector 0) = 1 ∧
    productExpectation pureProjector (basisVector 0) (basisVector 1) = 0 := by
  refine ⟨basisVector_normalized 0, basisVector_normalized 1, ?_, ?_⟩
  all_goals
    unfold productExpectation
    change (star (fun i : Fin 2 × Fin 2 => basisVector 0 i.1 * basisVector _ i.2) ⬝ᵥ
      (pureProjector *ᵥ (fun i => basisVector 0 i.1 * basisVector _ i.2))).re = _
    norm_num [basisVector, pureProjector, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]

private theorem unique_dependence : ObservationalDependence uniqueSignature uniqueActual := by
  intro i
  cases i
  refine ⟨⟨2, 2, pureProjector, basisVector 0⟩, basisVector 0, basisVector 1, ?_⟩
  change productExpectation pureProjector (basisVector 0) (basisVector 0) ≠
    productExpectation pureProjector (basisVector 0) (basisVector 1)
  rw [basis_pair_witness.2.2.1, basis_pair_witness.2.2.2]
  exact one_ne_zero

private abbrev uniqueStatement : Prop := type_of% @eq_maximallyMixed_of_product_cap

def uniqueSource : Registration uniqueArena uniqueStatement where
  actual := uniqueActual
  bridge := Iff.rfl
  variation := ⟨@eq_maximallyMixed_of_product_cap, uniqueRejected, unique_rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    uniqueArena.Law uniqueActual uniqueRejected unique_rejects
  dependence := unique_dependence

set_option linter.style.longLine false in
def uniqueAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@eq_maximallyMixed_of_product_cap) (Realization uniqueSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint.eq_maximallyMixed_of_product_cap.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint.uniqueSource
  realizationSource := none
  generated := false
  arena := .source ⟨uniqueArena⟩
  objectArena := .source ⟨uniqueArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniqueArena ⟨uniqueSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize uniqueSignature (fun _ p y => productExpectation p.2.2.1 p.2.2.2 y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint
    definition := none
    coordinates := #[0, 1, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain",
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev FeasibleParams := (m : ℕ) × (_n : ℕ) × EuclideanSpace ℂ (Fin m)

private abbrev feasibleSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature FeasibleParams
    (fun p => EuclideanSpace ℂ (Fin p.2.1)) (fun _ => ℝ)

private def feasibleActual : Realization feasibleSignature :=
  realize feasibleSignature
    (fun _ p y => productExpectation (maximallyMixed p.1 p.2.1) p.2.2 y)
    (fun e => nomatch e)

private def feasibleRejected : Realization feasibleSignature :=
  realize feasibleSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev feasibleArena : Arena where
  signature := feasibleSignature
  Law R := ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 →
    (maximallyMixed m n).IsHermitian ∧ (maximallyMixed m n).trace = 1 ∧
    ∀ (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)),
      ‖x‖ = 1 → ‖y‖ = 1 → R.readout () ⟨m, n, x⟩ y ≤ 1 / ((m : ℝ) * (n : ℝ))

private def unitCoordinate : EuclideanSpace ℂ (Fin 1) :=
  EuclideanSpace.single 0 1

private theorem norm_unitCoordinate : ‖unitCoordinate‖ = 1 := by
  simp [unitCoordinate]

private theorem feasible_rejects : ¬ feasibleArena.Law feasibleRejected := by
  intro law
  have h := (law (m := 1) (n := 1) (by decide) (by decide)).2.2
    unitCoordinate unitCoordinate norm_unitCoordinate norm_unitCoordinate
  change (2 : ℝ) ≤ _ at h
  norm_num at h

private theorem feasible_dependence : ObservationalDependence feasibleSignature feasibleActual := by
  intro role
  cases role
  refine ⟨⟨1, 1, unitCoordinate⟩, 0, unitCoordinate, ?_⟩
  change productExpectation (maximallyMixed 1 1) unitCoordinate 0 ≠
    productExpectation (maximallyMixed 1 1) unitCoordinate unitCoordinate
  unfold productExpectation
  change (star (fun i : Fin 1 × Fin 1 => unitCoordinate i.1 * (0 : EuclideanSpace ℂ (Fin 1)) i.2) ⬝ᵥ
      (maximallyMixed 1 1 *ᵥ (fun i => unitCoordinate i.1 * (0 : EuclideanSpace ℂ (Fin 1)) i.2))).re ≠
    (star (fun i : Fin 1 × Fin 1 => unitCoordinate i.1 * unitCoordinate i.2) ⬝ᵥ
      (maximallyMixed 1 1 *ᵥ (fun i => unitCoordinate i.1 * unitCoordinate i.2))).re
  norm_num [unitCoordinate, maximallyMixed, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_one]

private abbrev feasibleStatement : Prop := type_of% @maximallyMixed_feasible

def feasibleSource : Registration feasibleArena feasibleStatement where
  actual := feasibleActual
  bridge := Iff.rfl
  variation := ⟨@maximallyMixed_feasible, feasibleRejected, feasible_rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    feasibleArena.Law feasibleActual feasibleRejected feasible_rejects
  dependence := feasible_dependence

set_option linter.style.longLine false in
def feasibleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@maximallyMixed_feasible) (Realization feasibleSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint.maximallyMixed_feasible.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint.feasibleSource
  realizationSource := none
  generated := false
  arena := .source ⟨feasibleArena⟩
  objectArena := .source ⟨feasibleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source feasibleArena ⟨feasibleSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize feasibleSignature
    (fun _ p y => productExpectation (maximallyMixed p.1 p.2.1) p.2.2 y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg",
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev Gram := Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Gram (fun _ => Gram) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ A P => (A * P).trace) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law model :=
    ∀ (A P : Gram), A.IsHermitian → A.trace = 1 →
      (∀ x y : EuclideanSpace ℂ (Fin 5),
        ‖x‖ = 1 → ‖y‖ = 1 → productExpectation A x y ≤ 1 / 25) →
      P * P = P → P.rank = 5 → model.readout () A P = (1 : ℂ) / 5

private def sampleP : Gram :=
  Matrix.diagonal fun i => if i.1 = 0 then 1 else 0

private theorem sampleP_idempotent : sampleP * sampleP = sampleP := by
  rw [sampleP, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

private theorem sampleP_rank : sampleP.rank = 5 := by
  classical
  rw [sampleP, Matrix.rank_diagonal]
  let e : Fin 5 ≃ {i : Fin 5 × Fin 5 // (if i.1 = 0 then (1 : ℂ) else 0) ≠ 0} :=
    { toFun := fun j => ⟨(0, j), by simp⟩
      invFun := fun i => i.val.2
      left_inv := fun _ => rfl
      right_inv := fun i => by
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        have hi := i.property
        by_contra h
        have h' : i.val.1 ≠ 0 := Ne.symm h
        simp [h'] at hi }
  exact (Fintype.card_congr e.symm).trans (Fintype.card_fin 5)

private theorem sample_cap :
    ∀ x y : EuclideanSpace ℂ (Fin 5), ‖x‖ = 1 → ‖y‖ = 1 →
      productExpectation (maximallyMixed 5 5) x y ≤ 1 / 25 := by
  convert (maximallyMixed_feasible (m := 5) (n := 5) (by decide) (by decide)).2.2 using 1
  norm_num

private theorem rejected_law : ¬ arena.Law rejected := by
  have h := maximallyMixed_feasible (m := 5) (n := 5) (by decide) (by decide)
  intro law
  have eq := law (maximallyMixed 5 5) sampleP h.1 h.2.1
    sample_cap sampleP_idempotent sampleP_rank
  change (0 : ℂ) = 1 / 5 at eq
  norm_num at eq

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  have h := maximallyMixed_feasible (m := 5) (n := 5) (by decide) (by decide)
  refine ⟨maximallyMixed 5 5, 0, sampleP, ?_⟩
  change (maximallyMixed 5 5 * 0).trace ≠ (maximallyMixed 5 5 * sampleP).trace
  rw [mul_zero, trace_zero, rank_five_readout_of_product_cap _ _ h.1 h.2.1
    sample_cap sampleP_idempotent sampleP_rank]
  norm_num

def source : Registration arena (type_of% @rank_five_readout_of_product_cap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rank_five_readout_of_product_cap, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_five_readout_of_product_cap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint.rank_five_readout_of_product_cap.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ A P => (A * P).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint
