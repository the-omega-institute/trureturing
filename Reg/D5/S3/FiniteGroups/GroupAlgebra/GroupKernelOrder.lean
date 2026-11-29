import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder
import Reg.Support.DependentFamily
import Reg.D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant

/-! Source registrations for the first weight square and the first overlap. -/

namespace Reg.D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder

noncomputable section

open Reg.D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant

private abbrev quadraticArena.{u, v} : Arena.{v + 1, v, 0, v, 0} where
  signature := squareSignature.{v}
  Law F := ∀ {G : Type u} {R : Type v} [Group G] [ir : CommRing R] [StarRing R]
    [TrivialStar R] [PartialOrder R] {K : Matrix G G R},
    K 1 1 = 1 → (∀ z x y, K (z * x) (z * y) = K x y) →
    (∀ z x y, K (x * z) (y * z) = K x y) → ∀ (g h : G),
    (K.submatrix (fourWordPoints g h) (fourWordPoints g h)).PosSemidef → ∀ (x y : R),
    0 ≤ 2 * ((1 - K 1 g) * F.readout () ⟨R, ir⟩ x -
      2 * (K 1 g - K (g * h) (h * g)) * x * y +
      (1 - K (h⁻¹ * (g * h)) (g * g)) * y ^ 2)

private theorem onePSD {G : Type*} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] :
    (Matrix.of fun (_ _ : G) => (1 : R)).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext fun _ _ => by simp, fun x => ?_⟩
  change 0 ≤ x.sum fun _ xi => x.sum fun _ xj => star xi * 1 * xj
  simp only [star_trivial, mul_one]
  rw [show (x.sum fun _ xi => x.sum fun _ xj => xi * xj) =
      (x.sum fun _ xi => xi) * (x.sum fun _ xj => xj) by
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm]
  exact mul_self_nonneg _

private theorem quadraticRejected.{u, v} :
    ¬ quadraticArena.{u, v}.Law (constantSquare (-2)) := by
  intro h
  let G := ULift.{u} (Equiv.Perm (Fin 2))
  let g : G := ⟨Equiv.swap 0 1⟩
  let K : Matrix G G AuditInt.{v} := 1
  have hPSD : K.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one
    intro x
    change 0 ≤ dotProduct (star x) ((1 : Matrix G G AuditInt.{v}).mulVec x)
    simp only [star_trivial, Matrix.one_mulVec, dotProduct]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hL (z a b : G) : K (z * a) (z * b) = K a b := by
    simp [K, Matrix.one_apply]
  have hR (z a b : G) : K (a * z) (b * z) = K a b := by
    simp [K, Matrix.one_apply]
  have bad := h (K := K) (by simp [K]) hL hR g 1 (hPSD.submatrix (fourWordPoints g 1)) 0 0
  change (0 : AuditInt.{v}) ≤ -4 at bad
  exact (by decide : ¬ ((0 : AuditInt.{v}) ≤ -4)) bad

/-- A group, coefficient type, and kernel are fixed while the second argument varies. -/
abbrev OverlapParams.{u, v} := Σ G : Type u, Σ R : Type v, Σ _ : Group G, Matrix G G R

abbrev overlapSignature.{u, v} : Signature.{max (u + 1) (v + 1), u, 0, v, 0} where
  Params := OverlapParams.{u, v}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualOverlap.{u, v} : Realization overlapSignature.{u, v} :=
  realize overlapSignature.{u, v} (fun _ p x => letI := p.2.2.1; p.2.2.2 1 x)
    (fun e => nomatch e)

private def rejectedOverlap.{u, v} : Realization overlapSignature.{u, v} :=
  realize overlapSignature.{u, v} (fun _ p x =>
    @dite _ (p.2.1 = AuditInt.{v}) (Classical.propDecidable _) (fun h => cast h.symm 0)
      (fun _ => letI := p.2.2.1; p.2.2.2 1 x)) (fun e => nomatch e)

private abbrev overlapArena.{u, v} : Arena.{max (u + 1) (v + 1), u, 0, v, 0} where
  signature := overlapSignature.{u, v}
  Law F := ∀ {G : Type u} {R : Type v} [ig : Group G] [CommRing R] [StarRing R]
    [TrivialStar R] [LinearOrder R] [IsStrictOrderedRing R] {K : Matrix G G R},
    K 1 1 = 1 → (∀ z x y, K (z * x) (z * y) = K x y) →
    (∀ z x y, K (x * z) (y * z) = K x y) → ∀ (g h : G),
    (K.submatrix (fourWordPoints g h) (fourWordPoints g h)).PosSemidef →
    K 1 g ≤ 1 ∧ K (h⁻¹ * (g * h)) (g * g) ≤ 1 ∧
      (F.readout () ⟨G, R, ig, K⟩ g - K (g * h) (h * g)) ^ 2 ≤
        (1 - K 1 g) * (1 - K (h⁻¹ * (g * h)) (g * g))

private theorem overlapRejected.{u, v} : ¬ overlapArena.{u, v}.Law rejectedOverlap.{u, v} := by
  intro h
  have bad := h (G := PUnit.{u + 1}) (R := AuditInt.{v}) (K := Matrix.of fun _ _ => 1) rfl
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) 1 1 (onePSD.submatrix (fourWordPoints 1 1))
  dsimp [rejectedOverlap, realize] at bad
  rw [ite_eq_left rfl] at bad
  exact (by decide : ¬ (((0 : AuditInt.{v}) - 1) ^ (2 : ℕ) ≤ (1 - 1) * (1 - 1))) bad.2.2

private theorem overlapDependence.{u, v} :
    ObservationalDependence overlapSignature.{u, v} actualOverlap.{u, v} := by
  intro i
  cases i
  let G := ULift.{u} (Equiv.Perm (Fin 2))
  let K : Matrix G G AuditInt.{v} := fun x y => if x = y then 1 else 0
  refine ⟨⟨G, AuditInt.{v}, inferInstance, K⟩, 1, ⟨Equiv.swap 0 1⟩, ?_⟩
  change (1 : AuditInt.{v}) ≠ 0
  decide

def groupKernel_four_word_homogeneousFamily.{u, v} :
    Registration quadraticArena.{u, v} (type_of% @_root_.D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder.groupKernel_four_word_homogeneous.{u, v}) where
  actual := actualSquare
  bridge := Iff.rfl
  variation := ⟨@groupKernel_four_word_homogeneous, (constantSquare (-2)), @quadraticRejected.{u, v}⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨(constantSquare (-2)), fun j hj => (hj (Subsingleton.elim j i)).elim,
        rfl, @quadraticRejected.{u, v}⟩
    · intro e
      exact nomatch e
  dependence := square_dependence

def groupKernel_four_word_homogeneousRegistration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder.groupKernel_four_word_homogeneous.{u, v})
      (Realization squareSignature.{v}) (Type (v + 1)) Unit where
  unitName := `D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder.groupKernel_four_word_homogeneous.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder.groupKernel_four_word_homogeneousFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quadraticArena.{u, v}⟩
  objectArena := .source ⟨quadraticArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quadraticArena.{u, v} ⟨groupKernel_four_word_homogeneousFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature.{v} (fun _ p x => letI := p.2; x ^ (2 : ℕ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def groupKernel_order_overlap_boundFamily.{u, v} :
    Registration overlapArena.{u, v} (type_of% @_root_.D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder.groupKernel_order_overlap_bound.{u, v}) where
  actual := actualOverlap
  bridge := Iff.rfl
  variation := ⟨@groupKernel_order_overlap_bound, rejectedOverlap, @overlapRejected.{u, v}⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejectedOverlap, fun j hj => (hj (Subsingleton.elim j i)).elim,
        rfl, @overlapRejected.{u, v}⟩
    · intro e
      exact nomatch e
  dependence := overlapDependence

def groupKernel_order_overlap_boundRegistration.{u, v} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder.groupKernel_order_overlap_bound.{u, v})
      (Realization overlapSignature.{u, v}) (Type (u + 1)) Unit where
  unitName := `D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder.groupKernel_order_overlap_bound.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder.groupKernel_order_overlap_boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨overlapArena.{u, v}⟩
  objectArena := .source ⟨overlapArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source overlapArena.{u, v} ⟨groupKernel_order_overlap_boundFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize overlapSignature.{u, v} (fun _ p x => letI := p.2.2.1; p.2.2.2 1 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder
    definition := none
    coordinates := #[0, 1, 8]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder
