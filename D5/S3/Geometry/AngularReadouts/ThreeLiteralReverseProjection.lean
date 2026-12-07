/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralReverseProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralReverseProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three-literal row and column exclusions realize the partial permanent, and one constant per empty row projects their marked witness polynomial onto the generic permanent. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralRookAssignments
import D5.S3.Geometry.AngularReadouts.ThreeLiteralWitnessPolynomial

import D5.S3.Geometry.AngularReadouts.AngularTileGrid

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralReverseProjection
open ThreeLiteralWireContraction ThreeLiteralWitnessPolynomial ThreeLiteralRookClauses
open ThreeLiteralRookAssignments RookCancellation Finset MvPolynomial
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R]

def unflatten (A : Matrix (Fin n) (Fin n) R) (x : Fin (Area n)) : R :=
  let (i,j) := finProdFinEquiv.symm x
  A i j

def substitution (A : Matrix (Fin n) (Fin n) R) (x : Fin (Area n+n)) : R :=
  Sum.elim (unflatten A) (fun _ => -1) (finSumFinEquiv.symm x)

private theorem eval_witness {q m : ℕ} [Algebra ℚ R] (F : Formula q m) (w : Fin q → R) :
    aeval w (witnesses F) =
      ∑ a : {a : Assignment q // (toCNF F).eval a = true}, ∏ i, if a.val i then w i else 1 := by
  classical
  change aeval w (∑ a : {a : Assignment q // (toCNF F).eval a = true},
    ∏ i, if a.val i then X i else 1) = _
  simp [apply_ite]

private theorem grid_product (A : Matrix (Fin n) (Fin n) R) (f : Partial n) :
    (∏ x, if gridBits f x then unflatten A x else 1) = weight A f := by
  rw [← finProdFinEquiv.prod_comp (fun x : Fin (Area n) => if gridBits f x then unflatten A x else 1),
    Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  change (∏ j, if gridBits f (cell i j) then unflatten A (cell i j) else 1) = _
  simp only [gridBits,unflatten,cell,Equiv.symm_apply_apply,decide_eq_true_eq]
  cases f.val i <;> simp

/-- The weight of every partial injection occurs exactly once. -/
theorem partial_permanent [Algebra ℚ R] (A : Matrix (Fin n) (Fin n) R) :
    aeval (unflatten A) (witnesses (board n)) = ∑ f : Partial n, weight A f := by
  classical
  rw [eval_witness,← boardEquiv.sum_comp]
  exact sum_congr rfl fun f _ => grid_product A f

private theorem marker_product (f : Partial n) (b : Missing f → Bool) :
    (∏ i, if freeBits f b i then (-1:R) else 1) = signed f b := by
  classical
  let w (i : Fin n) : R := if freeBits f b i then -1 else 1
  have e := Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n => f.val i = none) w
  change (∏ i, w i) = _
  rw [← e]
  have ht : (∏ i : {i : Fin n // f.val i ≠ none}, w i.val) = 1 :=
    prod_eq_one fun i _ => by simp [w,freeBits,i.property]
  rw [ht,mul_one]
  apply prod_congr rfl
  intro i _
  simp [w,freeBits,i.property]

private theorem ext_product (A : Matrix (Fin n) (Fin n) R) (f : Partial n) (b : Missing f → Bool) :
    (∏ x, if extended f b x then substitution A x else 1) = weight A f * signed f b := by
  rw [← finSumFinEquiv.prod_comp (fun x : Fin (Area n+n) => if extended f b x then substitution A x else 1),
    Fintype.prod_sum_type]
  change (∏ i, if extended f b (old i) then substitution A (old i) else 1) *
    (∏ i, if extended f b (marker i) then substitution A (marker i) else 1) = _
  simp only [ext_old,ext_marker]
  simp only [substitution,old,ThreeLiteralRookClauses.marker,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  rw [grid_product,marker_product]

theorem marked_permanent [Algebra ℚ R] (A : Matrix (Fin n) (Fin n) R) :
    aeval (substitution A) (witnesses (markedBoard n)) = A.permanent := by
  classical
  rw [eval_witness,← markedEquiv.sum_comp, Fintype.sum_sigma,← cancellation A]
  apply sum_congr rfl
  intro f _
  rw [Finset.mul_sum]
  exact sum_congr rfl fun b _ => ext_product A f b

/-- The ordinary projection sends cells to distinct variables and all row markers to -1. -/
theorem generic_permanent (n : ℕ) :
    let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) := Matrix.of fun i j => X (i,j)
    aeval (substitution A) (witnesses (markedBoard n)) = A.permanent :=
  marked_permanent _

theorem zero_satisfies (n : ℕ) : (toCNF (markedBoard n)).eval (fun _ => false) = true := by
  rw [marked_iff]
  simp [Rooks]

/-- For this family the all-false input survives every nonnegative rational weighting. -/
theorem nonnegative_floor (w : Fin (Area n+n) → ℚ) (hw : ∀ i, 0 ≤ w i) :
    1 ≤ aeval w (witnesses (markedBoard n)) := by
  classical
  let zero : Assignment (Area n+n) := fun _ => false
  have hz : (toCNF (markedBoard n)).eval zero = true := zero_satisfies n
  let a : {a : Assignment (Area n+n) // (toCNF (markedBoard n)).eval a = true} := ⟨zero,hz⟩
  rw [eval_witness]
  let t (b : {a : Assignment (Area n+n) // (toCNF (markedBoard n)).eval a = true}) : ℚ :=
    ∏ i, if b.val i then w i else 1
  have ht b : 0 ≤ t b := prod_nonneg fun i _ => by split <;> simp [hw]
  have h := single_le_sum (fun b _ => ht b) (mem_univ a)
  simpa [t,a,zero] using h

/-- Even polynomial substitutions nonnegative at the origin cannot recover a
    positive-order generic permanent from this all-false-satisfiable witness family. -/
theorem origin_obstruction {k : ℕ}
    (w : Fin (Area n+n) → MvPolynomial (Fin (k+1) × Fin (k+1)) ℚ)
    (hw : ∀ v, 0 ≤ aeval (fun _ => (0 : ℚ)) (w v)) :
    aeval w (witnesses (markedBoard n)) ≠
      (Matrix.of fun i j : Fin (k+1) => (X (i,j) : MvPolynomial _ ℚ)).permanent := by
  intro eq
  let ev := aeval (R := ℚ) (fun _ : Fin (k+1) × Fin (k+1) => (0 : ℚ))
  have at0 := congrArg ev eq
  rw [show ev (aeval w (witnesses (markedBoard n))) =
      aeval (fun v => ev (w v)) (witnesses (markedBoard n)) from comp_aeval_apply ..] at at0
  have vanishes : ev ((Matrix.of fun i j : Fin (k+1) => (X (i,j) : MvPolynomial _ ℚ)).permanent) = 0 := by
    simp [ev,Matrix.permanent]
  have lower := nonnegative_floor (fun v => ev (w v)) hw
  rw [at0,vanishes] at lower
  norm_num at lower

/-- The same explicit substitution reaches the previously verified finite angular tile polynomial. -/
theorem angular_projection (n : ℕ) :
    let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) := Matrix.of fun i j => X (i,j)
    aeval (substitution A) (witnesses (markedBoard n)) = AngularTileGrid.polynomial n := by
  rw [AngularTileGrid.polynomial_eq_permanent]
  exact generic_permanent n

/-- With a Boolean board, the signed readout vanishes precisely when a set of columns
    has fewer neighboring rows. The underlying marked formula itself always has a model. -/
theorem boolean_zero_iff (E : Fin n → Fin n → Bool) :
    let A := Matrix.of fun i j => ((E i j).toNat : ℚ)
    aeval (substitution A) (witnesses (markedBoard n)) = 0 ↔
      ∃ s : Finset (Fin n), (s.biUnion (fun j => univ.filter (fun i => E i j))).card < s.card := by
  dsimp only
  rw [marked_permanent,← AngularTileGrid.network_eq_permanent]
  exact AngularTileGrid.network_boolean_zero_iff E

end D5.S3.Geometry.AngularReadouts.ThreeLiteralReverseProjection
