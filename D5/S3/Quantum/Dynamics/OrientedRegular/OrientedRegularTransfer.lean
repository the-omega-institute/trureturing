/- GID: D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Connected regular oriented realizations preserve complete normalized transfer times. -/

module

public import D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Regular oriented realizations of complete transfer classes

For the signed adjacency `A`, Song's Hermitian adjacency is `H = iA`, so the
walk `exp (-itH)` is `exp (tA)`. The Cartesian square squares the amplitudes
between the chosen diagonal vertices. The regular lift preserves those entries
at rescaled times and bounds all other entries in each chosen source column by
the reciprocal scale. The degree in the original complete class is the common
diagonal entry of `H²` there.

Song's [Theorem 1.1 (iv) → (ii)](https://arxiv.org/html/2610.08333v1#S1.Thmtheorem1)
supplies the connected oriented input with return phase `+1`. The regularization
preserves the entire normalized subset of the circle. The published implication
(i) → (iv) applies to connected regular mixed graphs by forgetting regularity.
Together these implications give the regular mixed graph classification in
[Question 4](https://arxiv.org/html/2610.08333v1#Thmquestion4).
-/

namespace D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer

open _root_.Matrix NormedSpace
open OrientedRegularRealization
open scoped BigOperators Matrix Matrix.Norms.Operator
attribute [local instance 5] Classical.propDecidable
noncomputable section

universe u

open scoped Kronecker

private def square {V : Type*} [DecidableEq V] (A : Matrix V V ℂ) :
    Matrix (V × V) (V × V) ℂ :=
  A ⊗ₖ (1 : Matrix V V ℂ) + (1 : Matrix V V ℂ) ⊗ₖ A

private theorem square_entry {V : Type*} [DecidableEq V] {A : Matrix V V ℂ}
    (hA : IsSigned A) (x y : V × V) :
    square A x y = if x.1 = y.1 then A x.2 y.2 else if x.2 = y.2 then A x.1 y.1 else 0 := by
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp [square, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, h₁, h₂, hA.diag]

private theorem square_signed {V : Type*} [DecidableEq V] {A : Matrix V V ℂ}
    (hA : IsSigned A) : IsSigned (square A) := by
  constructor
  · intro x y
    by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
      simp [square_entry hA, h₁, h₂, eq_comm (a := y.1), eq_comm (a := y.2), hA.skew x.1 y.1,
        hA.skew x.2 y.2, hA.diag]
  · intro x y
    rw [square_entry hA]
    split
    · exact hA.entry x.2 y.2
    split
    · exact hA.entry x.1 y.1
    · exact Or.inl rfl

private theorem square_support {V : Type*} [DecidableEq V] {A : Matrix V V ℂ}
    (hA : IsSigned A) :
    support (square A) (square_signed hA) = (support A hA).boxProd (support A hA) := by
  ext x y
  rw [SimpleGraph.boxProd_adj]
  change square A x y ≠ 0 ↔ (A x.1 y.1 ≠ 0 ∧ x.2 = y.2) ∨
    (A x.2 y.2 ≠ 0 ∧ x.1 = y.1)
  rw [square_entry hA]
  by_cases h₁ : x.1 = y.1
  · simp [h₁, hA.diag]
  · by_cases h₂ : x.2 = y.2 <;> simp [h₁, h₂]

private theorem square_degree {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : IsSigned A) (v : V × V) :
    degree (square A) v = degree A v.1 + degree A v.2 := by
  rw [degree_eq_graph_degree _ (square_signed hA), degree_eq_graph_degree _ hA,
    degree_eq_graph_degree _ hA]
  rw [square_support hA]
  exact @SimpleGraph.degree_boxProd V V (support A hA) (support A hA) v _ _ (Subtype.fintype _)

private def markedDiagonal {V : Type*} (M : Set V) : Set (V × V) :=
  {x | x.1 = x.2 ∧ x.1 ∈ M}

private theorem square_lift {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : IsSigned A) (conn : (support A hA).Connected)
    {M : Set V} (hM : M.Nonempty) {d r : ℕ} (hd : 0 < d)
    (uniform : ∀ v ∈ M, degree A v = d)
    (even : Even r) (hr : 2 ≤ r) (bound : ∀ v, degree A v ≤ d * r) :
    Nonempty (RegularLift (markedDiagonal M) (2 * d) r (square A)) := by
  apply regularLift (square_signed hA)
  · rw [square_support hA]
    exact conn.boxProd conn
  · obtain ⟨x, hx⟩ := hM
    exact ⟨(x, x), rfl, hx⟩
  · rintro ⟨a,b⟩ ⟨hab : a = b, _⟩ ⟨c,e⟩ ⟨hce : c = e, _⟩
    subst b
    subst e
    by_cases h : a = c <;> simp [square_entry hA, h, hA.diag]
  · omega
  · rintro ⟨a,b⟩ ⟨hab : a = b, hm⟩
    subst b
    rw [square_degree hA]
    change degree A a + degree A a = _
    rw [uniform a hm, two_mul]
  · exact even
  · exact hr
  · intro x
    rw [square_degree hA, Nat.mul_assoc, two_mul]
    exact Nat.add_le_add (bound x.1) (bound x.2)

section Exponential

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def liftLeft : Matrix m m ℂ →+* Matrix (m × n) (m × n) ℂ where
  toFun A := A ⊗ₖ 1
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  map_mul' A B := by
    simpa only [one_mul] using
      (Matrix.mul_kronecker_mul A B (1 : Matrix n n ℂ) (1 : Matrix n n ℂ))

private def liftRight : Matrix n n ℂ →+* Matrix (m × n) (m × n) ℂ where
  toFun B := 1 ⊗ₖ B
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B
  map_mul' A B := by
    simpa only [one_mul] using
      (Matrix.mul_kronecker_mul (1 : Matrix m m ℂ) (1 : Matrix m m ℂ) A B)

private theorem exp_kronecker_sum (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    exp (A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) = exp A ⊗ₖ exp B := by
  have hcomm (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
      Commute (A ⊗ₖ (1 : Matrix n n ℂ)) ((1 : Matrix m m ℂ) ⊗ₖ B) := by
    change (A ⊗ₖ 1) * (1 ⊗ₖ B) = (1 ⊗ₖ B) * (A ⊗ₖ 1)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hL : Continuous (liftLeft (m := m) (n := n)) :=
    continuous_matrix fun i j => (continuous_apply_apply i.1 j.1).mul continuous_const
  have hR : Continuous (liftRight (m := m) (n := n)) :=
    continuous_matrix fun i j => continuous_const.mul (continuous_apply_apply i.2 j.2)
  have eL : exp (A ⊗ₖ (1 : Matrix n n ℂ)) = exp A ⊗ₖ 1 := by
    exact (NormedSpace.map_exp liftLeft hL A).symm
  have eR : exp ((1 : Matrix m m ℂ) ⊗ₖ B) = 1 ⊗ₖ exp B := by
    exact (NormedSpace.map_exp liftRight hR B).symm
  rw [Matrix.exp_add_of_commute _ _ (hcomm A B), eL, eR, ← Matrix.mul_kronecker_mul]
  simp

end Exponential

section Dynamics

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private theorem exp_intertwines (A : Matrix V V ℂ) (B : Matrix W W ℂ)
    (Q : Matrix V W ℂ) (h : A * Q = Q * B) : exp A * Q = Q * exp B := by
  let right : Matrix V V ℂ →+ Matrix V W ℂ :=
    { toFun := (· * Q), map_zero' := Matrix.zero_mul _, map_add' := fun _ _ => Matrix.add_mul _ _ _ }
  let left : Matrix W W ℂ →+ Matrix V W ℂ :=
    { toFun := (Q * ·), map_zero' := Matrix.mul_zero _, map_add' := fun _ _ => Matrix.mul_add _ _ _ }
  have hRight : Continuous right := continuous_matrix fun i j =>
    continuous_finsetSum _ fun k _ => (continuous_apply_apply i k).mul continuous_const
  have hLeft : Continuous left := continuous_matrix fun i j =>
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply_apply k j)
  have power (k : ℕ) : A ^ k * Q = Q * B ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
        ← pow_succ']
  have e₁ := (exp_series_hasSum_exp' (𝕂 := ℚ) A).map right hRight
  have e₂ := (exp_series_hasSum_exp' (𝕂 := ℚ) B).map left hLeft
  change HasSum _ (Q * exp B) at e₂
  apply e₁.unique
  convert e₂ using 1
  funext k
  change ((Nat.factorial k : ℚ)⁻¹ • A ^ k) * Q = Q * ((Nat.factorial k : ℚ)⁻¹ • B ^ k)
  rw [Matrix.smul_mul, Matrix.mul_smul, power]

@[expose] public def walk (A : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ := exp ((t : ℂ) • A)

@[expose] public def Transfers (A : Matrix V V ℂ) (a b : V) (t : ℝ) : Prop :=
  ‖walk A t b a‖ = 1

private theorem walk_square (A : Matrix V V ℂ) (t : ℝ) :
    walk (square A) t = walk A t ⊗ₖ walk A t := by
  unfold walk square
  rw [smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul, exp_kronecker_sum]

omit [Fintype V] [DecidableEq V] in
private theorem signed_adjoint {A : Matrix V V ℂ} (hA : IsSigned A) : Aᴴ = -A := by
  have real (i j : V) : star (A i j) = A i j := by
    rcases hA.entry i j with h | h | h <;> rw [h] <;> simp
  ext i j
  rw [Matrix.conjTranspose_apply, real, hA.skew, Matrix.neg_apply]

private theorem walk_transpose_eq_adjoint {A : Matrix V V ℂ} (hA : IsSigned A) (t : ℝ) :
    (walk A t)ᵀ = (walk A t)ᴴ := by
  unfold walk
  rw [← Matrix.exp_transpose, ← Matrix.exp_conjTranspose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  rcases hA.entry j i with h | h | h <;> simp [h]

private theorem walk_orthogonal {A : Matrix V V ℂ} (hA : IsSigned A) (t : ℝ) :
    (walk A t)ᵀ * walk A t = 1 := by
  rw [walk_transpose_eq_adjoint hA]
  have adj : (((t : ℂ) • A) : Matrix V V ℂ)ᴴ = -((t : ℂ) • A) := by
    rw [Matrix.conjTranspose_smul, signed_adjoint hA]
    simp
  unfold walk
  rw [← Matrix.exp_conjTranspose, adj, ← Matrix.exp_add_of_commute _ _
    (Commute.refl ((t : ℂ) • A)).neg_left, neg_add_cancel, exp_zero]

private theorem walk_unitary {A : Matrix V V ℂ} (hA : IsSigned A) (t : ℝ) :
    (walk A t)ᴴ * walk A t = 1 := by
  rw [← walk_transpose_eq_adjoint hA]
  exact walk_orthogonal hA t

private theorem column_norm {U : Matrix V V ℂ} (hU : Uᴴ * U = 1) (a : V) :
    ∑ x, ‖U x a‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix V V ℂ => M a a) hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have hconj (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
    rw [mul_comm]
    simpa only [Complex.ofReal_pow, Complex.star_def] using Complex.mul_conj' z
  simp_rw [hconj] at h
  exact_mod_cast h

private theorem walk_entry_norm_le_one {A : Matrix V V ℂ} (hA : IsSigned A)
    (t : ℝ) (a b : V) : ‖walk A t b a‖ ≤ 1 := by
  have h := Finset.single_le_sum (f := fun x => ‖walk A t x a‖ ^ 2)
    (fun x _ => sq_nonneg _) (Finset.mem_univ b)
  rw [column_norm (walk_unitary hA t)] at h
  nlinarith [norm_nonneg (walk A t b a)]

private theorem column_of_transfer {A : Matrix V V ℂ} (hA : IsSigned A)
    {t : ℝ} {a b : V} (h : Transfers A a b t) (x : V) :
    walk A t x a = if x = b then walk A t b a else 0 := by
  by_cases hx : x = b
  · simp [hx]
  · rw [ite_eq_right hx, ← norm_eq_zero]
    have hsum := column_norm (walk_unitary hA t) a
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)] at hsum
    change ‖walk A t b a‖ = 1 at h
    rw [h] at hsum
    have hle := Finset.single_le_sum (f := fun v => ‖walk A t v a‖ ^ 2)
      (fun v _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
    nlinarith [sq_nonneg ‖walk A t x a‖]

end Dynamics

section Marked

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℂ} {M : Set V} {d r : ℕ}

private def diagonalMark (a : M) : markedDiagonal M := ⟨(a.val, a.val), rfl, a.property⟩

omit [Fintype V] [DecidableEq V] in
private theorem diagonalMark_surjective : Function.Surjective (diagonalMark (M := M)) := by
  rintro ⟨⟨a, b⟩, hab, ha⟩
  exact ⟨⟨a, ha⟩, Subtype.ext (Prod.ext rfl hab)⟩

variable (L : RegularLift (markedDiagonal M) (2 * d) r (square A))

local instance : Fintype L.vertex := L.finiteVertex
local instance : DecidableEq L.vertex := L.decidableVertex

private theorem lifted_column (a : M) (t : ℝ) (x : L.vertex) :
    walk L.adjacency t x (L.marked (diagonalMark a)) =
      ∑ y, L.Q x y * walk (square A) ((r : ℝ) * t) y (a.val, a.val) := by
  have hi : walk L.adjacency t * L.Q = L.Q * walk (square A) ((r : ℝ) * t) := by
    unfold walk
    apply exp_intertwines
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Matrix.smul_mul, L.intertwines,
      Matrix.mul_smul, Matrix.mul_smul, smul_smul, mul_comm (t : ℂ)]
  have he := congrArg (fun B : Matrix L.vertex (V × V) ℂ => B x (a.val, a.val)) hi
  simp only [Matrix.mul_apply] at he
  change (∑ z, walk L.adjacency t x z * L.Q z (diagonalMark a).val) = _ at he
  simpa only [L.markedColumn, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using he

private theorem marked_column_square (a b : M) (t : ℝ) :
    walk L.adjacency t (L.marked (diagonalMark b)) (L.marked (diagonalMark a)) =
      (walk A ((r : ℝ) * t) b.val a.val) ^ 2 := by
  rw [lifted_column, walk_square]
  simp [L.markedRow, diagonalMark, Matrix.kroneckerMap_apply, pow_two]

private theorem ghost_column_zero (a : M) (t : ℝ) (x : L.vertex)
    (ghost : ∀ y, L.Q x y = 0) :
    walk L.adjacency t x (L.marked (diagonalMark a)) = 0 := by
  simp [lifted_column, ghost]

private theorem off_mark_bound (hA : IsSigned A) (a : M) (t : ℝ) (x : L.vertex)
    (hx : x ∉ Set.range L.marked) :
    ‖walk L.adjacency t x (L.marked (diagonalMark a))‖ ≤ (r : ℝ)⁻¹ := by
  rcases L.otherRows x hx with ghost | ⟨v, _, hv⟩
  · rw [ghost_column_zero L a t x ghost, norm_zero]
    positivity
  · rw [lifted_column, walk_square]
    simp only [hv, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Matrix.kroneckerMap_apply, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have h₁ := walk_entry_norm_le_one hA ((r : ℝ) * t) a.val v.1
    have h₂ := walk_entry_norm_le_one hA ((r : ℝ) * t) a.val v.2
    calc
      _ ≤ (r : ℝ)⁻¹ * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one) (by positivity)
      _ = _ := by ring

private theorem marked_transfer_iff (a b : M) (t : ℝ) :
    Transfers L.adjacency (L.marked (diagonalMark a)) (L.marked (diagonalMark b)) t ↔
      Transfers A a.val b.val ((r : ℝ) * t) := by
  unfold Transfers
  rw [marked_column_square, norm_pow]
  simpa only [one_pow] using
    (sq_eq_sq₀ (norm_nonneg (walk A ((r : ℝ) * t) b.val a.val)) (zero_le_one (α := ℝ)))

private theorem lifted_transfer_iff (hA : IsSigned A) (hr : 2 ≤ r) (a : M)
    (x : L.vertex) (t : ℝ) :
    Transfers L.adjacency (L.marked (diagonalMark a)) x t ↔
      ∃ b : M, L.marked (diagonalMark b) = x ∧ Transfers A a.val b.val ((r : ℝ) * t) := by
  constructor
  · intro ht
    by_cases hx : x ∈ Set.range L.marked
    · obtain ⟨z, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := diagonalMark_surjective z
      exact ⟨b, rfl, (marked_transfer_iff L a b t).mp ht⟩
    · change ‖walk L.adjacency t x (L.marked (diagonalMark a))‖ = 1 at ht
      have hbound := off_mark_bound L hA a t x hx
      rw [ht] at hbound
      have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
      exact (not_le_of_gt (inv_lt_one_of_one_lt₀ hr') hbound).elim
  · rintro ⟨b, rfl, h⟩
    exact (marked_transfer_iff L a b t).mpr h

end Marked

section Times

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The complete class consists of destinations reached at some real time. -/
private def transferClass (A : Matrix V V ℂ) (a : V) : Set V :=
  {b | ∃ t, Transfers A a b t}

@[expose] public def LeastReturn (A : Matrix V V ℂ) (a : V) (T : ℝ) : Prop :=
  IsLeast {t : ℝ | 0 < t ∧ Transfers A a a t} T

@[expose] public def normalizedTimes (A : Matrix V V ℂ) (a : V) (T : ℝ) : Set (AddCircle (1 : ℝ)) :=
  (fun t : ℝ => ((t / T : ℝ) : AddCircle (1 : ℝ))) '' {t | ∃ b, Transfers A a b t}

private theorem degree_moment {A : Matrix V V ℂ} (hA : IsSigned A) (v : V) :
    (((Complex.I • A) ^ 2) : Matrix V V ℂ) v v = (degree A v : ℂ) := by
  rw [pow_two, Matrix.mul_apply, degree, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.smul_apply, Matrix.smul_apply, hA.skew v w]
  rcases hA.entry v w with h | h | h <;> simp [h, Complex.I_mul_I]

private theorem transfer_degree {A : Matrix V V ℂ} (hA : IsSigned A)
    {a b : V} {t : ℝ} (h : Transfers A a b t) : degree A b = degree A a := by
  let U := walk A t
  let H : Matrix V V ℂ := Complex.I • A
  have commute : Commute (H ^ 2) U :=
    (((Commute.refl A).smul_left Complex.I).smul_right (t : ℂ)).pow_left 2 |>.exp_right
  have invariant : Uᴴ * (H ^ 2 * U) = H ^ 2 := by
    rw [commute.eq, ← Matrix.mul_assoc, walk_unitary hA t, one_mul]
  have column (x : V) : U x a = if x = b then U b a else 0 :=
    column_of_transfer hA h x
  have unitNorm : star (U b a) * U b a = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj']
    change ‖U b a‖ = 1 at h
    simp [h]
  have rightEntry (x : V) : (H ^ 2 * U) x a = (H ^ 2) x b * U b a := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ y, if y = b then (H ^ 2) x y * U b a else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        rw [column y, mul_ite, mul_zero]
      _ = _ := by simp
  have leftEntry : (Uᴴ * (H ^ 2 * U)) a a = (H ^ 2) b b := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ x, if x = b then star (U b a) * ((H ^ 2) x b * U b a) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Matrix.conjTranspose_apply, column x, rightEntry x]
        split_ifs <;> simp
      _ = star (U b a) * ((H ^ 2) b b * U b a) := by simp
      _ = _ := by rw [mul_left_comm, unitNorm, mul_one]
  have entry := (congrArg (fun B : Matrix V V ℂ => B a a) invariant).symm.trans leftEntry
  change (((Complex.I • A) ^ 2) : Matrix V V ℂ) a a =
    (((Complex.I • A) ^ 2) : Matrix V V ℂ) b b at entry
  rw [degree_moment hA, degree_moment hA] at entry
  exact_mod_cast entry.symm

private theorem self_mem_transferClass (A : Matrix V V ℂ) (a : V) : a ∈ transferClass A a := by
  exact ⟨0, by simp [Transfers, walk]⟩

private theorem half_period_fails {A : Matrix V V ℂ} {a : V} {T : ℝ}
    (hT : LeastReturn A a T) : ¬ Transfers A a a (T / 2) := by
  have ht : 0 < T := hT.1.1
  intro h
  have lower := hT.2 (show 0 < T / 2 ∧ Transfers A a a (T / 2) from ⟨by positivity, h⟩)
  linarith

private theorem degree_pos_of_leastReturn {A : Matrix V V ℂ} (hA : IsSigned A)
    (conn : (support A hA).Connected) {a : V} {T : ℝ} (hT : LeastReturn A a T) :
    0 < degree A a := by
  by_contra! h
  have hz : (support A hA).degree a = 0 := by
    rw [← degree_eq_graph_degree _ hA]
    omega
  have ha (v : V) : a = v := by
    by_contra hne
    exact SimpleGraph.not_reachable_of_left_degree_zero hne hz (conn.preconnected a v)
  have hzero : A = 0 := by
    ext x y
    rw [← ha x, ← ha y, hA.diag, Matrix.zero_apply]
  exact half_period_fails hT (by simp [Transfers, walk, hzero])

omit [DecidableEq V] in
private theorem degree_le_card (A : Matrix V V ℂ) (v : V) : degree A v ≤ Fintype.card V := by
  unfold degree
  calc
    _ ≤ ∑ _ : V, (1 : ℕ) := Finset.sum_le_sum fun w _ => by split_ifs <;> omega
    _ = _ := by simp

omit [DecidableEq V] in
private theorem exists_even_scale (a : V) {d : ℕ} (hd : 0 < d) (A : Matrix V V ℂ) :
    ∃ r : ℕ, Even r ∧ 2 ≤ r ∧ ∀ v, degree A v ≤ d * r := by
  let : Nonempty V := ⟨a⟩
  have card_pos : 0 < Fintype.card V := Fintype.card_pos
  refine ⟨2 * Fintype.card V, even_iff_exists_two_mul.mpr ⟨Fintype.card V, rfl⟩,
    by omega, fun v => ?_⟩
  calc
    degree A v ≤ Fintype.card V := degree_le_card A v
    _ ≤ 2 * Fintype.card V := by omega
    _ ≤ d * (2 * Fintype.card V) := Nat.le_mul_of_pos_left _ hd

variable {A : Matrix V V ℂ} {a : V} {T : ℝ} {d r : ℕ}
variable (L : RegularLift (markedDiagonal (transferClass A a)) (2 * d) r (square A))

local instance : Fintype L.vertex := L.finiteVertex
local instance : DecidableEq L.vertex := L.decidableVertex

private theorem leastReturn_scaled (hr : 0 < r) (hT : LeastReturn A a T) :
    LeastReturn L.adjacency (L.marked (diagonalMark ⟨a, self_mem_transferClass A a⟩)) (T / r) := by
  let source : transferClass A a := ⟨a, self_mem_transferClass A a⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have cancel (s : ℝ) : (r : ℝ) * (s / r) = s := by field_simp
  constructor
  · refine ⟨div_pos hT.1.1 hr', ?_⟩
    apply (marked_transfer_iff L source source _).mpr
    rw [cancel]
    exact hT.1.2
  · intro t ht
    have h := (marked_transfer_iff L source source t).mp ht.2
    exact (div_le_iff₀ hr').mpr (by
      rw [mul_comm]
      exact hT.2 ⟨mul_pos hr' ht.1, h⟩)

private theorem normalizedTimes_scaled (hA : IsSigned A) (hr : 2 ≤ r) :
    normalizedTimes L.adjacency (L.marked (diagonalMark ⟨a, self_mem_transferClass A a⟩))
      (T / r) = normalizedTimes A a T := by
  let source : transferClass A a := ⟨a, self_mem_transferClass A a⟩
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have scale (t : ℝ) : t / (T / r) = (r : ℝ) * t / T := by
    rw [div_div_eq_mul_div, mul_comm t]
  ext θ
  constructor
  · rintro ⟨t, ⟨x, hx⟩, he⟩
    obtain ⟨b, _, hb⟩ := (lifted_transfer_iff L hA hr source x t).mp hx
    refine ⟨(r : ℝ) * t, ⟨b.val, hb⟩, ?_⟩
    change (((r : ℝ) * t / T : ℝ) : AddCircle (1 : ℝ)) = θ
    rw [← scale]
    exact he
  · rintro ⟨s, ⟨b, hb⟩, he⟩
    let target : transferClass A a := ⟨b, ⟨s, hb⟩⟩
    have cancel : (r : ℝ) * (s / r) = s := by field_simp
    refine ⟨s / r, ⟨L.marked (diagonalMark target), ?_⟩, ?_⟩
    · apply (marked_transfer_iff L source target _).mpr
      rwa [cancel]
    · change (((s / r) / (T / r) : ℝ) : AddCircle (1 : ℝ)) = θ
      rw [scale, cancel]
      exact he

private theorem phase_scaled (hr : 0 < r) (hphase : walk A T a a = 1) :
    walk L.adjacency (T / r) (L.marked (diagonalMark ⟨a, self_mem_transferClass A a⟩))
      (L.marked (diagonalMark ⟨a, self_mem_transferClass A a⟩)) = 1 := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have cancel : (r : ℝ) * (T / r) = T := by field_simp
  rw [marked_column_square, cancel, hphase, one_pow]

/-- Regularization preserves the full normalized image of real transfer times, with the
least positive coordinate-line return divided by an even scale. -/
private theorem regularizes_complete_transfer {A : Matrix V V ℂ} (hA : IsSigned A)
    (conn : (support A hA).Connected) {a : V} {T : ℝ} (hT : LeastReturn A a T)
    (hphase : walk A T a a = 1) :
    ∃ r : ℕ, Even r ∧ 2 ≤ r ∧
      ∃ L : RegularLift (markedDiagonal (transferClass A a)) (2 * degree A a) r (square A),
        letI := L.finiteVertex
        letI := L.decidableVertex
        let p := L.marked (diagonalMark ⟨a, self_mem_transferClass A a⟩)
        LeastReturn L.adjacency p (T / r) ∧
          walk L.adjacency (T / r) p p = 1 ∧
          normalizedTimes L.adjacency p (T / r) = normalizedTimes A a T ∧
          ∀ t, Transfers L.adjacency p p t ↔ Transfers A a a ((r : ℝ) * t) := by
  have hd := degree_pos_of_leastReturn hA conn hT
  obtain ⟨r, even, hr, bound⟩ := exists_even_scale a hd A
  obtain ⟨L⟩ := square_lift hA conn ⟨a, self_mem_transferClass A a⟩ hd
    (fun b ⟨_, hb⟩ => transfer_degree hA hb) even hr bound
  exact ⟨r, even, hr, L, leastReturn_scaled L (by omega) hT, phase_scaled L (by omega) hphase,
    normalizedTimes_scaled L hA hr,
    marked_transfer_iff L ⟨a, self_mem_transferClass A a⟩ ⟨a, self_mem_transferClass A a⟩⟩

end Times

/-- Song's condition (iv), stated for real representatives of classes modulo one. -/
@[expose] public def SongAdmissible (Λ : Set (AddCircle (1 : ℝ))) : Prop :=
  Λ.Finite ∧ 0 ∈ Λ ∧
    ∀ x y : ℝ, (x : AddCircle (1 : ℝ)) ∈ Λ → (y : AddCircle (1 : ℝ)) ∈ Λ →
      ∃ q : ℚ, Real.cos (2 * Real.pi * (x - y)) = (q : ℝ)

/-- A connected unweighted oriented graph realizes a set of normalized transfer times
with return phase `+1`. A least positive return also gives nonstationarity, since
half that return time fails to return to the source line. -/
public structure OrientedTimeRealization (Λ : Set (AddCircle (1 : ℝ))) where
  vertex : Type
  [finiteVertex : Fintype vertex]
  [decidableVertex : DecidableEq vertex]
  adjacency : Matrix vertex vertex ℂ
  signed : IsSigned adjacency
  connected : (support adjacency signed).Connected
  source : vertex
  period : ℝ
  leastReturn : LeastReturn adjacency source period
  phase : walk adjacency period source source = 1
  times : normalizedTimes adjacency source period = Λ

/-- Every connected oriented realization with phase `+1` has a connected regular
oriented realization of positive degree at a period divided by an even integer. -/
public theorem regularize_oriented_time_realization {Λ : Set (AddCircle (1 : ℝ))}
    (X : OrientedTimeRealization Λ) :
    ∃ Y : OrientedTimeRealization Λ, ∃ d r : ℕ,
      letI := Y.finiteVertex
      letI := Y.decidableVertex
      letI := X.finiteVertex
      letI := X.decidableVertex
      0 < d ∧ Even r ∧ 2 ≤ r ∧ Y.period = X.period / r ∧
        (support Y.adjacency Y.signed).IsRegularOfDegree d ∧
        ∀ t, Transfers Y.adjacency Y.source Y.source t ↔
          Transfers X.adjacency X.source X.source ((r : ℝ) * t) := by
  let := X.finiteVertex
  let := X.decidableVertex
  obtain ⟨r, even, hr, L, least, phase, times, returns⟩ :=
    regularizes_complete_transfer X.signed X.connected X.leastReturn X.phase
  let Y : OrientedTimeRealization Λ := {
    vertex := L.vertex
    finiteVertex := L.finiteVertex
    decidableVertex := L.decidableVertex
    adjacency := L.adjacency
    signed := L.signed
    connected := L.connected
    source := L.marked (diagonalMark ⟨X.source, self_mem_transferClass X.adjacency X.source⟩)
    period := X.period / r
    leastReturn := least
    phase := phase
    times := times.trans X.times }
  refine ⟨Y, (2 * degree X.adjacency X.source) * r ^ 2, r, ?_, even, hr, rfl, L.regular, returns⟩
  have hd := degree_pos_of_leastReturn X.signed X.connected X.leastReturn
  positivity

/-- The regular oriented sufficiency direction for Song's admissible sets, conditional on
the connected oriented realization in Theorem 1.1 (iv) → (ii). -/
public theorem song_regular_oriented_realization {Λ : Set (AddCircle (1 : ℝ))}
    (song : ∀ Λ : Set (AddCircle (1 : ℝ)), SongAdmissible Λ →
      Nonempty (OrientedTimeRealization Λ)) (hΛ : SongAdmissible Λ) :
    ∃ Y : OrientedTimeRealization Λ, ∃ d : ℕ,
      letI := Y.finiteVertex
      letI := Y.decidableVertex
      0 < d ∧ (support Y.adjacency Y.signed).IsRegularOfDegree d := by
  obtain ⟨X⟩ := song Λ hΛ
  obtain ⟨Y, d, _, hd, _, _, _, regular, _⟩ := regularize_oriented_time_realization X
  exact ⟨Y, d, hd, regular⟩

end

end D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer
