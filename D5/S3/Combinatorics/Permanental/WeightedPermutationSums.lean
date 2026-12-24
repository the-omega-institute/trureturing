/- GID: D5/S3/Combinatorics/Permanental/WeightedPermutationSums
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permanental/WeightedPermutationSums
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Row-invariant and multiplicative weighted permutation sums over commutative rings. -/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TFAE

/-!
# Weighted permutation sums

For weights `f` on the permutations of `n` letters, with values in a commutative ring, the
weighted sum `∑ σ, f σ * ∏ k, A k (σ k)` specialises to the determinant (`f = sign`) and to the
permanent (`f = 1`). The results determine which weights make the sum invariant under adding a
multiple of one row to another, and which weights make it multiplicative.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permanental.WeightedPermutationSums

open Matrix Equiv Finset

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The weighted permutation sum `d_f(A) = ∑ σ, f σ * ∏ k, A k (σ k)`; the row `k` contributes
its entry in the column `σ k`. -/
def weightedPermSum (f : Perm (Fin n) → R) (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Perm (Fin n), f σ * ∏ k, A k (σ k)

private theorem prod_updateRow (A : Matrix (Fin n) (Fin n) R) (i : Fin n) (v : Fin n → R)
    (σ : Perm (Fin n)) :
    ∏ k, A.updateRow i v k (σ k) = v (σ i) * ∏ k ∈ univ.erase i, A k (σ k) := by
  rw [← mul_prod_erase univ _ (mem_univ i), updateRow_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [updateRow_ne (ne_of_mem_erase hk)]

/-- Linearity in the changed row: the operation adds `t` times the sum with a repeated row. -/
private theorem weightedPermSum_rowAdd (f : Perm (Fin n) → R) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) (t : R) :
    weightedPermSum f (A.updateRow i (A i + t • A j)) =
      weightedPermSum f A + t * weightedPermSum f (A.updateRow i (A j)) := by
  simp only [weightedPermSum, prod_updateRow, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_prod_erase univ (fun k => A k (σ k)) (mem_univ i)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The matrix whose row `k` is the indicator of the columns `σ k` and `σ (swap i j k)`. -/
private def pairMatrix (R : Type*) [CommRing R] (σ : Perm (Fin n)) (i j : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k l => if l = σ k ∨ l = (σ * swap i j) k then 1 else 0

/-- Only two permutations are supported on `pairMatrix`. -/
private theorem supported_iff {i j : Fin n} (σ τ : Perm (Fin n)) :
    (∀ k, τ k = σ k ∨ τ k = (σ * swap i j) k) ↔ τ = σ ∨ τ = σ * swap i j := by
  constructor
  · intro h
    have off : ∀ k, k ≠ i → k ≠ j → τ k = σ k := fun k hi hj => by
      simpa [swap_apply_of_ne_of_ne hi hj] using h k
    have hi : τ i = σ i ∨ τ i = σ j := by simpa using h i
    have hj : τ j = σ j ∨ τ j = σ i := by simpa using h j
    by_cases hij : i = j
    · subst hij
      left
      ext k
      by_cases hk : k = i
      · subst hk; rcases hi with e | e <;> rw [e]
      · rw [off k hk hk]
    rcases hi with hi | hi
    · left
      have hj' : τ j = σ j := hj.resolve_right fun e => hij (τ.injective (hi.trans e.symm))
      ext k
      by_cases h1 : k = i
      · rw [h1, hi]
      by_cases h2 : k = j
      · rw [h2, hj']
      rw [off k h1 h2]
    · right
      have hj' : τ j = σ i := hj.resolve_left fun e => hij (τ.injective (hi.trans e.symm))
      ext k
      by_cases h1 : k = i
      · simp [h1, hi]
      by_cases h2 : k = j
      · simp [h2, hj']
      simp [off k h1 h2, swap_apply_of_ne_of_ne h1 h2]
  · rintro (rfl | rfl) k
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem weightedPermSum_pairMatrix (f : Perm (Fin n) → R) (σ : Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    weightedPermSum f (pairMatrix R σ i j) = f σ + f (σ * swap i j) := by
  have hne : σ ≠ σ * swap i j := fun h => hij <| by
    have := congrArg (fun τ => σ⁻¹ (τ i)) h
    simpa using this
  have hp : ∀ τ : Perm (Fin n), f τ * ∏ k, pairMatrix R σ i j k (τ k) =
      if τ ∈ ({σ, σ * swap i j} : Finset (Perm (Fin n))) then f τ else 0 := fun τ => by
    simp only [pairMatrix, of_apply, prod_boole, mem_univ, true_implies, supported_iff,
      mem_insert, mem_singleton, mul_ite, mul_one, mul_zero]
  simp only [weightedPermSum, hp, sum_ite_mem, univ_inter, sum_pair hne]

private theorem pairMatrix_updateRow (σ : Perm (Fin n)) (i j : Fin n) :
    (pairMatrix R σ i j).updateRow i (pairMatrix R σ i j j) = pairMatrix R σ i j := by
  refine (congrArg _ ?_).trans (updateRow_eq_self _ i)
  ext l
  simp [pairMatrix, or_comm]

/-- **One row operation.** For `i ≠ j` and `t` in `R`, the weighted permutation sum is unchanged
by adding `t` times row `j` to row `i`, for every matrix, exactly when `t` kills every sum
`f σ + f (σ * swap i j)`. -/
theorem weightedPermSum_rowAdd_invariant_iff (f : Perm (Fin n) → R) {i j : Fin n} (hij : i ≠ j)
    (t : R) :
    (∀ A : Matrix (Fin n) (Fin n) R,
        weightedPermSum f (A.updateRow i (A i + t • A j)) = weightedPermSum f A) ↔
      ∀ σ : Perm (Fin n), t * (f σ + f (σ * swap i j)) = 0 := by
  simp only [weightedPermSum_rowAdd, add_eq_left]
  constructor
  · intro h σ
    have := h (pairMatrix R σ i j)
    rwa [pairMatrix_updateRow, weightedPermSum_pairMatrix f σ hij] at this
  · intro h A
    rw [weightedPermSum, mul_sum]
    refine sum_involution (fun σ _ => σ * swap i j) (fun σ _ => ?_) (fun σ _ _ e => ?_)
      (fun _ _ => mem_univ _) (fun σ _ => by simp [mul_assoc])
    · have hprod : ∏ k, A.updateRow i (A j) k ((σ * swap i j) k) =
          ∏ k, A.updateRow i (A j) k (σ k) := by
        refine Fintype.prod_equiv (swap i j) _ _ fun k => ?_
        have hrow : A.updateRow i (A j) (swap i j k) = A.updateRow i (A j) k := by
          by_cases h1 : k = i
          · subst h1; rw [swap_apply_left, updateRow_self, updateRow_ne hij.symm]
          by_cases h2 : k = j
          · subst h2; rw [swap_apply_right, updateRow_self, updateRow_ne hij.symm]
          rw [swap_apply_of_ne_of_ne h1 h2]
        rw [hrow, Perm.mul_apply]
      rw [hprod]
      linear_combination (∏ k, A.updateRow i (A j) k (σ k)) * h σ
    · have := congrArg (fun τ => σ⁻¹ (τ i)) e
      exact hij (by simpa using this.symm)

private theorem eq_sign_of_swap {f : Perm (Fin n) → R}
    (h : ∀ i j : Fin n, i ≠ j → ∀ σ, f σ + f (σ * swap i j) = 0) :
    f = fun σ => f 1 * ((Perm.sign σ : ℤ) : R) := by
  funext σ
  induction σ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ x y hxy ih =>
    rw [eq_neg_of_add_eq_zero_right (h x y hxy σ), ih, Perm.sign_mul, Perm.sign_swap hxy]
    simp

/-- **All row additions.** The weighted permutation sum is unchanged by every operation
`R_i ← R_i + R_j` with `i ≠ j` exactly when the weights are a scalar multiple of the sign. -/
theorem weightedPermSum_rowAdd_invariant_all_iff (f : Perm (Fin n) → R) :
    (∀ i j : Fin n, i ≠ j → ∀ A : Matrix (Fin n) (Fin n) R,
        weightedPermSum f (A.updateRow i (A i + A j)) = weightedPermSum f A) ↔
      ∃ c : R, f = fun σ => c * ((Perm.sign σ : ℤ) : R) := by
  have key := fun (i j : Fin n) (hij : i ≠ j) => weightedPermSum_rowAdd_invariant_iff f hij 1
  simp only [one_smul, one_mul] at key
  constructor
  · exact fun h => ⟨f 1, eq_sign_of_swap fun i j hij => (key i j hij).1 (h i j hij)⟩
  · rintro ⟨c, rfl⟩ i j hij
    exact (key i j hij).2 fun σ => by simp [Perm.sign_swap hij]

private theorem weightedPermSum_sign (c : R) (A : Matrix (Fin n) (Fin n) R) :
    weightedPermSum (fun σ => c * ((Perm.sign σ : ℤ) : R)) A = c * A.det := by
  rw [← det_transpose, det_apply', mul_sum]
  simp only [weightedPermSum, transpose_apply, mul_assoc]

private theorem weightedPermSum_one (f : Perm (Fin n) → R) :
    weightedPermSum f (1 : Matrix (Fin n) (Fin n) R) = f 1 := by
  refine (sum_eq_single 1 (fun σ _ hσ => ?_) (fun h => (h (mem_univ _)).elim)).trans ?_
  · obtain ⟨k, hk⟩ := not_forall.1 (mt Equiv.ext hσ)
    have h0 : (1 : Matrix (Fin n) (Fin n) R) k (σ k) = 0 := one_apply_ne' hk
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ k) h0)
  · have h1 : ∀ k, (1 : Matrix (Fin n) (Fin n) R) k ((1 : Perm (Fin n)) k) = 1 := one_apply_eq
    exact (congrArg (f 1 * ·) (prod_eq_one fun k _ => h1 k)).trans (mul_one _)

private theorem weightedPermSum_transvection (f : Perm (Fin n) → R) {i j : Fin n} (hij : i ≠ j) :
    weightedPermSum f (transvection i j (1 : R)) = f 1 := by
  have h0 : weightedPermSum f ((1 : Matrix (Fin n) (Fin n) R).updateRow i
      ((1 : Matrix (Fin n) (Fin n) R) j)) = 0 := by
    refine sum_eq_zero fun σ _ => ?_
    rw [prod_updateRow]
    by_cases hi : σ i = j
    · have hj : (1 : Matrix (Fin n) (Fin n) R) j (σ j) = 0 :=
        one_apply_ne fun e => hij (σ.injective (hi.trans e))
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _
        (prod_eq_zero (mem_erase.2 ⟨hij.symm, mem_univ j⟩) hj))
    · rw [one_apply_ne (Ne.symm hi), zero_mul, mul_zero]
  rw [← updateRow_eq_transvection, weightedPermSum_rowAdd, h0, weightedPermSum_one]
  simp

private theorem transvection_mul_eq (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    transvection i j (1 : R) * A = A.updateRow i (A i + A j) := by
  ext a b
  by_cases ha : a = i
  · subst ha; simp
  · simp [ha]

/-- **Products.** The weighted permutation sum is multiplicative exactly when the weights are an
idempotent multiple of the sign. -/
theorem weightedPermSum_mul_iff (f : Perm (Fin n) → R) :
    (∀ A B : Matrix (Fin n) (Fin n) R,
        weightedPermSum f (A * B) = weightedPermSum f A * weightedPermSum f B) ↔
      ∃ e : R, e * e = e ∧ f = fun σ => e * ((Perm.sign σ : ℤ) : R) := by
  constructor
  · intro h
    have hone : ∀ A, weightedPermSum f A = f 1 * weightedPermSum f A := fun A => by
      simpa [weightedPermSum_one] using h 1 A
    have he : f 1 * f 1 = f 1 := by simpa [weightedPermSum_one] using (hone 1).symm
    obtain ⟨c, hc⟩ := (weightedPermSum_rowAdd_invariant_all_iff f).1 fun i j hij A => by
      rw [← transvection_mul_eq, h, weightedPermSum_transvection f hij, ← hone]
    have : c = f 1 := by simp [hc]
    exact ⟨f 1, he, this ▸ hc⟩
  · rintro ⟨e, he, rfl⟩ A B
    simp only [weightedPermSum_sign, det_mul]
    linear_combination (-(A.det * B.det)) * he

private theorem weightedPermSum_const_one (A : Matrix (Fin n) (Fin n) R) :
    weightedPermSum (fun _ => 1) A = A.permanent := by
  rw [← permanent_transpose]
  simp [weightedPermSum, permanent]

/-- **The permanent.** For at least two rows, invariance of the permanent under one row addition,
invariance under all row additions, and multiplicativity are each equivalent to `2 = 0`. -/
theorem permanent_rowAdd_mul_tfae (hn : 2 ≤ n) :
    List.TFAE [
      ∃ i j : Fin n, i ≠ j ∧ ∀ A : Matrix (Fin n) (Fin n) R,
        (A.updateRow i (A i + A j)).permanent = A.permanent,
      ∀ i j : Fin n, i ≠ j → ∀ A : Matrix (Fin n) (Fin n) R,
        (A.updateRow i (A i + A j)).permanent = A.permanent,
      ∀ A B : Matrix (Fin n) (Fin n) R, (A * B).permanent = A.permanent * B.permanent,
      (2 : R) = 0] := by
  have one_row : ∀ i j : Fin n, i ≠ j → ((∀ A : Matrix (Fin n) (Fin n) R,
      (A.updateRow i (A i + A j)).permanent = A.permanent) ↔ (2 : R) = 0) := fun i j hij => by
    have := weightedPermSum_rowAdd_invariant_iff (fun _ => (1 : R)) hij 1
    simpa [weightedPermSum_const_one, one_add_one_eq_two] using this
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have mul_iff := weightedPermSum_mul_iff (fun _ : Perm (Fin n) => (1 : R))
  simp only [weightedPermSum_const_one] at mul_iff
  tfae_have 1 → 4 := fun ⟨i, j, hij, h⟩ => (one_row i j hij).1 h
  tfae_have 4 → 2 := fun h i j hij => (one_row i j hij).2 h
  tfae_have 2 → 1 := fun h => ⟨_, _, h01, h _ _ h01⟩
  tfae_have 3 → 4 := fun h => by
    obtain ⟨e, -, he⟩ := mul_iff.1 h
    have h1 := congrFun he 1
    have h2 := congrFun he (swap ⟨0, by omega⟩ ⟨1, by omega⟩)
    simp only [Perm.sign_one, Perm.sign_swap h01, Units.val_one, Units.val_neg, Int.cast_one,
      Int.cast_neg] at h1 h2
    linear_combination h1 + h2
  tfae_have 4 → 3 := fun h => mul_iff.2 ⟨1, one_mul 1, funext fun σ => by
    rcases Int.units_eq_one_or (Perm.sign σ) with e | e
    · simp [e]
    · simp only [e, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linear_combination h⟩
  tfae_finish

end D5.S3.Combinatorics.Permanental.WeightedPermutationSums
