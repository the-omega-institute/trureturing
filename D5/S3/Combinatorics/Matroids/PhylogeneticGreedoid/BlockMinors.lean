/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/BlockMinors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Block determinant factorization and least-exponent estimates. -/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Basic

section

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {R d : Type*} [CommRing R] [DecidableEq d]

private def sigmaFiber {a : d → Type*} (j : d) : a j ≃ {x : Σ l, a l // x.1 = j} :=
{ toFun := fun x => ⟨⟨j, x⟩, rfl⟩
  invFun := fun x => x.property ▸ x.val.2
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨l, x⟩, hl⟩
    dsimp at hl
    subst l
    rfl }

/-- A rectangular dependent block matrix has a zero determinant after any square
enumeration if any row and column block sizes differ. -/
theorem det_blockDiagonal_minor_eq_zero
    {m n : d → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    {k : ℕ} (A : ∀ i, Matrix (m i) (n i) R)
    (u : Fin k ≃ Σ i, m i) (v : Fin k ≃ Σ i, n i)
    (h : ∃ i, Fintype.card (m i) ≠ Fintype.card (n i)) :
    ((Matrix.blockDiagonal' A).submatrix u v).det = 0 := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro π _
  have hex : ∃ j : Fin k, (u (π j)).1 ≠ (v j).1 := by
    by_contra! hall
    obtain ⟨i, hi⟩ := h
    let e : (Σ i, n i) ≃ Σ i, m i := v.symm.trans (π.trans u)
    have he (x : Σ i, n i) : (e x).1 = x.1 := by
      simpa [e] using hall (v.symm x)
    have hes (x : Σ i, m i) : (e.symm x).1 = x.1 := by
      simpa using (he (e.symm x)).symm
    let fiberN := {x : Σ j, n j // x.1 = i}
    let fiberM := {x : Σ j, m j // x.1 = i}
    let ef : fiberN ≃ fiberM :=
      { toFun := fun x => ⟨e x, (he x).trans x.property⟩
        invFun := fun x => ⟨e.symm x, (hes x).trans x.property⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun x => Subtype.ext (e.apply_symm_apply x) }
    exact hi (Fintype.card_congr ((sigmaFiber (a := m) i).trans (ef.symm.trans (sigmaFiber (a := n) i).symm)))
  obtain ⟨j, hj⟩ := hex
  rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
  exact Matrix.blockDiagonal'_apply_ne A _ _ hj

/-- Balanced minors in block order factor, with the independent row scalings
appearing exactly once. The block dimensions and subset sizes can be zero. -/
theorem det_blockDiagonal_scaled_minor [Fintype d] [LinearOrder d]
    {n k : d → ℕ} (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R)
    (scale : ∀ i, Fin (n i) → R)
    (u v : ∀ i, Fin (k i) → Fin (n i))
    (e : Fin (∑ i, k i) ≃ Σ i, Fin (k i)) :
    ((Matrix.blockDiagonal' (fun i => Matrix.diagonal (scale i) * A i)).submatrix
      ((fun x : Σ i, Fin (k i) => ⟨x.1, u x.1 x.2⟩) ∘ e)
      ((fun x : Σ i, Fin (k i) => ⟨x.1, v x.1 x.2⟩) ∘ e)).det =
    ∏ i, (∏ j, scale i (u i j)) * ((A i).submatrix (u i) (v i)).det := by
  let B (i : d) :=
    Matrix.diagonal (scale i ∘ u i) * (A i).submatrix (u i) (v i)
  have hblock :
      (Matrix.blockDiagonal' (fun i => Matrix.diagonal (scale i) * A i)).submatrix
        (fun x : Σ i, Fin (k i) => ⟨x.1, u x.1 x.2⟩)
        (fun x : Σ i, Fin (k i) => ⟨x.1, v x.1 x.2⟩) = Matrix.blockDiagonal' B := by
    ext ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst j
      simp [B, Matrix.blockDiagonal'_apply_eq, Matrix.diagonal_mul]
    · simp [Matrix.blockDiagonal'_apply_ne, hij]
  rw [← Matrix.submatrix_submatrix, hblock, Matrix.det_submatrix_equiv_self]
  have ht : (Matrix.blockDiagonal' B).BlockTriangular Sigma.fst :=
    Matrix.blockTriangular_blockDiagonal' B
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  have hB : (Matrix.blockDiagonal' B).toSquareBlock Sigma.fst i =
      (B i).submatrix (sigmaFiber i).symm (sigmaFiber i).symm := by
    ext ⟨⟨j, x⟩, hj⟩ ⟨⟨l, y⟩, hl⟩
    change j = i at hj
    change l = i at hl
    subst j l
    exact Matrix.blockDiagonal'_apply_eq B i x y
  rw [hB, Matrix.det_submatrix_equiv_self]
  simp [B, Matrix.det_mul, Matrix.det_diagonal]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Choosing the first k rows minimizes the sum for monotone row exponents. -/
theorem sum_prefix_le_orderEmbedding {k n : ℕ} (hk : k ≤ n)
    (c : Fin n → Γ) (hc : Monotone c) (u : Fin k ↪o Fin n) :
    (∑ j : Fin k, c (Fin.castLE hk j)) ≤ ∑ j : Fin k, c (u j) := by
  apply Finset.sum_le_sum
  intro j _
  apply hc
  change j.val ≤ (u j).val
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    clear * - u j
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h : (u j.castSucc).val < (u j.succ).val :=
        u.strictMono Fin.castSucc_lt_succ
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

theorem min_edge_exponent {k n : ℕ} (hk : k ≤ n)
    (φ : ℕ → Γ) (hc : Monotone fun j : Fin n => φ j.val - φ (j.val + 1)) :
    (∑ j : Fin k, (φ (Fin.castLE hk j).val - φ ((Fin.castLE hk j).val + 1))) =
      φ 0 - φ k ∧
    ∀ u : Fin k ↪o Fin n, φ 0 - φ k ≤ ∑ j : Fin k, (φ (u j).val - φ ((u j).val + 1)) := by
  have ht : (∑ j : Fin k, (φ j.val - φ (j.val + 1))) = φ 0 - φ k := by
    calc
      _ = ∑ j ∈ Finset.range k, (φ j - φ (j + 1)) :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ => φ j - φ (j + 1)) k
      _ = _ := by
        clear * - φ
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih, sub_add_sub_cancel]
  refine ⟨ht, fun u => ?_⟩
  rw [← ht]
  exact sum_prefix_le_orderEmbedding hk (fun j => φ j.val - φ (j.val + 1)) hc u

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end

section

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {R κ : Type*} [CommRing R] [Fintype κ] {k : ℕ}

private theorem det_mul_eq_sum_injective
    [DecidablePred (Function.Injective : (Fin k → κ) → Prop)]
    (U : Matrix (Fin k) κ R) (B : Matrix κ (Fin k) R) :
    (U * B).det =
      ∑ f : Fin k → κ with Function.Injective f,
        (∏ i, U i (f i)) * (B.submatrix f id).det := by
  classical
  have h :
      (U * B).det =
        ∑ f : Fin k → κ, (∏ i, U i (f i)) * (B.submatrix f id).det := by
    calc
      (U * B).det = (B.transpose * U.transpose).det := by
        rw [← Matrix.transpose_mul, Matrix.det_transpose]
      _ = ∑ f : Fin k → κ, ∑ π : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign π : ℤ) : R) * ∏ i, B (f i) (π i) * U i (f i) := by
        simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply,
          Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f _
        rw [← Matrix.det_transpose (B.submatrix f id), Matrix.det_apply', Finset.mul_sum]
        simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib]
        apply Finset.sum_congr rfl
        intro π _
        ac_rfl
  rw [h]
  apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
  intro f _ hf
  have hn : ¬ Function.Injective f := by simpa using hf
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨i, j, hij, hne⟩ := hn
  have hz : (B.submatrix f id).det = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    ext a
    exact congrArg (fun x => B x a) hij
  rw [hz, mul_zero]

variable [LinearOrder κ]

/-- Cauchy–Binet for a rectangular product, with one term per ordered
enumeration of an intermediate column set. -/
theorem cauchy_binet (U : Matrix (Fin k) κ R) (B : Matrix κ (Fin k) R) :
    (U * B).det =
      ∑ e : Fin k ↪o κ, (U.submatrix id e).det * (B.submatrix e id).det := by
  classical
  let s : Finset (Fin k → κ) := univ.filter Function.Injective
  let choose (e : (Fin k ↪o κ) × Equiv.Perm (Fin k)) : Fin k → κ := e.1 ∘ e.2
  have hmem (e : (Fin k ↪o κ) × Equiv.Perm (Fin k)) : choose e ∈ s :=
    mem_filter.mpr ⟨mem_univ _, e.1.injective.comp e.2.injective⟩
  have hchoose : Function.Injective choose := by
    rintro ⟨e, π⟩ ⟨f, τ⟩ h
    have hset : Set.range e = Set.range f := by
      simpa only [choose, Set.range_comp, Equiv.range_eq_univ, Set.image_univ] using
        congrArg Set.range h
    have he : e = f := by
      apply Set.powersetCard.ofFinEmbEquiv.injective
      apply Subtype.ext
      ext x
      change x ∈ Set.powersetCard.ofFinEmbEquiv e ↔ x ∈ Set.powersetCard.ofFinEmbEquiv f
      rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
        Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range, hset]
    subst f
    have hperm : π = τ := Equiv.ext fun i => e.injective (congrFun h i)
    subst τ
    rfl
  have hsurj (f : Fin k → κ) (hf : f ∈ s) : ∃ e, choose e = f := by
    let a : Fin k ↪ κ := ⟨f, (mem_filter.mp hf).2⟩
    let b := Set.powersetCard.ofFinEmb k κ a
    let e := Set.powersetCard.ofFinEmbEquiv.symm b
    let eb := (Set.powersetCard.orderIsoOfFin b).toEquiv
    let fb : Fin k ≃ b.val := Equiv.ofBijective
      (fun j => ⟨f j, by
        change f j ∈ univ.map a
        exact mem_map.mpr ⟨j, mem_univ _, rfl⟩⟩)
      ⟨fun i j h => a.injective (congrArg Subtype.val h), by
        intro x
        obtain ⟨j, _, hj⟩ := mem_map.mp x.property
        exact ⟨j, Subtype.ext hj⟩⟩
    refine ⟨(e, fb.trans eb.symm), ?_⟩
    funext j
    change (eb (eb.symm (fb j))).val = f j
    rw [Equiv.apply_symm_apply]
    rfl
  rw [det_mul_eq_sum_injective]
  change (∑ f ∈ s, _) = _
  calc
    _ = ∑ x : (Fin k ↪o κ) × Equiv.Perm (Fin k),
        (∏ i, U i (choose x i)) * (B.submatrix (choose x) id).det := by
      symm
      exact Finset.sum_bij (fun x _ => choose x) (fun x _ => hmem x)
        (fun _ _ _ _ hx => hchoose hx) (fun f hf => let ⟨x, hx⟩ := hsurj f hf; ⟨x, mem_univ _, hx⟩)
        (fun _ _ => rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Matrix.det_transpose (U.submatrix id e), Matrix.det_apply', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro π _
      have h : B.submatrix (choose (e, π)) id = (B.submatrix e id).submatrix π id := rfl
      rw [h, Matrix.det_permute]
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, choose, Function.comp_apply]
      ac_rfl

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end

section

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {A Γ : Type*} [CommRing A] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The vanishing condition below a candidate exponent. It is also meaningful
for the zero element or before proving the candidate coefficient nonzero. -/
def Below (x : AddMonoidAlgebra A Γ) (a : Γ) : Prop :=
  ∀ b < a, x.coeff b = 0

theorem coeff_mul_at_or_below (x y : AddMonoidAlgebra A Γ) (a b g : Γ)
    (hx : Below x a) (hy : Below y b) (hg : g ≤ a + b) :
    (x * y).coeff g = if g = a + b then x.coeff a * y.coeff b else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  change (∑ j ∈ x.coeff.support, x.coeff j * y.coeff (-j + g)) = _
  have hlower (j : Γ) (hj : j ∈ x.coeff.support) : a ≤ j :=
    le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hj) (hx j h)
  have hterm (j : Γ) (hj : j ∈ x.coeff.support) (h : g < j + b) :
      x.coeff j * y.coeff (-j + g) = 0 := by
    rw [hy _ ((neg_add_lt_iff_lt_add).mpr h), mul_zero]
  by_cases hga : g = a + b
  · subst g
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · simp
    · intro j hj hja
      exact hterm j hj (add_lt_add_left (lt_of_le_of_ne (hlower j hj) (Ne.symm hja)) b)
    · intro ha
      rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
  · rw [ite_eq_right hga]
    exact Finset.sum_eq_zero fun j hj =>
      hterm j hj ((lt_of_le_of_ne hg hga).trans_le (add_le_add_left (hlower j hj) b))

/-- For a product of factors admitting given exponent lower bounds, the sum of
the bounds is a lower bound and the coefficient there is the product of the
coefficients at the bounds. -/
theorem prod_at_or_below {ι : Type*} (s : Finset ι)
    (x : ι → AddMonoidAlgebra A Γ) (a : ι → Γ)
    (h : ∀ i ∈ s, Below (x i) (a i)) :
    Below (∏ i ∈ s, x i) (∑ i ∈ s, a i) ∧
      (∏ i ∈ s, x i).coeff (∑ i ∈ s, a i) = ∏ i ∈ s, (x i).coeff (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    constructor
    · intro b hb
      simp [AddMonoidAlgebra.one_def, ne_of_gt hb]
    · simp [AddMonoidAlgebra.one_def]
  | insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    obtain ⟨hs, hprod⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi := h i (Finset.mem_insert_self i s)
    constructor
    · intro b hb
      rw [coeff_mul_at_or_below _ _ _ _ _ hi hs hb.le, ite_eq_right (ne_of_lt hb)]
    · rw [coeff_mul_at_or_below _ _ _ _ _ hi hs le_rfl, ite_eq_left rfl, hprod]

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end

section

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

/-- The Cauchy–Binet expansion after restricting the outside rows and columns. -/
theorem minor_mul_cauchy_binet {R κ ι ω : Type*} [CommRing R]
    [Fintype κ] [LinearOrder κ] {k : ℕ}
    (U : Matrix ι κ R) (D : Matrix κ ω R) (u : Fin k → ι) (v : Fin k → ω) :
    ((U * D).submatrix u v).det =
      ∑ j : Fin k ↪o κ, (U.submatrix u j).det * (D.submatrix j v).det := by
  rw [Matrix.submatrix_mul U D u id v Function.bijective_id, cauchy_binet]
  apply Finset.sum_congr rfl
  intro j _
  rfl

variable {A Γ d : Type*} [CommRing A] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [Fintype d] [LinearOrder d]

/-- Simultaneous lower bound and exact coefficient for a balanced scaled block
minor. The factors are the selected child minors and the row monomials. -/
theorem scaled_block_minor_coeff {n k : d → ℕ}
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (AddMonoidAlgebra A Γ))
    (c : ∀ i, Fin (n i) → Γ) (a : d → Γ)
    (u v : ∀ i, Fin (k i) → Fin (n i))
    (e : Fin (∑ i, k i) ≃ Σ i, Fin (k i))
    (h : ∀ i, Below ((M i).submatrix (u i) (v i)).det (a i)) :
    let D := Matrix.blockDiagonal' fun i =>
      Matrix.diagonal (fun j => AddMonoidAlgebra.single (c i j) 1) * M i
    let p := (D.submatrix
      ((fun x : Σ i, Fin (k i) => ⟨x.1, u x.1 x.2⟩) ∘ e)
      ((fun x : Σ i, Fin (k i) => ⟨x.1, v x.1 x.2⟩) ∘ e)).det
    let q := ∑ i, ((∑ j, c i (u i j)) + a i)
    Below p q ∧ p.coeff q = ∏ i, (((M i).submatrix (u i) (v i)).det.coeff (a i)) := by
  dsimp only
  rw [det_blockDiagonal_scaled_minor]
  simp only [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  let b (i : d) := ∑ j, c i (u i j)
  let p (i : d) := ((M i).submatrix (u i) (v i)).det
  have hl (i : d) : Below (AddMonoidAlgebra.single (b i) (1 : A) * p i) (b i + a i) := by
    intro g hg
    have hs : -b i + g < a i := neg_add_lt_iff_lt_add.mpr hg
    rw [AddMonoidAlgebra.coeff_single_mul_apply, h i _ hs, mul_zero]
  have hcoeff (i : d) :
      (AddMonoidAlgebra.single (b i) (1 : A) * p i).coeff (b i + a i) = (p i).coeff (a i) := by
    simp
  have hprod := prod_at_or_below Finset.univ
    (fun i => AddMonoidAlgebra.single (b i) (1 : A) * p i) (fun i => b i + a i)
    (fun i _ => hl i)
  simpa only [hcoeff] using hprod

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end
