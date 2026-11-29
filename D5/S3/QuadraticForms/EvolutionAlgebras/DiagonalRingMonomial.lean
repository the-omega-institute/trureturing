/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/DiagonalRingMonomial
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/DiagonalRingMonomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Invertible matrices preserving perfect diagonal products decompose over orthogonal idempotents. -/

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Idempotents

import OmegaBuild.Commands

/-!
# Permutation components of an automorphism of a perfect diagonal product

The matrix convention is row to column: on the component for `σ`, row `i`
has its unit in column `σ i`. Thus the corresponding basis action is indexed
by `σ.symm`. The coefficient ring may be disconnected or nonreduced.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.DiagonalRingMonomial

open scoped BigOperators Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- If a power of each entry of a unimodular row annihilates an element, that element is zero. -/
private theorem eq_zero_of_unimodular_pow (a b : ι → R) (h : ∑ i, a i * b i = 1)
    (c : R) (n : ℕ) (hc : ∀ i, a i ^ n * c = 0) : c = 0 := by
  let I : Ideal R := (⊥ : Submodule R R).colon {c}
  have hmem (r : R) : r ∈ I ↔ r * c = 0 := by simp [I, smul_eq_mul]
  have hrad : I.radical = ⊤ := by
    apply (Ideal.eq_top_iff_one I.radical).mpr
    rw [← h]
    exact I.radical.sum_mem fun i _ =>
      I.radical.mul_mem_right (b i) (Ideal.mem_radical_iff.mpr ⟨n, (hmem _).mpr (hc i)⟩)
  have htop := Ideal.radical_eq_top.mp hrad
  simpa using (hmem 1).mp ((Ideal.eq_top_iff_one I).mp htop)

variable (A B : Matrix ι ι R)

private theorem row_unimodular (hAB : A * B = 1) (i : ι) :
    ∑ j, A i j * B j i = 1 := by
  simpa [Matrix.mul_apply] using congrFun (congrFun hAB i) i

/-- Mixed products of arity at least two force distinct entries of each row
to annihilate one another over the original ring. -/
theorem row_orthogonal_of_mixed {m : ℕ} (hm : 2 ≤ m) (hAB : A * B = 1)
    (hmix : ∀ (t : Fin m → ι), (∃ k l, t k ≠ t l) → ∀ i, ∏ k, A i (t k) = 0) :
    ∀ i j k, j ≠ k → A i j * A i k = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hm
  obtain rfl : m = n + 2 := by omega
  intro i j k hjk
  apply eq_zero_of_unimodular_pow (A i) (fun l => B l i) (row_unimodular A B hAB i) _ n
  intro l
  let t : Fin (n + 2) → ι := Fin.cons j (Fin.cons k (fun _ => l))
  have ht : ∃ p q, t p ≠ t q :=
    ⟨0, Fin.succ 0, by simpa [t] using hjk⟩
  have hz := hmix t ht i
  have heq : (∏ p, A i (t p)) = A i j * (A i k * A i l ^ n) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [t, Finset.prod_const]
  rw [heq] at hz
  simpa [mul_comm, mul_left_comm, mul_assoc] using hz

/-- The support idempotent of entry `(i,j)`, using an inverse matrix. -/
def entryIdempotent (i j : ι) : R := A i j * B j i

variable {A B}

theorem entryIdempotent_partition (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) (i : ι) :
    CompleteOrthogonalIdempotents (entryIdempotent A B i) := by
  apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
  refine ⟨?_, row_unimodular A B hAB i⟩
  intro j k hjk
  unfold entryIdempotent
  calc
    (A i j * B j i) * (A i k * B k i) = (A i j * A i k) * (B j i * B k i) := by ac_rfl
    _ = 0 := by rw [hrow i j k hjk, zero_mul]

theorem entryIdempotent_mul_entry (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) (i j : ι) :
    entryIdempotent A B i j * A i j = A i j := by
  have hz (k : ι) (hk : k ≠ j) : entryIdempotent A B i k * A i j = 0 := by
    unfold entryIdempotent
    rw [mul_right_comm, hrow i k j hk, zero_mul]
  calc
    entryIdempotent A B i j * A i j = ∑ k, entryIdempotent A B i k * A i j := by
      rw [Finset.sum_eq_single j (fun k _ hk => hz k hk) (by simp)]
    _ = A i j := by
      rw [← Finset.sum_mul, (entryIdempotent_partition hAB hrow i).complete, one_mul]

variable (A B)

/-- The joint support of the entries selected by a row-to-column function. -/
def assignmentIdempotent (f : ι → ι) : R := ∏ i, entryIdempotent A B i (f i)

/-- The permutation component, with the permutation sending rows to columns. -/
def permutationIdempotent (σ : Equiv.Perm ι) : R := assignmentIdempotent A B σ

variable {A B}

theorem assignmentIdempotent_mul_entryIdempotent (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) (f : ι → ι) (i j : ι) :
    assignmentIdempotent A B f * entryIdempotent A B i j =
      if j = f i then assignmentIdempotent A B f else 0 := by
  have hfactor : (∏ r ∈ Finset.univ.erase i, entryIdempotent A B r (f r)) *
      entryIdempotent A B i (f i) = assignmentIdempotent A B f :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  rw [← hfactor, mul_assoc]
  rcases eq_or_ne j (f i) with rfl | h
  · rw [(entryIdempotent_partition hAB hrow i).idem (f i) |>.eq, ite_eq_left rfl]
  · rw [(entryIdempotent_partition hAB hrow i).ortho h.symm, mul_zero, ite_eq_right h]

private theorem assignment_mul_entry_of_ne (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) (f : ι → ι) {i j : ι}
    (hj : j ≠ f i) : assignmentIdempotent A B f * A i j = 0 := by
  calc
    assignmentIdempotent A B f * A i j =
        assignmentIdempotent A B f * (entryIdempotent A B i j * A i j) := by
      rw [entryIdempotent_mul_entry hAB hrow]
    _ = 0 := by rw [← mul_assoc, assignmentIdempotent_mul_entryIdempotent hAB hrow,
      ite_eq_right hj, zero_mul]

private theorem assignment_mul_inverse (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) (f : ι → ι) (i : ι) :
    assignmentIdempotent A B f * A i (f i) * B (f i) i = assignmentIdempotent A B f := by
  rw [mul_assoc, ← entryIdempotent, assignmentIdempotent_mul_entryIdempotent hAB hrow,
    ite_eq_left rfl]

/-- A row selection assigning the same column to distinct rows has zero support. -/
theorem assignmentIdempotent_eq_zero (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) {f : ι → ι}
    (hf : ¬ Function.Injective f) : assignmentIdempotent A B f = 0 := by
  classical
  obtain ⟨i, k, hik, hne⟩ := Function.not_injective_iff.mp hf
  let e := assignmentIdempotent A B f
  have hz : e * A i (f i) * B (f i) k = 0 := by
    have hab : (A * B) i k = 0 := by rw [hAB, Matrix.one_apply_ne hne]
    calc
      e * A i (f i) * B (f i) k = ∑ j, e * (A i j * B j k) := by
        rw [Finset.sum_eq_single (f i) _ (by simp), mul_assoc]
        intro j _ hj
        rw [← mul_assoc, assignment_mul_entry_of_ne hAB hrow f hj, zero_mul]
      _ = e * (A * B) i k := by rw [Matrix.mul_apply, Finset.mul_sum]
      _ = 0 := by rw [hab, mul_zero]
  have hi := assignment_mul_inverse hAB hrow f i
  have hk := assignment_mul_inverse hAB hrow f k
  change e * A i (f i) * B (f i) i = e at hi
  change e * A k (f k) * B (f k) k = e at hk
  have hb : e * B (f i) k = 0 := by
    calc
      e * B (f i) k = (e * A i (f i) * B (f i) i) * B (f i) k := by rw [hi]
      _ = (e * A i (f i) * B (f i) k) * B (f i) i := by ac_rfl
      _ = 0 := by rw [hz, zero_mul]
  calc
    e = e * A k (f k) * B (f k) k := hk.symm
    _ = 0 := by rw [← hik, mul_right_comm, hb, zero_mul]

/-- The canonical components are a complete orthogonal family of idempotents. -/
theorem permutationIdempotent_partition (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) :
    CompleteOrthogonalIdempotents (permutationIdempotent A B) := by
  classical
  apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
  constructor
  · intro σ τ hστ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra! h
      exact hστ (Equiv.ext h)
    change assignmentIdempotent A B σ * assignmentIdempotent A B τ = 0
    have hfactor : (∏ r ∈ Finset.univ.erase i, entryIdempotent A B r (τ r)) *
        entryIdempotent A B i (τ i) = assignmentIdempotent A B τ :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    rw [← hfactor, ← mul_assoc, mul_right_comm, assignmentIdempotent_mul_entryIdempotent hAB hrow,
      ite_eq_right hi.symm, zero_mul]
  · have hall : ∑ f : ι → ι, assignmentIdempotent A B f = 1 := by
      unfold assignmentIdempotent
      rw [← Fintype.prod_sum]
      simp_rw [(entryIdempotent_partition hAB hrow _).complete, Finset.prod_const_one]
    let emb : Equiv.Perm ι ↪ (ι → ι) := ⟨fun σ => σ, fun {_ _} h => Equiv.ext (congrFun h)⟩
    have hs : ∑ f ∈ Finset.univ.map emb, assignmentIdempotent A B f =
        ∑ f : ι → ι, assignmentIdempotent A B f := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro f _ hf
      apply assignmentIdempotent_eq_zero hAB hrow
      intro h
      apply hf
      exact Finset.mem_map.mpr ⟨Equiv.ofBijective f ⟨h, Finite.injective_iff_surjective.mp h⟩,
        Finset.mem_univ _, rfl⟩
    rw [Finset.sum_map] at hs
    exact hs.trans hall

/-- Projection of matrix entries onto a permutation component. -/
theorem permutation_mul_entry (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) (σ : Equiv.Perm ι) (i j : ι) :
    permutationIdempotent A B σ * A i j =
      if j = σ i then permutationIdempotent A B σ * A i (σ i) else 0 := by
  split
  · rename_i h
    rw [h]
  · exact assignment_mul_entry_of_ne hAB hrow σ ‹j ≠ σ i›

/-- Projection of matrix-vector multiplication onto a permutation component. -/
theorem permutation_mul_mulVec (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0)
    (σ : Equiv.Perm ι) (x : ι → R) (i : ι) :
    permutationIdempotent A B σ * (A *ᵥ x) i =
      (permutationIdempotent A B σ * A i (σ i)) * x (σ i) := by
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_eq_single (σ i)]
  · rw [mul_assoc]
  · intro j _ hj
    rw [← mul_assoc, permutation_mul_entry hAB hrow, ite_eq_right hj, zero_mul]
  · simp

/-- Any decomposition with the prescribed support is the displayed one. -/
theorem permutationIdempotent_unique (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) (q : Equiv.Perm ι → R)
    (hsum : ∑ σ, q σ = 1)
    (hsupp : ∀ σ i j, j ≠ σ i → q σ * A i j = 0) :
    q = permutationIdempotent A B := by
  classical
  have hzero {σ τ : Equiv.Perm ι} (hne : σ ≠ τ) : q σ * permutationIdempotent A B τ = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, τ i ≠ σ i := by
      by_contra! h
      exact hne (Equiv.ext (fun i => (h i).symm))
    change q σ * assignmentIdempotent A B τ = 0
    unfold assignmentIdempotent
    rw [← Finset.prod_erase_mul Finset.univ (fun r => entryIdempotent A B r (τ r))
      (Finset.mem_univ i), ← mul_assoc, mul_right_comm, entryIdempotent, ← mul_assoc,
      hsupp σ i (τ i) hi, zero_mul, zero_mul]
  funext σ
  calc
    q σ = ∑ τ, q σ * permutationIdempotent A B τ := by
      rw [← Finset.mul_sum, (permutationIdempotent_partition hAB hrow).complete, mul_one]
    _ = q σ * permutationIdempotent A B σ := by
      rw [Finset.sum_eq_single σ (fun τ _ ht => hzero ht.symm) (by simp)]
    _ = ∑ τ, q τ * permutationIdempotent A B σ := by
      rw [Finset.sum_eq_single σ (fun τ _ ht => hzero ht) (by simp)]
    _ = permutationIdempotent A B σ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The unital projection to the actual corner ring with identity `e i`. -/
def cornerProjection {I : Type*} [Fintype I] {e : I → R}
    (he : CompleteOrthogonalIdempotents e) (i : I) : R →+* (he.idem i).Corner :=
  (Pi.evalRingHom (fun j => (he.idem j).Corner) i).comp he.ringEquivOfComm.toRingHom

theorem cornerProjection_val {I : Type*} [Fintype I] {e : I → R}
    (he : CompleteOrthogonalIdempotents e) (i : I) (x : R) :
    (cornerProjection he i x).val = e i * x := by
  change e i * x * e i = e i * x
  rw [mul_right_comm, (he.idem i).eq]

/-- The projected inverse entry multiplies the selected entry to the
identity of the corner, whose underlying element is the idempotent. -/
theorem corner_entry_mul_inverse (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0)
    (σ : Equiv.Perm ι) (i : ι) :
    let he := permutationIdempotent_partition hAB hrow
    cornerProjection he σ (A i (σ i)) * cornerProjection he σ (B (σ i) i) = 1 := by
  let he := permutationIdempotent_partition hAB hrow
  change cornerProjection he σ (A i (σ i)) * cornerProjection he σ (B (σ i) i) = 1
  apply Subtype.ext
  change (cornerProjection he σ (A i (σ i))).val *
      (cornerProjection he σ (B (σ i) i)).val = permutationIdempotent A B σ
  rw [cornerProjection_val, cornerProjection_val]
  let e := permutationIdempotent A B σ
  change (e * A i (σ i)) * (e * B (σ i) i) = e
  calc
    (e * A i (σ i)) * (e * B (σ i) i) = (e * e) * A i (σ i) * B (σ i) i := by ac_rfl
    _ = e := by rw [(he.idem σ).eq]; exact assignment_mul_inverse hAB hrow σ i

/-- The equations of a monomial matrix hold in each corner, including
when the corner has nonzero nilpotent elements. -/
structure PermutationDecomposition (A B : Matrix ι ι R) : Prop where
  partition : CompleteOrthogonalIdempotents (permutationIdempotent A B)
  corner_entry : ∀ (σ : Equiv.Perm ι) (i j : ι),
    A.map (cornerProjection partition σ) i j =
      if j = σ i then cornerProjection partition σ (A i (σ i)) else 0
  corner_unit : ∀ (σ : Equiv.Perm ι) (i : ι),
    IsUnit (cornerProjection partition σ (A i (σ i)))
  corner_inverse : ∀ (σ : Equiv.Perm ι) (i : ι),
    cornerProjection partition σ (A i (σ i)) * cornerProjection partition σ (B (σ i) i) = 1
  action : ∀ (σ : Equiv.Perm ι) (x : ι → R) (i : ι),
    permutationIdempotent A B σ * (A *ᵥ x) i =
      (permutationIdempotent A B σ * A i (σ i)) * x (σ i)
  unique : ∀ (q : Equiv.Perm ι → R), (∑ σ, q σ = 1) →
    (∀ σ i j, j ≠ σ i → q σ * A i j = 0) → q = permutationIdempotent A B

theorem permutationDecomposition_of_row_orthogonal (hAB : A * B = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) :
    PermutationDecomposition A B := by
  let he := permutationIdempotent_partition hAB hrow
  refine ⟨he, ?_, ?_, corner_entry_mul_inverse hAB hrow,
    permutation_mul_mulVec hAB hrow, permutationIdempotent_unique hAB hrow⟩
  · intro σ i j
    change cornerProjection he σ (A i j) = _
    split
    · rename_i h
      rw [h]
    · apply Subtype.ext
      change (cornerProjection he σ (A i j)).val = 0
      rw [cornerProjection_val, permutation_mul_entry hAB hrow, ite_eq_right ‹j ≠ σ i›]
  · intro σ i
    exact IsUnit.of_mul_eq_one _ (corner_entry_mul_inverse hAB hrow σ i)

/-- The projected matrix acts by permuting coordinates and multiplying
by the selected units inside the corner ring. -/
theorem corner_mulVec (h : PermutationDecomposition A B) (σ : Equiv.Perm ι)
    (x : ι → (h.partition.idem σ).Corner) (i : ι) :
    (A.map (cornerProjection h.partition σ) *ᵥ x) i =
      cornerProjection h.partition σ (A i (σ i)) * x (σ i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ i)]
  · rw [h.corner_entry, ite_eq_left rfl]
  · intro j _ hj
    rw [h.corner_entry, ite_eq_right hj, zero_mul]
  · simp

/-- The partition recovers the matrix by summing the projections. -/
theorem matrix_eq_sum_projections (h : PermutationDecomposition A B) :
    A = ∑ σ : Equiv.Perm ι, permutationIdempotent A B σ • A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, h.partition.complete, one_mul]

/-- A right inverse gives the same supports as any other right inverse. -/
theorem permutationIdempotents_eq_of_rightInverse {B' : Matrix ι ι R}
    (hAB : A * B = 1) (hAB' : A * B' = 1)
    (hrow : ∀ i j k, j ≠ k → A i j * A i k = 0) :
    permutationIdempotent A B' = permutationIdempotent A B := by
  apply permutationIdempotent_unique hAB hrow _
    (permutationIdempotent_partition hAB' hrow).complete
  intro σ i j hj
  rw [permutation_mul_entry hAB' hrow, ite_eq_right hj]

omit [DecidableEq ι] in
/-- The partition formula commutes with entrywise application of a ring homomorphism. -/
theorem map_permutationIdempotent {S : Type*} [CommRing S] (g : R →+* S)
    (σ : Equiv.Perm ι) :
    g (permutationIdempotent A B σ) = permutationIdempotent (A.map g) (B.map g) σ := by
  simp [permutationIdempotent, assignmentIdempotent, entryIdempotent, map_prod]

section Multilinear

variable {M : Type*} [AddCommGroup M] [Module R M]
variable {m : ℕ}

/-- The projected linear action on the coordinates of an arbitrary vector. -/
theorem projected_coordinates (b : Module.Basis ι R M) (h : PermutationDecomposition A B)
    (σ : Equiv.Perm ι) (x : M) (i : ι) :
    permutationIdempotent A B σ * b.equivFun (Matrix.toLin b b A x) i =
      (permutationIdempotent A B σ * A i (σ i)) * b.equivFun x (σ i) := by
  have hcoord : b.equivFun (Matrix.toLin b b A x) = A *ᵥ b.equivFun x := by
    simpa only [Module.Basis.equivFun_apply] using Matrix.repr_toLin b b A x
  rw [hcoord]
  exact h.action σ (b.equivFun x) i

/-- On the component for `σ`, the input basis vector indexed by `j`
moves to the output index `σ.symm j`. -/
theorem projected_basis_action (b : Module.Basis ι R M) (h : PermutationDecomposition A B)
    (σ : Equiv.Perm ι) (j : ι) :
    permutationIdempotent A B σ • Matrix.toLin b b A (b j) =
      (permutationIdempotent A B σ * A (σ.symm j) j) • b (σ.symm j) := by
  apply b.equivFun.injective
  funext i
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, projected_coordinates b h, b.equivFun_self]
  by_cases hi : i = σ.symm j
  · subst i
    simp
  · have hj : σ i ≠ j := fun hji => hi (σ.injective (hji.trans (σ.apply_symm_apply j).symm))
    simp [Ne.symm hi, Ne.symm hj]

variable (b c : Module.Basis ι R M) (μ : MultilinearMap R (fun _ : Fin m => M) M)

/-- Multilinear extension of the diagonal basis table. -/
theorem diagonal_expansion (hm : 0 < m)
    (hconstant : ∀ j, μ (fun _ => b j) = c j)
    (hmixed : ∀ t : Fin m → ι, (∃ k l, t k ≠ t l) → μ (b ∘ t) = 0)
    (x : Fin m → M) :
    μ x = ∑ j, (∏ k, b.equivFun (x k) j) • c j := by
  classical
  let k₀ : Fin m := ⟨0, hm⟩
  let const : ι ↪ (Fin m → ι) :=
    ⟨fun j _ => j, fun {_ _} h => congrFun h k₀⟩
  let term (t : Fin m → ι) := (∏ k, b.equivFun (x k) (t k)) • μ (b ∘ t)
  calc
    μ x = μ (fun k => ∑ j, b.equivFun (x k) j • b j) := by
      simp only [b.sum_equivFun]
    _ = ∑ t : Fin m → ι, term t := by
      rw [μ.map_sum]
      apply Finset.sum_congr rfl
      intro t _
      exact μ.map_smul_univ _ _
    _ = ∑ t ∈ Finset.univ.map const, term t := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      have h : ∃ k l, t k ≠ t l := by
        by_contra! h
        apply ht
        exact Finset.mem_map.mpr ⟨t k₀, Finset.mem_univ _, funext (fun k => h k₀ k)⟩
      simp [term, hmixed t h]
    _ = ∑ j, (∏ k, b.equivFun (x k) j) • c j := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      change (∏ k, b.equivFun (x k) j) • μ (fun _ => b j) = _
      rw [hconstant]

/-- The mixed equations of a product-preserving matrix hold coefficient by
coefficient in the basis of constant products. -/
theorem mixed_entry_products (hm : 0 < m)
    (hconstant : ∀ j, μ (fun _ => b j) = c j)
    (hmixed : ∀ t : Fin m → ι, (∃ k l, t k ≠ t l) → μ (b ∘ t) = 0)
    (hpres : ∀ x, Matrix.toLin b b A (μ x) = μ (Matrix.toLin b b A ∘ x)) :
    ∀ t : Fin m → ι, (∃ k l, t k ≠ t l) → ∀ i, ∏ k, A i (t k) = 0 := by
  intro t ht i
  have hz := hpres (b ∘ t)
  rw [hmixed t ht, map_zero, diagonal_expansion b c μ hm hconstant hmixed] at hz
  have hcoord (j : ι) (k : Fin m) :
      b.equivFun ((Matrix.toLin b b A ∘ (b ∘ t)) k) j = A j (t k) := by
    rw [Function.comp_apply, Function.comp_apply, Module.Basis.equivFun_apply,
      ← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]
  rw [show (∑ j, (∏ k, b.equivFun ((Matrix.toLin b b A ∘ (b ∘ t)) k) j) • c j) =
      ∑ j, (∏ k, A j (t k)) • c j from by simp_rw [hcoord]] at hz
  exact (Fintype.linearIndependent_iff.mp c.linearIndependent) _ hz.symm i

/-- Every invertible matrix preserving a finite perfect diagonal product has a
canonical permutation decomposition over the original coefficient ring. -/
theorem product_preserving_monomial (hm : 2 ≤ m) (A B : Matrix ι ι R) (hAB : A * B = 1)
    (hconstant : ∀ j, μ (fun _ => b j) = c j)
    (hmixed : ∀ t : Fin m → ι, (∃ k l, t k ≠ t l) → μ (b ∘ t) = 0)
    (hpres : ∀ x, Matrix.toLin b b A (μ x) = μ (Matrix.toLin b b A ∘ x)) :
    PermutationDecomposition A B :=
  permutationDecomposition_of_row_orthogonal hAB
    (row_orthogonal_of_mixed A B hm hAB
      (mixed_entry_products b c μ (by omega) hconstant hmixed hpres))

/-- The constant-product equations on a permutation component, in the
original basis coordinates with all coefficients projected by the idempotent. -/
theorem projected_structure_coefficients (hm : 2 ≤ m) (A B : Matrix ι ι R)
    (hAB : A * B = 1)
    (hconstant : ∀ j, μ (fun _ => b j) = c j)
    (hmixed : ∀ t : Fin m → ι, (∃ k l, t k ≠ t l) → μ (b ∘ t) = 0)
    (hpres : ∀ x, Matrix.toLin b b A (μ x) = μ (Matrix.toLin b b A ∘ x))
    (σ : Equiv.Perm ι) (i j : ι) :
    let e := permutationIdempotent A B σ
    (e * A i (σ i)) * b.equivFun (c j) (σ i) =
      (e * A (σ.symm j) j) ^ m * b.equivFun (c (σ.symm j)) i := by
  let h := product_preserving_monomial b c μ hm A B hAB hconstant hmixed hpres
  let e := permutationIdempotent A B σ
  have hpow : e ^ m = e := (h.partition.idem σ).pow_eq (by omega)
  have hj : Matrix.toLin b b A (c j) = μ (fun _ => Matrix.toLin b b A (b j)) := by
    have hj := hpres (fun _ => b j)
    rw [hconstant] at hj
    exact hj
  have hconst : e • Matrix.toLin b b A (c j) =
      (e * A (σ.symm j) j) ^ m • c (σ.symm j) := by
    calc
      e • Matrix.toLin b b A (c j) = μ (fun _ => e • Matrix.toLin b b A (b j)) := by
        rw [hj, μ.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow]
      _ = (e * A (σ.symm j) j) ^ m • c (σ.symm j) := by
        simp_rw [show e • Matrix.toLin b b A (b j) =
          (e * A (σ.symm j) j) • b (σ.symm j) from projected_basis_action b h σ j]
        rw [μ.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hconstant]
  have hcoord := congrFun (congrArg b.equivFun hconst) i
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, e, projected_coordinates b h] at hcoord
  exact hcoord

end Multilinear

end D5.S3.QuadraticForms.EvolutionAlgebras.DiagonalRingMonomial
