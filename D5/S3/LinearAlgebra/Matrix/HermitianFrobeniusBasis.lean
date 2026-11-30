/- GID: D5/S3/LinearAlgebra/Matrix/HermitianFrobeniusBasis
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/HermitianFrobeniusBasis
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Real orthonormal matrix units for the raw Hermitian Frobenius norm. -/

import D5.S3.LinearAlgebra.Matrix.HermitianCommutatorCount
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! The real inner product is the sum of the entrywise real inner products.
The diagonal and strict upper triangle determine each Hermitian matrix. -/

open Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace D5.S3.LinearAlgebra.Matrix.HermitianFrobeniusBasis

open HermitianCommutatorEnergy HermitianCommutatorCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {α κ A : Type*} [Fintype α] [LinearOrder α] [Fintype κ]
  [NormedDivisionRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]
  [NormedStarGroup A] [InnerProductSpaceable A]

local instance : InnerProductSpace ℝ A :=
  InnerProductSpace.ofNorm ℝ (E := A) (InnerProductSpaceable.parallelogram_identity)

/-- Square matrices with the entrywise real inner product. -/
abbrev MatSpace (α A : Type*) := PiLp 2 (fun _ : α => PiLp 2 (fun _ : α => A))

/-- Bundle a matrix in the Frobenius inner product space. -/
def pack (M : Matrix α α A) : MatSpace α A := toLp 2 (fun i => toLp 2 (M i))

/-- Forget the Frobenius inner product structure. -/
def unpack (M : MatSpace α A) : Matrix α α A := Matrix.of (fun i j => M i j)

@[simp] private theorem unpack_pack (M : Matrix α α A) : unpack (pack M) = M := rfl

@[simp] private theorem pack_apply (M : Matrix α α A) (i j : α) : pack M i j = M i j := rfl

variable (α A) in
/-- The subspace of Hermitian matrices in the entrywise inner product space. -/
def hermitian : Submodule ℝ (MatSpace α A) where
  carrier := {M | (unpack M).IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' hX hY := hX.add hY
  smul_mem' c _ hX := hX.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint c)

private theorem hermitian_entry {M : MatSpace α A} (hM : M ∈ hermitian α A) (i j : α) :
    star (M j i) = M i j := by
  change (unpack M).IsHermitian at hM
  exact hM.apply i j

private theorem norm_pack (M : Matrix α α A) : ‖pack M‖ = ‖M‖ := rfl

private theorem inner_pack (X Y : Matrix α α A) :
    ⟪pack X, pack Y⟫ = ∑ i, ∑ j, ⟪X i j, Y i j⟫ := by
  simp [PiLp.inner_apply]

private theorem inner_single (i j : α) (a : A) (M : Matrix α α A) :
    ⟪pack (single i j a), pack M⟫ = ⟪a, M i j⟫ := by
  rw [inner_pack]
  have h (x y : α) : ⟪single i j a x y, M x y⟫ =
      if i = x ∧ j = y then ⟪a, M x y⟫ else 0 := by
    split_ifs with hh <;> simp [single_apply, hh]
  simp_rw [h, ite_and]
  simp

private theorem inner_star (x y : A) : ⟪star x, star y⟫ = ⟪x, y⟫ := by
  have h := norm_add_sq_real (star x) (star y)
  rw [← star_add, norm_star, norm_star, norm_star, norm_add_sq_real] at h
  linarith

private theorem pack_add (X Y : Matrix α α A) : pack (X + Y) = pack X + pack Y := rfl
private theorem pack_smul (c : ℝ) (X : Matrix α α A) : pack (c • X) = c • pack X := rfl

private theorem inner_edge (i j : α) (q : A) (M : Matrix α α A) :
    ⟪pack (edgeUnit i j q), pack M⟫ =
      (Real.sqrt 2)⁻¹ * (⟪q, M i j⟫ + ⟪star q, M j i⟫) := by
  rw [edgeUnit, pack_smul, pack_add, real_inner_smul_left, inner_add_left, inner_single, inner_single]

private theorem lower_entry (i j : α) (hij : i ≠ j) (q : A) :
    edgeUnit i j q j i = (Real.sqrt 2)⁻¹ • star q := by
  simp [edgeUnit, single_apply, hij]

private theorem upper_entry (i j : α) (hij : i ≠ j) (q : A) :
    edgeUnit i j q i j = (Real.sqrt 2)⁻¹ • q := by
  simp [edgeUnit, single_apply, Ne.symm hij]

private theorem edgeUnit_hermitian (i j : α) (q : A) : (edgeUnit i j q).IsHermitian := by
  change (edgeUnit i j q)ᴴ = _
  simp [edgeUnit, conjTranspose_smul, conjTranspose_add, conjTranspose_single, add_comm]

private theorem diagonal_hermitian (i : α) : (single i i (1 : A)).IsHermitian := by
  change (single i i (1 : A))ᴴ = _
  rw [conjTranspose_single, star_one]

private def unitVector (q : κ → A) (u : UnitIndex α κ) : hermitian α A :=
  ⟨pack (matrixUnit q u), by
    change (matrixUnit q u).IsHermitian
    rcases u with i | ⟨e,k⟩
    · exact diagonal_hermitian i
    · exact edgeUnit_hermitian _ _ _⟩

private theorem disjoint_entry (e f : Edge α) (hef : e ≠ f) (q : A) :
    edgeUnit f.val.1 f.val.2 q e.val.1 e.val.2 = 0 ∧
    edgeUnit f.val.1 f.val.2 q e.val.2 e.val.1 = 0 := by
  have h₁ : ¬ (f.val.1 = e.val.1 ∧ f.val.2 = e.val.2) :=
    fun h => hef (Subtype.ext (Prod.ext h.1.symm h.2.symm))
  have h₂ : ¬ (f.val.2 = e.val.1 ∧ f.val.1 = e.val.2) :=
    fun h => e.property.not_gt (by simpa [h.1, h.2] using f.property)
  have h₃ : ¬ (f.val.1 = e.val.2 ∧ f.val.2 = e.val.1) := fun h => h₂ ⟨h.2, h.1⟩
  have h₄ : ¬ (f.val.2 = e.val.2 ∧ f.val.1 = e.val.1) := fun h => h₁ ⟨h.2, h.1⟩
  simp only [edgeUnit, Matrix.smul_apply, Matrix.add_apply, single_apply,
    ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄, add_zero, smul_zero, and_self]

private theorem diagonal_entry (e : Edge α) (q : A) (i : α) :
    edgeUnit e.val.1 e.val.2 q i i = 0 := by
  have h₁ : ¬ (e.val.1 = i ∧ e.val.2 = i) := fun h => e.property.ne (h.1.trans h.2.symm)
  have h₂ : ¬ (e.val.2 = i ∧ e.val.1 = i) := fun h => h₁ ⟨h.2, h.1⟩
  simp [edgeUnit, single_apply, h₁, h₂]

private theorem units_orthonormal (b : OrthonormalBasis κ ℝ A) :
    Orthonormal ℝ (unitVector (α := α) b) := by
  classical
  rw [orthonormal_iff_ite]
  intro u v
  change ⟪pack (matrixUnit b u), pack (matrixUnit b v)⟫ = _
  rcases u with i | ⟨e,k⟩ <;> rcases v with j | ⟨f,l⟩
  · rw [matrixUnit, matrixUnit, inner_single]
    by_cases h : i = j
    · subst j
      simp
    · simp [single_apply, h, Ne.symm h]
  · rw [matrixUnit, matrixUnit, inner_single, diagonal_entry]
    simp
  · rw [real_inner_comm, matrixUnit, matrixUnit, inner_single, diagonal_entry]
    simp
  · rw [matrixUnit, matrixUnit, inner_edge]
    by_cases h : e = f
    · subst f
      rw [upper_entry _ _ e.property.ne, lower_entry _ _ e.property.ne,
        real_inner_smul_right, real_inner_smul_right, inner_star]
      have hc : ((Real.sqrt 2)⁻¹)^2 = 1/2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hscale (x : ℝ) :
          (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * x + (Real.sqrt 2)⁻¹ * x) = x := by
        linear_combination 2 * x * hc
      rw [hscale, b.inner_eq_ite]
      simp
    · rw [(disjoint_entry e f h (b l)).1, (disjoint_entry e f h (b l)).2]
      simp [h]

private theorem units_span (b : OrthonormalBasis κ ℝ A)
    (hreal : ∀ x : A, star x = x → ∃ c : ℝ, c • (1 : A) = x) :
    ⊤ ≤ Submodule.span ℝ (Set.range (unitVector (α := α) b)) := by
  classical
  intro X _
  choose a ha using fun i : α => hreal (X.val i i) (hermitian_entry X.property i i)
  let coefficient : UnitIndex α κ → ℝ
    | .inl i => a i
    | .inr (e,k) => Real.sqrt 2 * b.repr (X.val e.val.1 e.val.2) k
  let Y : hermitian α A := ∑ u, coefficient u • unitVector b u
  have hentry (i j : α) : Y.val i j =
      (∑ k : α, a k • (single k k (1 : A)) i j) +
        ∑ e : Edge α, ∑ k : κ,
          (Real.sqrt 2 * b.repr (X.val e.val.1 e.val.2) k) • edgeUnit e.val.1 e.val.2 (b k) i j := by
    change ((∑ u, coefficient u • unitVector b u : hermitian α A) : MatSpace α A) i j = _
    rw [Submodule.coe_sum]
    change ((∑ u, ((coefficient u • unitVector b u : hermitian α A) : MatSpace α A)).ofLp i).ofLp j = _
    rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [SetLike.val_smul, PiLp.smul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have hdiag (i : α) : Y.val i i = X.val i i := by
    rw [hentry]
    simp [diagonal_entry, single_apply, smul_ite, ha]
  have hupper (i j : α) (hij : i < j) : Y.val i j = X.val i j := by
    let e : Edge α := ⟨(i,j), hij⟩
    rw [hentry]
    have hd (k : α) : (single k k (1 : A)) i j = 0 :=
      single_apply_of_ne k k _ i j (fun h => hij.ne (h.1.symm.trans h.2))
    simp only [hd, smul_zero, Finset.sum_const_zero, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    have hz : (∑ f ∈ Finset.univ.erase e, ∑ k : κ,
        (Real.sqrt 2 * b.repr (X.val f.val.1 f.val.2) k) • edgeUnit f.val.1 f.val.2 (b k) i j) = 0 := by
      apply Finset.sum_eq_zero
      intro f hf
      apply Finset.sum_eq_zero
      intro k _
      have h := (disjoint_entry e f (Ne.symm (Finset.mem_erase.mp hf).1) (b k)).1
      change edgeUnit f.val.1 f.val.2 (b k) i j = 0 at h
      simp [h]
    rw [hz, add_zero]
    change (∑ k : κ, (Real.sqrt 2 * b.repr (X.val i j) k) • edgeUnit i j (b k) i j) = _
    have hc (r : ℝ) : Real.sqrt 2 * r * (Real.sqrt 2)⁻¹ = r := by
      field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    simp_rw [upper_entry i j hij.ne, smul_smul, hc]
    exact b.sum_repr _
  have hYX : Y = X := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    rcases lt_trichotomy i j with h | rfl | h
    · exact hupper i j h
    · exact hdiag i
    · rw [← hermitian_entry Y.property i j, ← hermitian_entry X.property i j, hupper j i h]
  rw [← hYX]
  exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩))

/-- The diagonal and normalized upper-triangular units form a real Frobenius
orthonormal basis of the entire self-adjoint space. -/
def basis (b : OrthonormalBasis κ ℝ A)
    (hreal : ∀ x : A, star x = x → ∃ c : ℝ, c • (1 : A) = x) :
    OrthonormalBasis (UnitIndex α κ) ℝ (hermitian α A) :=
  OrthonormalBasis.mk (units_orthonormal b) (units_span b hreal)

/-- Reading the orthonormal basis as ordinary matrices recovers the explicit
matrix units used in the commutator count. -/
theorem unpack_basis (b : OrthonormalBasis κ ℝ A)
    (hreal : ∀ x : A, star x = x → ∃ c : ℝ, c • (1 : A) = x)
    (u : UnitIndex α κ) :
    unpack ((basis b hreal u : hermitian α A).val) = matrixUnit b u := by
  simp [basis, unitVector]

/-- Bilinear commutator in the Frobenius inner product space. -/
def commutator : hermitian α A →ₗ[ℝ] hermitian α A →ₗ[ℝ] MatSpace α A where
  toFun X := {
    toFun := fun Y => pack (unpack X.val * unpack Y.val - unpack Y.val * unpack X.val)
    map_add' := fun Y Z => by
      change pack (unpack X.val * (unpack Y.val + unpack Z.val) -
        (unpack Y.val + unpack Z.val) * unpack X.val) = _
      rw [← pack_add, mul_add, add_mul]; congr 1; abel
    map_smul' := fun c Y => by
      change pack (unpack X.val * (c • unpack Y.val) - (c • unpack Y.val) * unpack X.val) = _
      simp only [RingHom.id_apply]
      rw [← pack_smul, mul_smul_comm, smul_mul_assoc, smul_sub] }
  map_add' X Y := by
    ext Z i j
    change ((unpack X.val + unpack Y.val) * unpack Z.val -
      unpack Z.val * (unpack X.val + unpack Y.val)) i j =
      ((unpack X.val * unpack Z.val - unpack Z.val * unpack X.val) +
        (unpack Y.val * unpack Z.val - unpack Z.val * unpack Y.val)) i j
    have h : (unpack X.val + unpack Y.val) * unpack Z.val -
        unpack Z.val * (unpack X.val + unpack Y.val) =
        (unpack X.val * unpack Z.val - unpack Z.val * unpack X.val) +
        (unpack Y.val * unpack Z.val - unpack Z.val * unpack Y.val) := by
      rw [add_mul, mul_add]
      abel
    rw [h]
  map_smul' c X := by
    ext Y i j
    change ((c • unpack X.val) * unpack Y.val - unpack Y.val * (c • unpack X.val)) i j =
      (c • (unpack X.val * unpack Y.val - unpack Y.val * unpack X.val)) i j
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The commutator has its raw Frobenius norm on ordinary matrices. -/
theorem commutator_norm (X Y : hermitian α A) :
    ‖commutator X Y‖ = ‖unpack X.val * unpack Y.val - unpack Y.val * unpack X.val‖ :=
  norm_pack _

/-- Hermitian input vectors carry the raw Frobenius norm. -/
theorem unpack_norm (X : hermitian α A) : ‖X‖ = ‖unpack X.val‖ := rfl

end

end D5.S3.LinearAlgebra.Matrix.HermitianFrobeniusBasis
