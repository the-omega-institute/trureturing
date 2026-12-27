/- GID: D5/S3/Geometry/Orthogonality/EquivariantTuples
   generality: G
   mirror-B: D5/B/S3/Geometry/Orthogonality/EquivariantTuples
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.GramMatrix]
   utility: none
   digest: Rotation-equivariant maps of tuples have Gram coefficients on arguments and normal. -/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic

/-!
# Maps of tuples that commute with rotations

Let `E` be a Euclidean space of dimension `m + 1`, oriented by an orthonormal basis `b`. The normal
`cross b x = *(x₁ ∧ ⋯ ∧ x_m)` of an `m`-tuple is described by `cross_characterization`. For an
independent tuple, `x₁, …, x_m` and the normal form a basis, so every vector has unique coefficients
`c, δ`, and its norm is a quadratic form in them (`exists_unique_coefficients`).

* `rotation_equivariant_iff`: a map on a set of independent tuples commutes with the rotations, as
  far as they stay in the set, iff its coefficients are functions of the Gram matrix.
* `isometry_equivariant_tfae`: an isometry `Q` multiplies the normal coefficient by `det Q`; hence
  such a map commutes with all isometries iff it commutes with one isometry of determinant `-1`, iff
  the normal coefficient is zero, iff its value lies in the span of the arguments.
* `isometry_equivariant_of_finrank_span`: for arguments whose span has codimension at least two,
  commuting with the rotations implies commuting with all isometries.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Orthogonality.EquivariantTuples

open Module Submodule Matrix
open scoped RealInnerProductSpace

section Cross

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  (b : OrthonormalBasis (Fin (m + 1)) ℝ E)

/-- The determinant of a linear isometry. -/
noncomputable abbrev isoDet (Q : E ≃ₗᵢ[ℝ] E) : ℝ := LinearMap.det (Q.toLinearEquiv : E →ₗ[ℝ] E)

/-- The normal `*(x₁ ∧ ⋯ ∧ x_m)` of an `m`-tuple in an `(m + 1)`-dimensional Euclidean space
oriented by the orthonormal basis `b`: its coordinate along `b i` is `det (x₁, …, x_m, b i)`. -/
noncomputable def cross (x : Fin m → E) : E :=
  ∑ i, b.toBasis.det (Fin.snoc x (b i) : Fin (m + 1) → E) • b i

private theorem inner_cross (x : Fin m → E) (v : E) :
    ⟪cross b x, v⟫ = b.toBasis.det (Fin.snoc x v : Fin (m + 1) → E) := by
  let f : E →ₗ[ℝ] ℝ := (b.toBasis.det : E [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ).toMultilinearMap.toLinearMap
    (Fin.snoc x 0 : Fin (m + 1) → E) (Fin.last m)
  have hf : ∀ v, f v = b.toBasis.det (Fin.snoc x v : Fin (m + 1) → E) := by
    intro v
    simp only [f, MultilinearMap.toLinearMap_apply, AlternatingMap.coe_multilinearMap,
      Fin.update_snoc_last]
  rw [cross, sum_inner, ← hf]
  conv_rhs => rw [← b.sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, map_smul, hf, smul_eq_mul, mul_comm, b.repr_apply_apply]

private theorem det_gram_eq_sq (v : Fin (m + 1) → E) : (gram ℝ v).det = b.toBasis.det v ^ 2 := by
  rw [gram_eq_conjTranspose_mul b, det_mul, conjTranspose_eq_transpose_of_trivial, det_transpose,
    Basis.det_apply, sq]
  rfl

/-- A linear isometry has determinant `1` or `-1`. -/
private theorem isoDet_eq [FiniteDimensional ℝ E] (Q : E ≃ₗᵢ[ℝ] E) :
    isoDet Q = 1 ∨ isoDet Q = -1 := by
  have h := LinearIsometry.normDet_eq_one Q.toLinearIsometry
  rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h
  exact (abs_eq zero_le_one).mp h

private theorem isoDet_trans (Q R : E ≃ₗᵢ[ℝ] E) : isoDet (Q.trans R) = isoDet Q * isoDet R := by
  have h : ((Q.trans R).toLinearEquiv : E →ₗ[ℝ] E) =
      (R.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ (Q.toLinearEquiv : E →ₗ[ℝ] E) := rfl
  rw [isoDet, h, LinearMap.det_comp, mul_comm]

private theorem isoDet_reflection [FiniteDimensional ℝ E] {e : E} (he : e ≠ 0) :
    isoDet (ℝ ∙ e)ᗮ.reflection = -1 := by
  have h := Submodule.det_reflection (𝕜 := ℝ) (K := (ℝ ∙ e)ᗮ)
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton he, pow_one] at h
  exact h

/-- An isometry carries `*(x₁ ∧ ⋯ ∧ x_m)` to `det Q` times the same vector of the images. -/
private theorem cross_map (Q : E ≃ₗᵢ[ℝ] E) (x : Fin m → E) :
    cross b (Q ∘ x) = isoDet Q • Q (cross b x) := by
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨v, rfl⟩ := Q.surjective w
  have h1 : (Fin.snoc (Q ∘ x) (Q v) : Fin (m + 1) → E) =
      (Q.toLinearEquiv : E →ₗ[ℝ] E) ∘ (Fin.snoc x v : Fin (m + 1) → E) := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [inner_cross, h1, Basis.det_comp, real_inner_smul_left, Q.inner_map_map, inner_cross]

private theorem inner_cross_apply (x : Fin m → E) (i : Fin m) : ⟪cross b x, x i⟫ = 0 := by
  rw [inner_cross]
  refine AlternatingMap.map_eq_zero_of_eq _ _ (i := i.castSucc) (j := Fin.last m) ?_
    (Fin.castSucc_lt_last i).ne
  rw [Fin.snoc_castSucc, Fin.snoc_last]

/-- `|*(x₁ ∧ ⋯ ∧ x_m)|²` is the Gram determinant. -/
private theorem norm_sq_cross (x : Fin m → E) : ‖cross b x‖ ^ 2 = (gram ℝ x).det := by
  set N := cross b x with hN
  -- the Gram matrix of `x₁, …, x_m, N` has last row `0, …, 0, |N|²`
  have h1 : (gram ℝ (Fin.snoc x N : Fin (m + 1) → E)).det = ‖N‖ ^ 2 * (gram ℝ x).det := by
    rw [det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
    rw [Finset.sum_eq_zero, zero_add]
    · have h2 : (gram ℝ (Fin.snoc x N : Fin (m + 1) → E)).submatrix (Fin.last m).succAbove
          (Fin.last m).succAbove = gram ℝ x := by
        ext i j
        simp [gram_apply]
      rw [h2, gram_apply, Fin.snoc_last, real_inner_self_eq_norm_sq, Fin.val_last, ← two_mul,
        pow_mul]
      norm_num
    · intro j _
      rw [gram_apply, Fin.snoc_last, Fin.snoc_castSucc, hN, inner_cross_apply]
      ring
  have h3 : b.toBasis.det (Fin.snoc x N : Fin (m + 1) → E) = ‖N‖ ^ 2 := by
    rw [← inner_cross, ← hN, real_inner_self_eq_norm_sq]
  have h4 := det_gram_eq_sq b (Fin.snoc x N)
  rw [h1, h3] at h4
  by_cases h0 : ‖N‖ ^ 2 = 0
  · -- dependent vectors
    rw [h0]
    by_contra hne
    have hli := linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) (v := x) (Ne.symm hne)
    have hN0 : N = 0 := by simpa using h0
    have hfr : finrank ℝ E = m + 1 := by simpa using finrank_eq_card_basis b.toBasis
    have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
    have hlt : finrank ℝ (span ℝ (Set.range x)) < finrank ℝ E := by
      rw [finrank_span_eq_card hli, hfr]; simp
    obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (Submodule.lt_top_of_finrank_lt_finrank hlt)
    have hli' : LinearIndependent ℝ (Fin.snoc x v : Fin (m + 1) → E) :=
      linearIndependent_finSnoc.mpr ⟨hli, hv⟩
    have h5 := (det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mpr hli'
    rw [det_gram_eq_sq b, ← inner_cross, ← hN, hN0, inner_zero_left] at h5
    simp at h5
  · have h5 : ‖N‖ ^ 2 * ((gram ℝ x).det - ‖N‖ ^ 2) = 0 := by linear_combination h4
    linear_combination -(mul_eq_zero.mp h5).resolve_left h0

/-- **The normal of a tuple.** The vector `cross b x` is the one whose inner product with `v` is
`det (x₁, …, x_m, v)`. Its squared length is the Gram determinant of `x`, so it is nonzero exactly
for independent tuples, and an isometry `Q` carries it to `det Q` times the normal of the image. -/
theorem cross_characterization (x : Fin m → E) :
    (∀ v : E, ⟪cross b x, v⟫ = b.toBasis.det (Fin.snoc x v : Fin (m + 1) → E)) ∧
    ‖cross b x‖ ^ 2 = (gram ℝ x).det ∧
    (cross b x ≠ 0 ↔ LinearIndependent ℝ x) ∧
    ∀ Q : E ≃ₗᵢ[ℝ] E, cross b (Q ∘ x) = isoDet Q • Q (cross b x) :=
  ⟨inner_cross b x, norm_sq_cross b x, by
    rw [← det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ), ← norm_sq_cross b]
    simp, fun Q => cross_map b Q x⟩

private theorem cross_ne_zero_iff {x : Fin m → E} : cross b x ≠ 0 ↔ LinearIndependent ℝ x := by
  rw [← det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ), ← norm_sq_cross b]
  simp

/-- The span of independent `x₁, …, x_m` is the orthogonal complement of `*(x₁ ∧ ⋯ ∧ x_m)`. -/
private theorem span_eq_orthogonal_cross {x : Fin m → E} (hx : LinearIndependent ℝ x) :
    span ℝ (Set.range x) = (ℝ ∙ cross b x)ᗮ := by
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  have hfr : finrank ℝ E = m + 1 := by simpa using finrank_eq_card_basis b.toBasis
  have : Fact (finrank ℝ E = m + 1) := ⟨hfr⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.mpr (inner_cross_apply b x i)
  · rw [finrank_span_eq_card hx, Fintype.card_fin,
      finrank_orthogonal_span_singleton (n := m) ((cross_ne_zero_iff b).mpr hx)]

/-- The norm of such a combination. -/
private theorem norm_sq_combination (x : Fin m → E) (c : Fin m → ℝ) (δ : ℝ) :
    ‖∑ i, c i • x i + δ • cross b x‖ ^ 2 = c ⬝ᵥ gram ℝ x *ᵥ c + δ ^ 2 * (gram ℝ x).det := by
  have hsum : ⟪∑ i, c i • x i, δ • cross b x⟫ = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => by
      rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm, inner_cross_apply]; ring
  rw [norm_add_sq_real, hsum, norm_smul, mul_pow, norm_sq_cross, ← real_inner_self_eq_norm_sq,
    ← star_dotProduct_gram_mulVec]
  simp

/-- **Unique coefficients.** For an independent tuple `x` with Gram matrix `Γ`, every vector `v` is
`∑ cᵢ xᵢ + δ *(x₁ ∧ ⋯ ∧ x_m)` for exactly one `c` and `δ`, and `‖v‖² = c Γ cᵀ + δ² det Γ`. In
particular `v` is a unit vector iff `c Γ cᵀ + δ² det Γ = 1`. -/
theorem exists_unique_coefficients {x : Fin m → E} (hx : LinearIndependent ℝ x) (v : E) :
    ∃ (c : Fin m → ℝ) (δ : ℝ), v = ∑ i, c i • x i + δ • cross b x ∧
      ‖v‖ ^ 2 = c ⬝ᵥ gram ℝ x *ᵥ c + δ ^ 2 * (gram ℝ x).det ∧
      ∀ (c' : Fin m → ℝ) (δ' : ℝ), v = ∑ i, c' i • x i + δ' • cross b x → c' = c ∧ δ' = δ := by
  have hN := (cross_ne_zero_iff b).mpr hx
  have hNN : ⟪cross b x, cross b x⟫ ≠ 0 := by simpa using hN
  have hsum : ∀ c : Fin m → ℝ, ⟪cross b x, ∑ i, c i • x i⟫ = 0 := by
    intro c
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right, inner_cross_apply, mul_zero]
  set δ := ⟪cross b x, v⟫ / ⟪cross b x, cross b x⟫ with hδ
  have h1 : v - δ • cross b x ∈ span ℝ (Set.range x) := by
    rw [span_eq_orthogonal_cross b hx, mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, hδ, div_mul_cancel₀ _ hNN, sub_self]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h1
  have hv : v = ∑ i, c i • x i + δ • cross b x := by rw [hc]; abel
  refine ⟨c, δ, hv, by rw [← norm_sq_combination b x c δ, ← hv], fun c' δ' h2 => ?_⟩
  have h3 : δ' = δ := by
    rw [hδ, h2, inner_add_right, hsum, zero_add, real_inner_smul_right, mul_div_cancel_right₀ _ hNN]
  subst h3
  have h4 : ∑ i, (c' i - c i) • x i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hc]
    rw [sub_eq_zero, eq_sub_iff_add_eq]
    exact h2.symm
  have h5 := Fintype.linearIndependent_iff.mp hx _ h4
  exact ⟨funext fun i => sub_eq_zero.mp (h5 i), rfl⟩

include b in
/-- Two independent `m`-tuples with the same Gram matrix differ by a rotation. -/
private theorem exists_rotation {x y : Fin m → E} (hx : LinearIndependent ℝ x)
    (h : gram ℝ x = gram ℝ y) : ∃ Q : E ≃ₗᵢ[ℝ] E, isoDet Q = 1 ∧ Q ∘ x = y := by
  have hy : LinearIndependent ℝ y := by
    rw [← det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)] at hx ⊢
    rwa [← h]
  have hfr : finrank ℝ E = m + 1 := by simpa using finrank_eq_card_basis b.toBasis
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  have hfull : ∀ z : Fin m → E, LinearIndependent ℝ z →
      LinearIndependent ℝ (Fin.snoc z (cross b z) : Fin (m + 1) → E) := by
    intro z hz
    refine linearIndependent_finSnoc.mpr ⟨hz, ?_⟩
    rw [span_eq_orthogonal_cross b hz, mem_orthogonal_singleton_iff_inner_right]
    simpa using (cross_ne_zero_iff b).mpr hz
  have hg : ∀ z : Fin m → E, ∀ i j, ⟪(Fin.snoc z (cross b z) : Fin (m + 1) → E) i,
      (Fin.snoc z (cross b z) : Fin (m + 1) → E) j⟫ =
      Fin.lastCases (Fin.lastCases (gram ℝ z).det (fun _ => 0) j)
        (fun i => Fin.lastCases 0 (fun j => gram ℝ z i j) j) i := by
    intro z i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [norm_sq_cross]
    · simp [inner_cross_apply]
    · rw [real_inner_comm]; simp [inner_cross_apply]
    · simp [gram_apply]
  let bx := basisOfLinearIndependentOfCardEqFinrank (hfull x hx) (by simp [hfr])
  let bz := basisOfLinearIndependentOfCardEqFinrank (hfull y hy) (by simp [hfr])
  have hbx : ∀ i, bx i = (Fin.snoc x (cross b x) : Fin (m + 1) → E) i := fun i => by
    simp [bx]
  have hbz : ∀ i, bz i = (Fin.snoc y (cross b y) : Fin (m + 1) → E) i := fun i => by
    simp [bz]
  let L : E ≃ₗ[ℝ] E := bx.equiv bz (Equiv.refl _)
  have hL : ∀ i, L (bx i) = bz i := fun i => by simp [L]
  have hin : ∀ u v, ⟪L u, L v⟫ = ⟪u, v⟫ := by
    have e : (innerₗ E).compl₁₂ (L : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] E) = innerₗ E := by
      refine LinearMap.ext_basis bx bx fun i j => ?_
      change ⟪L (bx i), L (bx j)⟫ = ⟪bx i, bx j⟫
      rw [hL, hL, hbx, hbx, hbz, hbz, hg, hg, h]
    intro u v
    exact congrArg (fun f => f u v) e
  let Q : E ≃ₗᵢ[ℝ] E := L.isometryOfInner hin
  have hQ : ∀ v, Q v = L v := fun v => rfl
  refine ⟨Q, ?_, ?_⟩
  · -- both frames have the positive determinant `|N|²`
    have h1 := b.toBasis.det_comp (Q.toLinearEquiv : E →ₗ[ℝ] E) bx
    have h2 : (Q.toLinearEquiv : E →ₗ[ℝ] E) ∘ bx = bz := by ext i; exact hL i
    have h3 : (bx : Fin (m + 1) → E) = Fin.snoc x (cross b x) := funext hbx
    have h4 : (bz : Fin (m + 1) → E) = Fin.snoc y (cross b y) := funext hbz
    rw [h2, h3, h4, ← inner_cross, ← inner_cross, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_sq_cross, norm_sq_cross, ← h] at h1
    have h5 := (det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mpr hx
    exact (mul_eq_right₀ h5).mp h1.symm
  · ext i
    have := hL i.castSucc
    rw [hbx, hbz, Fin.snoc_castSucc, Fin.snoc_castSucc] at this
    exact this

end Cross

section Equivariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  (b : OrthonormalBasis (Fin (m + 1)) ℝ E)

/-- The coefficients of `v` with respect to an independent tuple `x` and its normal. -/
private noncomputable def coefficients (x : Fin m → E) (v : E) : (Fin m → ℝ) × ℝ :=
  open Classical in
  if hx : LinearIndependent ℝ x then
    ((exists_unique_coefficients b hx v).choose,
      (exists_unique_coefficients b hx v).choose_spec.choose)
  else 0

private theorem coefficients_spec {x : Fin m → E} (hx : LinearIndependent ℝ x) (v : E) :
    v = ∑ i, (coefficients b x v).1 i • x i + (coefficients b x v).2 • cross b x := by
  rw [coefficients, dite_eq_left hx]
  exact (exists_unique_coefficients b hx v).choose_spec.choose_spec.1

private theorem gram_isometry (Q : E ≃ₗᵢ[ℝ] E) (x : Fin m → E) : gram ℝ (Q ∘ x) = gram ℝ x := by
  ext i j; simp [gram_apply]

/-- **What equivariance allows.** Let `𝒳` be any set of independent `m`-tuples of an oriented
`(m + 1)`-dimensional Euclidean space. A map `G` on `𝒳` satisfies `G (Q x) = Q (G x)` for all
rotations `Q` and all `x` with `x` and `Q x` in `𝒳` iff `G x = ∑ cᵢ xᵢ + δ *(x₁ ∧ ⋯ ∧ x_m)` with
`cᵢ` and `δ` functions of the Gram matrix of `x`. If `𝒳` is stable under rotations, the first
condition says that `G` commutes with all rotations. -/
theorem rotation_equivariant_iff {𝒳 : Set (Fin m → E)}
    (hind : ∀ x ∈ 𝒳, LinearIndependent ℝ x) (G : (Fin m → E) → E) :
    (∀ Q : E ≃ₗᵢ[ℝ] E, isoDet Q = 1 → ∀ x ∈ 𝒳, Q ∘ x ∈ 𝒳 → G (Q ∘ x) = Q (G x)) ↔
    ∃ (c : Matrix (Fin m) (Fin m) ℝ → Fin m → ℝ) (δ : Matrix (Fin m) (Fin m) ℝ → ℝ),
      ∀ x ∈ 𝒳, G x = ∑ i, c (gram ℝ x) i • x i + δ (gram ℝ x) • cross b x := by
  classical
  constructor
  · intro h
    -- choose one tuple for every Gram matrix
    let rep : Matrix (Fin m) (Fin m) ℝ → (Fin m → E) := fun Γ =>
      if hΓ : ∃ x ∈ 𝒳, gram ℝ x = Γ then hΓ.choose else 0
    refine ⟨fun Γ => (coefficients b (rep Γ) (G (rep Γ))).1,
      fun Γ => (coefficients b (rep Γ) (G (rep Γ))).2, fun x hx => ?_⟩
    have hΓ : ∃ z ∈ 𝒳, gram ℝ z = gram ℝ x := ⟨x, hx, rfl⟩
    have hr : rep (gram ℝ x) = hΓ.choose := dite_eq_left hΓ
    obtain ⟨hz, hzx⟩ := hΓ.choose_spec
    rw [← hr] at hz hzx
    set z := rep (gram ℝ x)
    obtain ⟨Q, hQ, hQx⟩ := exists_rotation b (hind z hz) hzx
    change G x = ∑ i, (coefficients b z (G z)).1 i • x i + (coefficients b z (G z)).2 • cross b x
    rw [← hQx, h Q hQ z hz (by rw [hQx]; exact hx)]
    conv_lhs => rw [coefficients_spec b (hind z hz) (G z)]
    rw [cross_map, hQ, one_smul, map_add, map_sum, map_smul]
    simp only [map_smul, Function.comp_apply]
  · rintro ⟨c, δ, h⟩ Q hQ x hx hQx
    rw [h _ hQx, h x hx, gram_isometry, cross_map, hQ, one_smul, map_add, map_sum, map_smul]
    simp only [map_smul, Function.comp_apply]

/-- A family that does not span the space is fixed by a reflection. -/
private theorem exists_reflection {ι : Type*} {x : ι → E}
    (hd : finrank ℝ (span ℝ (Set.range x)) < finrank ℝ E) :
    ∃ ρ : E ≃ₗᵢ[ℝ] E, isoDet ρ = -1 ∧ ∀ u ∈ span ℝ (Set.range x), ρ u = u := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hsum := Submodule.finrank_add_finrank_orthogonal (span ℝ (Set.range x))
  have hpos : 0 < finrank ℝ (span ℝ (Set.range x))ᗮ := by omega
  obtain ⟨⟨e, he⟩, he0⟩ := finrank_pos_iff_exists_ne_zero.mp hpos
  have he0' : e ≠ 0 := fun h => he0 (by simpa using h)
  refine ⟨(ℝ ∙ e)ᗮ.reflection, isoDet_reflection he0', fun u hu => ?_⟩
  refine reflection_mem_subspace_eq_self ?_
  rw [mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
  exact (mem_orthogonal _ _).mp he _ hu

/-- If `G` commutes at `x` with all rotations and `ρ` is an isometry of determinant `-1` that fixes
the arguments, then `G (Q ∘ x) = Q (ρ (G x))` for every isometry `Q` of determinant `-1`. -/
private theorem apply_comp_of_det_neg {ι : Type*} {x : ι → E} {G : (ι → E) → E}
    (hG : ∀ Q : E ≃ₗᵢ[ℝ] E, isoDet Q = 1 → G (Q ∘ x) = Q (G x)) {ρ Q : E ≃ₗᵢ[ℝ] E}
    (hρ : isoDet ρ = -1) (hρx : ∀ u ∈ span ℝ (Set.range x), ρ u = u) (hQ : isoDet Q = -1) :
    G (Q ∘ x) = Q (ρ (G x)) := by
  have h2 : isoDet (ρ.trans Q) = 1 := by rw [isoDet_trans, hρ, hQ]; norm_num
  have h4 : (ρ.trans Q) ∘ x = Q ∘ x := by
    ext i
    rw [Function.comp_apply, Function.comp_apply, LinearIsometryEquiv.trans_apply,
      hρx _ (subset_span ⟨i, rfl⟩)]
  rw [← h4, hG _ h2, LinearIsometryEquiv.trans_apply]

/-- **Handedness is one coefficient.** Let `G` commute with all rotations at an independent tuple
`x`, and let `c, δ` be the coefficients of `G x`. Then `G (Q x)` has, in the frame carried by `Q`,
the coefficients `c, det Q · δ`; in particular an isometry of determinant `-1` changes the sign of
`δ`. Consequently `G` commutes at `x` with all isometries iff it commutes with one isometry of
determinant `-1`, iff `δ = 0`, iff `G x` lies in the span of the arguments. -/
theorem isometry_equivariant_tfae {x : Fin m → E} (hx : LinearIndependent ℝ x)
    {G : (Fin m → E) → E} (hG : ∀ Q : E ≃ₗᵢ[ℝ] E, isoDet Q = 1 → G (Q ∘ x) = Q (G x))
    {c : Fin m → ℝ} {δ : ℝ} (hv : G x = ∑ i, c i • x i + δ • cross b x) :
    (∀ Q : E ≃ₗᵢ[ℝ] E, G (Q ∘ x) = Q (∑ i, c i • x i + (isoDet Q * δ) • cross b x)) ∧
    [∀ Q : E ≃ₗᵢ[ℝ] E, G (Q ∘ x) = Q (G x),
      ∃ Q : E ≃ₗᵢ[ℝ] E, isoDet Q = -1 ∧ G (Q ∘ x) = Q (G x),
      δ = 0,
      G x ∈ span ℝ (Set.range x)].TFAE := by
  have hfr : finrank ℝ E = m + 1 := by simpa using finrank_eq_card_basis b.toBasis
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  have hN := (cross_ne_zero_iff b).mpr hx
  obtain ⟨ρ, hρ, hρx⟩ := exists_reflection (x := x)
    (by rw [finrank_span_eq_card hx, hfr, Fintype.card_fin]; exact m.lt_succ_self)
  have hρi : ∀ i, ρ (x i) = x i := fun i => hρx _ (subset_span ⟨i, rfl⟩)
  have hρN : ρ (cross b x) = -cross b x := by
    have h := cross_map b ρ x
    rw [show ρ ∘ x = x from funext hρi, hρ, neg_one_smul] at h
    exact (neg_eq_iff_eq_neg.mpr h).symm
  have key : ∀ Q : E ≃ₗᵢ[ℝ] E,
      G (Q ∘ x) = Q (∑ i, c i • x i + (isoDet Q * δ) • cross b x) := by
    intro Q
    rcases isoDet_eq Q with hQ | hQ
    · rw [hG Q hQ, hv, hQ, one_mul]
    · rw [apply_comp_of_det_neg hG hρ hρx hQ, hv, map_add, map_sum, map_smul, hρN, hQ]
      simp only [map_smul, hρi]
      congr 1
      module
  refine ⟨key, ?_⟩
  tfae_have 1 → 2 := fun h => ⟨ρ, hρ, h ρ⟩
  tfae_have 2 → 3 := by
    rintro ⟨Q, hQ, h⟩
    rw [key Q, hv, hQ] at h
    have h2 : (2 * δ) • cross b x = 0 := by
      linear_combination (norm := module) -(Q.injective h)
    have := (smul_eq_zero.mp h2).resolve_right hN
    linarith
  tfae_have 3 → 1 := by
    rintro h Q
    rw [key Q, hv, h, mul_zero]
  tfae_have 3 → 4 := by
    intro h
    rw [hv, h, zero_smul, add_zero]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  tfae_have 4 → 3 := by
    intro h
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
    obtain ⟨c₀, δ₀, -, -, hu⟩ := exists_unique_coefficients b hx (G x)
    rw [(hu c δ hv).2, ← (hu c' 0 (by rw [zero_smul, add_zero, hc'])).2]
  tfae_finish

/-- **Few arguments carry no handedness.** Let the span of a family `x` of vectors have codimension
at least two, and let `G` commute with all rotations at `x`. Then `G x` lies in the span of the
arguments and `G` commutes at `x` with all isometries. This applies to every linearly dependent
`m`-tuple of a space of dimension `m + 1`. -/
theorem isometry_equivariant_of_finrank_span {ι : Type*} {x : ι → E}
    (hd : finrank ℝ (span ℝ (Set.range x)) + 2 ≤ finrank ℝ E) {G : (ι → E) → E}
    (hG : ∀ Q : E ≃ₗᵢ[ℝ] E, isoDet Q = 1 → G (Q ∘ x) = Q (G x)) :
    G x ∈ span ℝ (Set.range x) ∧ ∀ Q : E ≃ₗᵢ[ℝ] E, G (Q ∘ x) = Q (G x) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hmem : G x ∈ span ℝ (Set.range x) := by
    set U := span ℝ (Set.range x) with hU
    -- the component `w` of the value orthogonal to the arguments
    obtain ⟨u, hu, w, hw, huw⟩ := U.exists_add_mem_mem_orthogonal (G x)
    by_cases hw0 : w = 0
    · rw [huw, hw0, add_zero]; exact hu
    exfalso
    -- a second direction orthogonal to the arguments and to `w`
    obtain ⟨e, he0, heU, hew⟩ : ∃ e, e ≠ 0 ∧ e ∈ Uᗮ ∧ ⟪w, e⟫ = 0 := by
      have h1 : finrank ℝ (U ⊔ ℝ ∙ w : Submodule ℝ E) < finrank ℝ E := by
        have h2 := Submodule.finrank_add_le_finrank_add_finrank U (ℝ ∙ w)
        have h3 := finrank_span_singleton (K := ℝ) hw0
        omega
      have h2 := (U ⊔ ℝ ∙ w).finrank_add_finrank_orthogonal
      have hpos : 0 < finrank ℝ (U ⊔ ℝ ∙ w : Submodule ℝ E)ᗮ := by omega
      obtain ⟨⟨e, he⟩, he0⟩ := finrank_pos_iff_exists_ne_zero.mp hpos
      refine ⟨e, fun h => he0 (by simpa using h), orthogonal_le le_sup_left he, ?_⟩
      exact (mem_orthogonal _ _).mp he _ (mem_sup_right (mem_span_singleton_self w))
    have hfix : ∀ f : E, f ∈ Uᗮ → ∀ u ∈ U, (ℝ ∙ f)ᗮ.reflection u = u := by
      intro f hf u hu
      refine reflection_mem_subspace_eq_self ?_
      rw [mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact (mem_orthogonal _ _).mp hf _ hu
    let Q : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e)ᗮ.reflection.trans (ℝ ∙ w)ᗮ.reflection
    have hQ : isoDet Q = 1 := by
      rw [isoDet_trans, isoDet_reflection he0, isoDet_reflection hw0]; norm_num
    have hQU : ∀ u ∈ U, Q u = u := by
      intro u hu
      rw [LinearIsometryEquiv.trans_apply, hfix e heU u hu, hfix w hw u hu]
    have hQw : Q w = -w := by
      have h1 : (ℝ ∙ e)ᗮ.reflection w = w := by
        refine reflection_mem_subspace_eq_self ?_
        rw [mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        exact hew
      rw [LinearIsometryEquiv.trans_apply, h1, reflection_orthogonalComplement_singleton_eq_neg]
    have h1 := hG Q hQ
    have h2 : Q ∘ x = x := by
      ext i; exact hQU _ (subset_span ⟨i, rfl⟩)
    rw [h2, huw, map_add, hQU u hu, hQw] at h1
    have h3 : (2 : ℝ) • w = 0 := by linear_combination (norm := module) h1
    exact hw0 ((smul_eq_zero.mp h3).resolve_left two_ne_zero)
  refine ⟨hmem, fun Q => ?_⟩
  obtain ⟨ρ, hρ, hρx⟩ := exists_reflection (x := x) (by omega)
  rcases isoDet_eq Q with hQ | hQ
  · exact hG Q hQ
  · rw [apply_comp_of_det_neg hG hρ hρx hQ, hρx _ hmem]

end Equivariance

end D5.S3.Geometry.Orthogonality.EquivariantTuples
