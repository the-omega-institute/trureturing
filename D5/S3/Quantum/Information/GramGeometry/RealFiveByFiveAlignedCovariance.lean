/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveAlignedCovariance
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Projected covariance for the common aligned real matrix pencil. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveIsotropicSlice
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveProjectionCovariance
import Mathlib.LinearAlgebra.Matrix.Bilinear

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance

section

set_option autoImplicit false

open Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace

open RealFiveByFiveLeadingSpectrum (dot_mulVec_mulVec)
open RealFiveByFiveLeadingSpectrum.Internal (gramSlice energy energy_eq_trace)
open RealFiveByFiveIsotropicSlice
open RealFlatRectangularOddPrefix.Internal (slice_trace)
open RealFiveByFiveProjectionCovariance (SignedDisplacement covariance_projection_trace_le)

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "E₅" => EuclideanSpace ℝ (Fin 5)
local notation "M₅" => Matrix (Fin 5) (Fin 5) ℝ
local notation "I" => Fin 4 ⊕ Unit
local notation "E" => EuclideanSpace ℝ I
local notation "M" => Matrix I I ℝ
local notation "snoc₄" => @Fin.snoc 4 (fun _ => ℝ)

noncomputable def pad : E₄ →ₗ[ℝ] E₅ where
  toFun z := WithLp.toLp 2 (snoc₄ z.ofLp 0)
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change 0 = 0 + (0 : ℝ)
      simp
    · change snoc₄ (fun k : Fin 4 => x k + y k) (0 : ℝ) j.castSucc =
        snoc₄ (fun k : Fin 4 => x k) (0 : ℝ) j.castSucc + snoc₄ (fun k : Fin 4 => y k) (0 : ℝ) j.castSucc
      simp only [Fin.snoc_castSucc]
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change 0 = c * 0
      simp
    · change snoc₄ (fun k : Fin 4 => c * x k) (0 : ℝ) j.castSucc =
        c * snoc₄ (fun k : Fin 4 => x k) (0 : ℝ) j.castSucc
      simp only [Fin.snoc_castSucc]

private theorem pad_apply (z : E₄) : (pad z).ofLp = snoc₄ z.ofLp 0 := rfl

private theorem pad_norm (z : E₄) : ‖pad z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_castSucc]
  simp only [pad_apply, Fin.snoc_castSucc, Fin.snoc_last, add_zero, zero_pow (by decide : 2 ≠ 0)]

private theorem pad_inner (a z : E₄) : ⟪pad a, pad z⟫_ℝ = ⟪a, z⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp only [pad_apply, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]

private theorem homogeneous (A : E₅ →ₗ[ℝ] M₅)
    (h : ∀ z, ‖z‖ = 1 → ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (A z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (z : E₅) (x y : Fin 5 → ℝ) :
    (x ⬝ᵥ (A z *ᵥ y)) ^ 2 ≤ ‖z‖ ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let w := ‖z‖⁻¹ • z
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, hn.ne']
  have hz' : z = ‖z‖ • w := by simp [w, smul_smul, hn.ne']
  conv_lhs => rw [hz']
  rw [map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (h w hw x y) (sq_nonneg ‖z‖)

private theorem aligned_pairing (e : I ≃ Fin 5) (L R : orthogonalGroup (Fin 5) ℝ)
    (A : E₅ →ₗ[ℝ] M₅)
    (h : ∀ z, ‖z‖ = 1 → ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (A z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (z : E₅) (x y : I → ℝ) :
    (x ⬝ᵥ (reindex e.symm e.symm (L.valᵀ * A z * R.val) *ᵥ y)) ^ 2 ≤
      ‖z‖ ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  let B := L.valᵀ * A z * R.val
  have hv : reindex e.symm e.symm B *ᵥ y = (B *ᵥ (y ∘ e.symm)) ∘ e := by
    ext i
    change ∑ j : I, B (e i) (e j) * y j = ∑ j : Fin 5, B (e i) j * y (e.symm j)
    simpa only [Equiv.symm_apply_apply] using
      Equiv.sum_comp e (fun j => B (e i) j * y (e.symm j))
  have hd (u v : Fin 5 → ℝ) : (u ∘ e) ⬝ᵥ (v ∘ e) = u ⬝ᵥ v :=
    Equiv.sum_comp e fun i => u i * v i
  rw [show L.valᵀ * A z * R.val = B from rfl, hv,
    ← show (x ∘ e.symm) ∘ e = x from funext (fun i => by simp), hd]
  change ((x ∘ e.symm) ⬝ᵥ ((L.valᵀ * A z * R.val) *ᵥ (y ∘ e.symm))) ^ 2 ≤ _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  have hc := homogeneous A h z (L.val *ᵥ (x ∘ e.symm)) (R.val *ᵥ (y ∘ e.symm))
  rw [dot_mulVec_mulVec, dot_mulVec_mulVec,
    (mem_orthogonalGroup_iff' _ _).mp L.property,
    (mem_orthogonalGroup_iff' _ _).mp R.property, one_mulVec, one_mulVec,
    ← hd (x ∘ e.symm) (x ∘ e.symm), ← hd (y ∘ e.symm) (y ∘ e.symm)] at hc
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hc

private theorem norm_cap (B : M) (q : ℝ)
    (hq : 0 ≤ q)
    (h : ∀ x y : I → ℝ, (x ⬝ᵥ (B *ᵥ y)) ^ 2 ≤ q * ((x ⬝ᵥ x) * (y ⬝ᵥ y)))
    (y : E) : ‖B.toEuclideanLin y‖ ^ 2 ≤ q * ‖y‖ ^ 2 := by
  have norm_dot (x : E) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  rw [norm_dot, norm_dot]
  change (B *ᵥ y.ofLp) ⬝ᵥ (B *ᵥ y.ofLp) ≤ q * (y.ofLp ⬝ᵥ y.ofLp)
  let s := (B *ᵥ y.ofLp) ⬝ᵥ (B *ᵥ y.ofLp)
  change s ≤ _
  have h₀ : 0 ≤ s := dotProduct_star_self_nonneg _
  rcases h₀.eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg hq (dotProduct_star_self_nonneg _)
  apply le_of_mul_le_mul_left _ hp
  simpa only [← mul_assoc, mul_comm q s, ← pow_two, s] using h (B *ᵥ y.ofLp) y.ofLp

private theorem reindex_energy (e : I ≃ Fin 5) (L R : orthogonalGroup (Fin 5) ℝ) (B : M₅) :
    ((reindex e.symm e.symm (L.valᵀ * B * R.val))ᵀ *
      reindex e.symm e.symm (L.valᵀ * B * R.val)).trace = energy B := by
  have hL := (mem_orthogonalGroup_iff _ _).mp L.property
  have hR := (mem_orthogonalGroup_iff _ _).mp R.property
  let U := L.valᵀ * B * R.val
  change (reindex e.symm e.symm Uᵀ * reindex e.symm e.symm U).trace = _
  change ((reindexLinearEquiv ℝ ℝ e.symm e.symm) Uᵀ *
    (reindexLinearEquiv ℝ ℝ e.symm e.symm) U).trace = _
  rw [reindexLinearEquiv_mul ℝ ℝ e.symm e.symm e.symm Uᵀ U]
  change (∑ i : I, (Uᵀ * U) (e i) (e i)) = energy B
  rw [Equiv.sum_comp e (fun i => (Uᵀ * U) i i), energy_eq_trace]
  change (((L.valᵀ * B * R.val)ᵀ * (L.valᵀ * B * R.val))).trace = _
  simp only [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc L.val L.valᵀ, hL, one_mul]
  rw [trace_mul_comm]
  simp only [mul_assoc, hR, mul_one]

private noncomputable def stack (x : E₄) (r : ℝ) : E :=
  WithLp.toLp 2 (Sum.elim x.ofLp (fun _ => r))

private theorem stack_norm (x : E₄) (r : ℝ) :
    ‖stack x r‖ ^ 2 = ‖x‖ ^ 2 + r ^ 2 := by
  simp [stack, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]

noncomputable def top (B : M) : Matrix (Fin 4) (Fin 4) ℝ :=
  B.submatrix Sum.inl Sum.inl

noncomputable def border (B : M) : E₄ :=
  WithLp.toLp 2 fun i => B (.inl i) (.inr ())

private theorem stack_apply (B : M) (x : E₄) (r : ℝ) :
    B.toEuclideanLin (stack x r) =
      stack ((top B).toEuclideanLin x + r • border B)
        (⟪border Bᵀ, x⟫_ℝ + B (.inr ()) (.inr ()) * r) := by
  ext i
  rcases i with i | i
  · change (∑ j : I, B (.inl i) j * Sum.elim x.ofLp (fun _ => r) j) =
      (∑ j : Fin 4, B (.inl i) (.inl j) * x j) + r * B (.inl i) (.inr ())
    simp [Fintype.sum_sum_type, mul_comm]
  · cases i
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (∑ j : I, B (.inr ()) j * Sum.elim x.ofLp (fun _ => r) j) =
      (∑ j : Fin 4, x j * B (.inr ()) (.inl j)) + B (.inr ()) (.inr ()) * r
    simp [Fintype.sum_sum_type, mul_comm]

noncomputable def reference (d : Fin 4 → ℝ) : M :=
  diagonal (Sum.elim d (fun _ => 0))

private theorem reference_transpose (d : Fin 4 → ℝ) : (reference d)ᵀ = reference d :=
  diagonal_transpose _

private theorem reference_apply (d : Fin 4 → ℝ) (x : E₄) (r : ℝ) :
    (reference d).toEuclideanLin (stack x r) =
      stack ((diagonal d).toEuclideanLin x) 0 := by
  ext i
  change (reference d *ᵥ (stack x r).ofLp) i = _
  rw [reference, mulVec_diagonal]
  rcases i with i | i
  · change d i * x i = (diagonal d *ᵥ x.ofLp) i
    rw [mulVec_diagonal]
  · simp [stack]

private theorem signed_of_cap (A : E₅ →ₗ[ℝ] M) (a z : E₅) (d : Fin 4 → ℝ)
    (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) (horth : ⟪a, z⟫_ℝ = 0)
    (hdiag : A a = reference d) (hcorner : A z (.inr ()) (.inr ()) = 0)
    (hcap : ∀ w x, ‖(A w).toEuclideanLin x‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖x‖ ^ 2)
    (x : E₄) (hx : ‖x‖ = 1) :
    SignedDisplacement ((diagonal d).toEuclideanLin x) ((top (A z)).toEuclideanLin x)
      (border (A z)) ⟪border (A z)ᵀ, x⟫_ℝ := by
  let p := (diagonal d).toEuclideanLin x
  let b := border (A z)
  let y := (top (A z)).toEuclideanLin x
  let c := ⟪border (A z)ᵀ, x⟫_ℝ
  let r := ⟪p, b⟫_ℝ
  have h (t : ℝ) :
      ‖(p + (t ^ 2 * r) • b) + t • y‖ ^ 2 + (t * c) ^ 2 ≤
        (1 + t ^ 2) * (1 + t ^ 2 * r ^ 2) := by
    have hcoeff : ‖a + t • z‖ ^ 2 = 1 + t ^ 2 := by
      simp [norm_add_sq_real, real_inner_smul_right, horth, norm_smul, ha, hz,
        Real.norm_eq_abs, sq_abs]
    have hinput : ‖stack x (t * r)‖ ^ 2 = 1 + t ^ 2 * r ^ 2 := by
      rw [stack_norm, hx, one_pow, mul_pow]
    have hout :
        (A (a + t • z)).toEuclideanLin (stack x (t * r)) =
          stack ((p + (t ^ 2 * r) • b) + t • y) (t * c) := by
      rw [map_add, map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hdiag, reference_apply, stack_apply, hcorner, zero_mul, add_zero]
      ext i
      rcases i with i | i
      · change p i + t * (y i + (t * r) * b i) =
          p i + (t ^ 2 * r) * b i + t * y i
        ring
      · change 0 + t * c = t * c
        ring
    simpa only [hcoeff, hinput, hout, stack_norm] using hcap (a + t • z) (stack x (t * r))
  intro t _
  exact ⟨h t, by simpa only [neg_sq, neg_smul, sub_eq_add_neg] using h (-t)⟩

private theorem border_cap (B : M)
    (h : ∀ x, ‖B.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2) : ‖border B‖ ≤ 1 := by
  have h₀ := h (stack 0 1)
  rw [stack_apply, stack_norm, stack_norm] at h₀
  simp only [map_zero, one_smul, zero_add, inner_zero_right, mul_one, norm_zero,
    zero_pow (by decide : 2 ≠ 0), one_pow] at h₀
  nlinarith [norm_nonneg (border B), sq_nonneg (B (.inr ()) (.inr ()))]

private theorem diag_cap (d : Fin 4 → ℝ)
    (h : ∀ x, ‖(reference d).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (i : Fin 4) : d i ≤ 1 := by
  let x : E₄ := EuclideanSpace.single i 1
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hd : (diagonal d).toEuclideanLin x = d i • x := by
    ext j
    change (diagonal d *ᵥ x.ofLp) j = d i * x j
    rw [mulVec_diagonal]
    by_cases hj : j = i
    · subst j
      rfl
    · have hzero : x j = 0 := by simp [x, hj]
      change d j * x j = d i * x j
      simp [hzero]
  have hc := h (stack x 0)
  rw [reference_apply, stack_norm, stack_norm, hd, norm_smul, hx, Real.norm_eq_abs,
    mul_one, sq_abs] at hc
  nlinarith

private theorem reference_energy (d : Fin 4 → ℝ) :
    ((reference d)ᵀ * reference d).trace = ∑ i, d i ^ 2 := by
  rw [reference_transpose, reference, diagonal_mul_diagonal, trace_diagonal,
    Fintype.sum_sum_type]
  simp [pow_two]

/-- A single physical alignment and an actual plane in the first four coefficient modes. -/
structure Frame (G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ) (l : Fin 5 → ℝ) where
  a : E₅
  a_first_two : ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧
    a = α • EuclideanSpace.basisFun (Fin 5) ℝ 0 + β • EuclideanSpace.basisFun (Fin 5) ℝ 1
  a_unit : ‖a‖ = 1
  left : orthogonalGroup (Fin 5) ℝ
  right : orthogonalGroup (Fin 5) ℝ
  index : I ≃ Fin 5
  pencil : E₅ →ₗ[ℝ] M
  aligned : ∀ z, pencil z = reindex index.symm index.symm (left.valᵀ * gramSlice G z * right.val)
  d : Fin 4 → ℝ
  a_block : pencil a = reference d
  d_pos : ∀ i, 0 < d i
  d_le_one : ∀ i, d i ≤ 1
  energy_eq : ∀ z : E₅, ((pencil z)ᵀ * pencil z).trace = ∑ i, l i * (z i) ^ 2
  defect : 0 ≤ (∑ i, (1 - d i ^ 2)) ∧ (∑ i, (1 - d i ^ 2)) ≤ 4 - l 1
  defect_le : (∑ i, (1 - d i ^ 2)) ≤ 1 / 16
  plane : Submodule ℝ E₄
  plane_dim : Module.finrank ℝ plane = 2
  plane_orth : ∀ z ∈ plane, ⟪a, pad z⟫_ℝ = 0
  plane_corner : ∀ z ∈ plane, pencil (pad z) (.inr ()) (.inr ()) = 0
  cap : ∀ z x, ‖(pencil z).toEuclideanLin x‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖x‖ ^ 2
  cap_transpose : ∀ z x, ‖(pencil z)ᵀ.toEuclideanLin x‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖x‖ ^ 2

/-- The factor and unit cap are the inputs of the pinned five-by-five prefix proof.
The second-eigenvalue lower bound is the scalar input from the middle-range reduction. -/
theorem exists_frame
    (G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ) (l : Fin 5 → ℝ)
    (hl : Antitone l) (hG : G * Gᵀ = diagonal l) (hlower : (63 : ℝ) / 16 ≤ l 1)
    (hcap : ∀ z : E₅, ‖z‖ = 1 → ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (gramSlice G z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    Nonempty (Frame G l) := by
  classical
  obtain ⟨α, β, hαβ, ha, _, haLower, haUpper, _, _, L, R, s, j, hdiag, _, hj, hs⟩ :=
    exists_rank_four_first_two_reference G l hG (hl (by decide : (0 : Fin 5) ≤ 1)) hlower hcap
  let a : E₅ := α • EuclideanSpace.basisFun (Fin 5) ℝ 0 +
    β • EuclideanSpace.basisFun (Fin 5) ℝ 1
  let a₄ : E₄ := α • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
    β • EuclideanSpace.basisFun (Fin 4) ℝ 1
  have hpad : pad a₄ = a := by
    ext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change snoc₄ a₄.ofLp 0 (Fin.last 4) = _
      rw [Fin.snoc_last]
      simp [a, EuclideanSpace.basisFun_apply]
    · change snoc₄ (fun k : Fin 4 => a₄ k) (0 : ℝ) k.castSucc = _
      rw [Fin.snoc_castSucc]
      fin_cases k <;> simp [a, a₄, EuclideanSpace.basisFun_apply]
  let e₀ : I ≃ Fin 5 := (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans
    finSumFinEquiv
  let e := e₀.trans (Equiv.swap (e₀ (.inr ())) j)
  have he : e (.inr ()) = j := by
    change (Equiv.swap (e₀ (.inr ())) j) (e₀ (.inr ())) = j
    exact Equiv.swap_apply_left _ _
  let A := (reindexLinearEquiv ℝ ℝ e.symm e.symm).toLinearMap ∘ₗ
    mulRightLinearMap (Fin 5) ℝ R.val ∘ₗ mulLeftLinearMap (Fin 5) ℝ L.valᵀ ∘ₗ gramSlice G
  have hA (z : E₅) : A z = reindex e.symm e.symm (L.valᵀ * gramSlice G z * R.val) := rfl
  let d (i : Fin 4) := s (e (.inl i))
  have haBlock : A a = reference d := by
    rw [hA, show L.valᵀ * gramSlice G a * R.val = diagonal s from hdiag]
    ext i k
    change diagonal s (e i) (e k) = diagonal (Sum.elim d (fun _ => 0)) i k
    simp only [diagonal_apply, e.injective.eq_iff]
    congr 1
    cases i with
    | inl i => rfl
    | inr i => cases i; exact he ▸ hj
  have hpair := aligned_pairing e L R (gramSlice G) hcap
  have hc (z : E₅) := norm_cap (A z) (‖z‖ ^ 2) (sq_nonneg _) (hA z ▸ hpair z)
  have hct (z : E₅) : ∀ x, ‖(A z)ᵀ.toEuclideanLin x‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖x‖ ^ 2 := by
    apply norm_cap _ _ (sq_nonneg _)
    intro x y
    rw [dotProduct_transpose_mulVec, mul_comm (x ⬝ᵥ x)]
    exact hA z ▸ hpair z y x
  have hd (i : Fin 4) : d i ≤ 1 := by
    apply diag_cap
    simpa only [haBlock, show ‖a‖ = 1 from ha, one_pow, one_mul] using hc a
  have hdefect : (∑ i, (1 - d i ^ 2)) = 4 - energy (gramSlice G a) := by
    have henergy := reindex_energy e L R (gramSlice G a)
    rw [← hA, haBlock, reference_energy] at henergy
    rw [Finset.sum_sub_distrib, henergy]
    simp
  have haL : l 1 ≤ energy (gramSlice G a) := haLower
  have haU : energy (gramSlice G a) ≤ 4 := haUpper
  let corner := (entryLinearMap ℝ ℝ (.inr ()) (.inr ())).comp (A.comp pad)
  obtain ⟨P, hP, hp⟩ := TransverseCoefficientPlane.exists_plane a₄ corner
  refine ⟨{
    a := a
    a_first_two := ⟨α, β, hαβ, rfl⟩
    a_unit := ha
    left := L
    right := R
    index := e
    pencil := A
    aligned := hA
    d := d
    a_block := haBlock
    d_pos := ?_
    d_le_one := hd
    energy_eq := ?_
    defect := ?_
    defect_le := ?_
    plane := P
    plane_dim := hP
    plane_orth := ?_
    plane_corner := fun z hz => (hp z hz).2
    cap := hc
    cap_transpose := hct }⟩
  · intro i
    apply hs
    rw [← he]
    exact fun h => Sum.inl_ne_inr (e.injective h)
  · intro z
    rw [hA, reindex_energy, energy_eq_trace]
    change ((RealFiveByFiveLeadingSpectrum.Internal.rectangularGramSlice G z)ᵀ *
      RealFiveByFiveLeadingSpectrum.Internal.rectangularGramSlice G z).trace = _
    rw [slice_trace, hG]
    simp only [mulVec_diagonal, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by change z i * (l i * z i) = _; ring
  · rw [hdefect]
    exact ⟨sub_nonneg.mpr haU, sub_le_sub_left haL _⟩
  · rw [hdefect]
    linarith
  · intro z hz
    rw [← hpad, pad_inner]
    exact (hp z hz).1

/-- Each retained diagonal entry has the lower bound from the total reference defect. -/
private theorem Frame.diagonal_lower
    {G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ} {l : Fin 5 → ℝ} (F : Frame G l) (i : Fin 4) :
    Real.sqrt (1 - ∑ j, (1 - F.d j ^ 2)) ≤ F.d i := by
  have hnonneg (j : Fin 4) : 0 ≤ 1 - F.d j ^ 2 := by
    have h := pow_le_pow_left₀ (F.d_pos j).le (F.d_le_one j) 2
    simpa using sub_nonneg.mpr h
  have hi : 1 - F.d i ^ 2 ≤ ∑ j, (1 - F.d j ^ 2) :=
    Finset.single_le_sum (f := fun j : Fin 4 => 1 - F.d j ^ 2)
      (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hsq := Real.sq_sqrt (show 0 ≤ 1 - ∑ j, (1 - F.d j ^ 2) by linarith [F.defect_le])
  apply le_of_pow_le_pow_left₀ two_ne_zero (F.d_pos i).le
  linarith

/-- Transfer the middle-range deficit budget to a unit slice in the first four modes. -/
theorem Frame.transverse_defect
    {G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ} {l : Fin 5 → ℝ} (F : Frame G l)
    (hl : Antitone l) (htop : l 0 ≤ 4)
    (hbudget : (4 - l 1) + (4 - l 2) + (4 - l 3) ≤ 3 / 16)
    (z : E₄) (hz : ‖z‖ = 1) :
    let B := F.pencil (pad z)
    let u : ℝ := ∑ i, (1 - F.d i ^ 2)
    let v := 4 - (Bᵀ * B).trace
    0 ≤ v ∧ v ≤ 3 / 16 - 2 * u := by
  have hzsq : ∑ i : Fin 4, (z i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hz, one_pow]
  have htrace : ((F.pencil (pad z))ᵀ * F.pencil (pad z)).trace =
      ∑ i : Fin 4, l i.castSucc * (z i) ^ 2 := by
    rw [F.energy_eq, Fin.sum_univ_castSucc]
    simp only [pad_apply, Fin.snoc_castSucc, Fin.snoc_last, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero]
  have hmin (i : Fin 4) : l 3 ≤ l i.castSucc := hl (by exact Nat.le_of_lt_succ i.isLt)
  have hmax (i : Fin 4) : l i.castSucc ≤ 4 := (hl (Fin.zero_le _)).trans htop
  have hlo := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg (z i)))
  have hhi := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg (z i)))
  rw [← Finset.mul_sum, hzsq, mul_one] at hlo
  rw [← Finset.mul_sum, hzsq, mul_one] at hhi
  have h₂ := hl (by decide : (1 : Fin 5) ≤ 2)
  have hu := F.defect.2
  dsimp only
  rw [htrace]
  constructor <;> linarith

/-- Each unit on the coefficient plane supplies both orientations of the exact
signed covariance inputs. -/
private theorem Frame.signed_displacements {G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ} {l : Fin 5 → ℝ}
    (F : Frame G l) (z : E₄) (hzP : z ∈ F.plane) (hz : ‖z‖ = 1)
    (x : E₄) (hx : ‖x‖ = 1) :
    let B := F.pencil (pad z)
    let D := (diagonal F.d).toEuclideanLin
    SignedDisplacement (D x) ((top B).toEuclideanLin x) (border B) ⟪border Bᵀ, x⟫_ℝ ∧
    SignedDisplacement (D x) ((top B)ᵀ.toEuclideanLin x) (border Bᵀ) ⟪border B, x⟫_ℝ := by
  have hz' : ‖pad z‖ = 1 := by
    have h := pad_norm z
    rw [hz, one_pow] at h
    nlinarith [norm_nonneg (pad z)]
  refine ⟨signed_of_cap _ _ _ _ F.a_unit hz' (F.plane_orth z hzP) F.a_block
    (F.plane_corner z hzP) F.cap x hx, ?_⟩
  let T := (transposeLinearEquiv I I ℝ ℝ).toLinearMap ∘ₗ F.pencil
  have hTa : T F.a = reference F.d := by
    change (F.pencil F.a)ᵀ = _
    rw [F.a_block, reference_transpose]
  have h := signed_of_cap T F.a (pad z) F.d F.a_unit hz' (F.plane_orth z hzP) hTa
    (F.plane_corner z hzP) F.cap_transpose x hx
  change SignedDisplacement _ ((top (F.pencil (pad z))ᵀ).toEuclideanLin x)
    (border (F.pencil (pad z))ᵀ) ⟪border ((F.pencil (pad z))ᵀ)ᵀ, x⟫_ℝ at h
  rw [transpose_transpose] at h
  exact h

/-- The trace of the retained covariance on a physical submodule. -/
noncomputable def covarianceTrace (B : M) (W : Submodule ℝ E₄) : ℝ :=
  let X := top B
  let b := border B
  let c := border Bᵀ
  let S := (1 / 2 : ℝ) • (X + Xᵀ)
  let K := (1 / 2 : ℝ) • (X - Xᵀ)
  let C := Kᵀ * K + S * S + vecMulVec b.ofLp b.ofLp + vecMulVec c.ofLp c.ofLp
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.toEuclideanLin.symm W.starProjection.toLinearMap
  (P * C).trace

/-- Apply the existing projection estimate to any physical two-plane containing
the two borders of a unit coefficient slice. -/
private theorem Frame.covariance {G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ} {l : Fin 5 → ℝ}
    (F : Frame G l) (z : E₄) (hzP : z ∈ F.plane) (hz : ‖z‖ = 1)
    (W : Submodule ℝ E₄) (hW : Module.finrank ℝ W = 2) :
    let B := F.pencil (pad z)
    let u := ∑ i, (1 - F.d i ^ 2)
    border B ∈ W → border Bᵀ ∈ W → covarianceTrace B W ≤ 2 + Real.sqrt u + u := by
  intro B u hbW hcW
  let X := top B
  let b := border B
  let c := border Bᵀ
  unfold covarianceTrace
  have hq : ‖pad z‖ ^ 2 = 1 := by rw [pad_norm, hz, one_pow]
  have hb := border_cap B (fun x => by simpa only [B, hq, one_mul] using F.cap (pad z) x)
  have hc := border_cap Bᵀ
    (fun x => by simpa only [B, hq, one_mul] using F.cap_transpose (pad z) x)
  apply covariance_projection_trace_le F.d X W hW b c hbW hcW
    (fun i => (F.d_pos i).le) F.d_le_one hb hc
  · exact F.defect_le.trans (by norm_num)
  · intro x hx
    exact (F.signed_displacements z hzP hz x hx).1
  · intro x hx
    exact (F.signed_displacements z hzP hz x hx).2

/-- At the R187 odd zero, the physical orthogonal complement contains both
borders and satisfies the projected covariance estimate at the same coefficient. -/
theorem Frame.exists_isotropic_covariance
    {G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ} {l : Fin 5 → ℝ} (F : Frame G l) :
    ∃ z ∈ F.plane, ‖z‖ = 1 ∧
      let B := F.pencil (pad z)
      let K := (1 / 2 : ℝ) • (top B - (top B)ᵀ)
      let u := ∑ i, (1 - F.d i ^ 2)
      ∃ V : Submodule ℝ E₄, Module.finrank ℝ V = 2 ∧
        Module.finrank ℝ Vᗮ = 2 ∧ border B ∈ Vᗮ ∧ border Bᵀ ∈ Vᗮ ∧
        (∀ x ∈ V, ∀ y ∈ V, ⟪x, K.toEuclideanLin y⟫_ℝ = 0) ∧
        covarianceTrace B Vᗮ ≤ 2 + Real.sqrt u + u := by
  let entry (i j : I) : E₄ →ₗ[ℝ] ℝ :=
    (entryLinearMap ℝ ℝ i j).comp (F.pencil.comp pad)
  let k (i j : Fin 4) : E₄ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((1 / 2 : ℝ) • (entry (.inl i) (.inl j) - entry (.inl j) (.inl i)))
  let b (i : Fin 4) : E₄ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (entry (.inl i) (.inr ()))
  let c (i : Fin 4) : E₄ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (entry (.inr ()) (.inl i))
  have hskew (z : E₄) (_ : z ∈ F.plane) :
      (fun i j => k i j z : Matrix (Fin 4) (Fin 4) ℝ)ᵀ = -(fun i j => k i j z) := by
    ext i j
    change 1 / 2 * (entry (.inl j) (.inl i) z - entry (.inl i) (.inl j) z) =
      -(1 / 2 * (entry (.inl i) (.inl j) z - entry (.inl j) (.inl i) z))
    ring
  obtain ⟨z, hzP, hz, _, V, hV, hperp, hiso⟩ :=
    OddIsotropicPlane.exists_unit_isotropic_plane F.plane F.plane_dim k b c hskew
  let B := F.pencil (pad z)
  have hdim := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, hV] at hdim
  have hW : Module.finrank ℝ Vᗮ = 2 := by omega
  have hinc : OddIsotropicPlane.borderSpan (border B) (border Bᵀ) ≤ Vᗮ := by
    rw [← Submodule.orthogonal_orthogonal (OddIsotropicPlane.borderSpan (border B) (border Bᵀ))]
    exact Submodule.orthogonal_le (show V ≤ (OddIsotropicPlane.borderSpan (border B) (border Bᵀ))ᗮ
      from hperp)
  have hb : border B ∈ Vᗮ := hinc (Submodule.subset_span ⟨0, rfl⟩)
  have hc : border Bᵀ ∈ Vᗮ := hinc (Submodule.subset_span ⟨1, rfl⟩)
  exact ⟨z, hzP, hz, V, hV, hW, hb, hc, hiso, F.covariance z hzP hz Vᗮ hW hb hc⟩


end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance
