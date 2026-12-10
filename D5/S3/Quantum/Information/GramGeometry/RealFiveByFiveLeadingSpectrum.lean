/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The leading, second and fifth covariance eigenvalue bounds for flat real five-by-five product statistics. -/

import D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo
import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
import D5.S3.QuantumBounds.SpectralTracePrefix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators RealInnerProductSpace Kronecker

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
  (trace_le_rank_of_complement_posSemidef)

/- Coefficient matrices for the symmetric and alternating slices. -/
private abbrev Coeff := Matrix (Fin 5) (Fin 5) ℝ

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A two-dimensional real plane of output directions contains a unit direction
whose image under any linear map to odd square matrices is singular. -/
theorem singular_unit_in_orthonormal_plane
    (hodd : Odd (Fintype.card ι)) (A : E →ₗ[ℝ] Matrix ι ι ℝ)
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u,v⟫ = 0) :
    ∃ a b : ℝ, ‖a • u + b • v‖ = 1 ∧ (A (a • u + b • v)).det = 0 := by
  let path (t : ℝ) := (1 - 2*t) • u + (t*(1-t)) • v
  let f (t : ℝ) := (A (path t)).det
  have he (t : ℝ) : A (path t) =
      (1 - 2*t) • A u + (t*(1-t)) • A v := by simp [path]
  have hf : Continuous f := by
    have hmat : Continuous (fun t : ℝ =>
        (1 - 2*t) • A u + (t*(1-t)) • A v) := by fun_prop
    exact hmat.matrix_det.congr (by intro t; exact congrArg Matrix.det (he t).symm)
  have hf0 : f 0 = (A u).det := by simp [f, he]
  have hf1 : f 1 = -(A u).det := by
    have hmat : A (path 1) = -A u := by rw [he]; norm_num
    change (A (path 1)).det = _
    rw [hmat, Matrix.det_neg, hodd.neg_pow, one_pow, neg_one_mul]
  have hcross : ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
    by_cases h : (A u).det ≤ 0
    · have hmem : 0 ∈ Set.Icc (f 0) (f 1) := by
        rw [hf0, hf1]
        exact ⟨h, by linarith only [h]⟩
      exact intermediate_value_Icc zero_le_one hf.continuousOn hmem
    · have hmem : 0 ∈ Set.Icc (f 1) (f 0) := by
        rw [hf0, hf1]
        exact ⟨by linarith only [h], le_of_lt (lt_of_not_ge h)⟩
      exact intermediate_value_Icc' zero_le_one hf.continuousOn hmem
  obtain ⟨t, ht, hz⟩ := hcross
  have hselfu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hselfv : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : ⟪v,u⟫ = 0 := by rwa [real_inner_comm]
  have hnz : path t ≠ 0 := by
    intro hn
    have h1 : 1 - 2*t = 0 := by
      simpa only [path, inner_add_left, real_inner_smul_left, hselfu, hvu,
        mul_one, mul_zero, add_zero, inner_zero_left] using
        congrArg (fun w : E => ⟪w,u⟫) hn
    have h2 : t*(1-t) = 0 := by
      simpa only [path, inner_add_left, real_inner_smul_left, hselfv, huv,
        mul_one, mul_zero, zero_add, inner_zero_left] using
        congrArg (fun w : E => ⟪w,v⟫) hn
    rcases mul_eq_zero.mp h2 with h2 | h2 <;> linarith only [h1,h2]
  let d := ‖path t‖⁻¹
  have hnormalize : d • path t = (d*(1-2*t)) • u + (d*(t*(1-t))) • v := by
    dsimp only [path]
    rw [smul_add, smul_smul, smul_smul]
  refine ⟨d*(1-2*t), d*(t*(1-t)), ?_, ?_⟩
  · rw [← hnormalize, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)
  · rw [← hnormalize, map_smul, Matrix.det_smul]
    change d ^ Fintype.card ι * f t = 0
    rw [hz, mul_zero]

end

noncomputable def Internal.energy (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j ^ 2

open Internal

theorem Internal.energy_eq_trace (M : Matrix (Fin 5) (Fin 5) ℝ) :
    energy M = (Mᵀ * M).trace := by
  rw [energy, Matrix.trace]
  simpa only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq] using
    (Finset.sum_comm (f := fun i j : Fin 5 => M i j * M i j))

private theorem rank_le_four_of_det_zero (M : Matrix (Fin 5) (Fin 5) ℝ) (h : M.det = 0) :
    M.rank ≤ 4 := by
  have hn : M.mulVecLin.ker ≠ ⊥ := by
    intro hbot
    have hi : Function.Injective M.mulVec := LinearMap.ker_eq_bot.mp hbot
    exact (M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero h
  have hnull : Module.finrank ℝ M.mulVecLin.ker ≠ 0 := fun hz =>
    hn (Submodule.finrank_eq_zero.mp hz)
  have hd := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank + Module.finrank ℝ M.mulVecLin.ker = Module.finrank ℝ (Fin 5 → ℝ) at hd
  simp only [Module.finrank_pi, Fintype.card_fin] at hd
  omega

private theorem energy_le_rank (M : Matrix (Fin 5) (Fin 5) ℝ)
    (h : ((1 : Matrix (Fin 5) (Fin 5) ℝ) - Mᵀ * M).PosSemidef) :
    energy M ≤ M.rank := by
  rw [energy_eq_trace, ← Matrix.rank_transpose_mul_self M]
  exact D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds.trace_le_rank_of_complement_posSemidef _ h

private theorem energy_le_four_of_singular (M : Matrix (Fin 5) (Fin 5) ℝ)
    (hc : ((1 : Matrix (Fin 5) (Fin 5) ℝ) - Mᵀ * M).PosSemidef)
    (hd : M.det = 0) : energy M ≤ 4 := by
  apply (energy_le_rank M hc).trans
  exact_mod_cast rank_le_four_of_det_zero M hd

theorem Internal.contraction_of_squared_pairing (M : Matrix (Fin 5) (Fin 5) ℝ)
    (h : ∀ x y : Fin 5 → ℝ, (x ⬝ᵥ (M *ᵥ y))^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y)) :
    ((1 : Matrix (Fin 5) (Fin 5) ℝ) - Mᵀ * M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    let a := (M *ᵥ y) ⬝ᵥ (M *ᵥ y)
    let b := y ⬝ᵥ y
    have hb : 0 ≤ b := by
      dsimp only [b, dotProduct]
      exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hs : a^2 ≤ a*b := h (M *ᵥ y) y
    change a ≤ b
    by_contra! hz
    have hlt := mul_lt_mul_of_pos_left hz (hb.trans_lt hz)
    exact (not_lt_of_ge hs) (by simpa only [pow_two] using hlt)

section
variable {κ : Type*} [Fintype κ]

noncomputable def Internal.rectangularGramSlice {n : ℕ} (G : Matrix κ (Fin n × Fin n) ℝ) :
    EuclideanSpace ℝ κ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun w i j := ∑ l, w l * G l (i,j)
  map_add' x y := by
    ext i j
    change (∑ l, (x l + y l) * G l (i,j)) = (∑ l, x l * G l (i,j)) + ∑ l, y l * G l (i,j)
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i j
    change (∑ l, (c * x l) * G l (i,j)) = c * ∑ l, x l * G l (i,j)
    simp only [mul_assoc, Finset.mul_sum]

noncomputable def Internal.gramSlice (G : Matrix κ (Fin 5 × Fin 5) ℝ) :
    EuclideanSpace ℝ κ →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ :=
  rectangularGramSlice G

theorem Internal.slice_pairing (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (w : EuclideanSpace ℝ κ) (x y : Fin 5 → ℝ) :
    x ⬝ᵥ (gramSlice G w *ᵥ y) = ⟪w, WithLp.toLp 2 (G *ᵥ productVector x y)⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (∑ i, x i * ∑ j, ((∑ l, w l * G l (i,j)) * y j)) =
    ∑ l, (∑ ij, G l ij * (x ij.1 * y ij.2)) * w l
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ l, ∑ j, x i * (w l * G l (i,j) * y j) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem slice_energy (G : Matrix κ (Fin 5 × Fin 5) ℝ) (w : EuclideanSpace ℝ κ) :
    energy (gramSlice G w) = w.ofLp ⬝ᵥ ((G * Gᵀ) *ᵥ w.ofLp) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec]
  change (∑ i, ∑ j, (∑ l, w l * G l (i,j))^2) =
    ∑ ij, (∑ l, G l ij * w l) * ∑ l, G l ij * w l
  simp only [Fintype.sum_prod_type, pow_two, mul_comm]

end

section
noncomputable def Internal.symmetricPart (B : Coeff) : Coeff := (1/2 : ℝ) • (B + Bᵀ)
private noncomputable def alternatingPart : Coeff →ₗ[ℝ] Coeff :=
  (1 / 2 : ℝ) • (LinearMap.id -
    (Matrix.transposeLinearEquiv (Fin 5) (Fin 5) ℝ ℝ).toLinearMap)

private theorem alternatingPart_apply (B : Coeff) :
    alternatingPart B = (1 / 2 : ℝ) • (B - Bᵀ) := rfl

private theorem energy_split (B : Coeff) :
    energy B = energy (symmetricPart B) + energy (alternatingPart B) := by
  let f (i j : Fin 5) := (B i j)^2
  have hswap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  unfold energy
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, symmetricPart, alternatingPart_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  symm
  calc
    _ = ∑ i, ∑ j, (1/2 : ℝ) * (f i j+f j i) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp [f]; ring
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      change (1/2 : ℝ) * (∑ i, ∑ j, f i j) + (1/2 : ℝ)*(∑ i, ∑ j, f j i) = _
      rw [hswap]
      change (1/2 : ℝ) * (∑ i, ∑ j, f i j) + (1/2 : ℝ)*(∑ i, ∑ j, f i j) = ∑ i, ∑ j, f i j
      ring

theorem Internal.symmetricPart_hermitian (B : Coeff) : (symmetricPart B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [symmetricPart, Matrix.transpose_smul, Matrix.transpose_add, add_comm]

theorem Internal.quadratic_symmetricPart (B : Coeff) (u : Fin 5 → ℝ) :
    u ⬝ᵥ (symmetricPart B *ᵥ u) = u ⬝ᵥ (B *ᵥ u) := by
  rw [symmetricPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, Matrix.dotProduct_transpose_mulVec, smul_eq_mul]
  ring

private theorem skew_contraction_from_bilinear (B : Coeff)
    (h : ∀ x y : Fin 5 → ℝ, (x ⬝ᵥ (B *ᵥ y))^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y)) :
    ((1 : Coeff) - (alternatingPart B)ᵀ * alternatingPart B).PosSemidef := by
  apply Internal.contraction_of_squared_pairing
  intro x y
  rw [alternatingPart_apply, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul,
    dotProduct_sub, Matrix.dotProduct_transpose_mulVec, smul_eq_mul]
  have hs : 0 ≤ (x ⬝ᵥ (B *ᵥ y) + y ⬝ᵥ (B *ᵥ x))^2 := sq_nonneg _
  nlinarith only [h x y, h y x, hs]

private theorem energy_eigenvalues (B : Coeff) (hB : B.IsHermitian) :
    energy B = ∑ i, (hB.eigenvalues i) ^ 2 := by
  have hBt : Bᵀ = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq
  rw [energy_eq_trace, hBt, ← pow_two]
  exact D5.S3.QuantumBounds.SpectralTracePrefix.trace_sq_eq_sum_eigenvalue_sq hB

private theorem deficit_bound (d : Fin 5 → ℝ) (hd : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1)
    (a : ℝ) (ha : 4 ≤ a) (hsum : ∑ i, d i^2 = a) :
    (∑ i, (1-d i)) ≤ 1 - Real.sqrt (a-4) := by
  let s := Real.sqrt (a-4)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s^2 = a-4 := Real.sq_sqrt (sub_nonneg.mpr ha)
  have htotal : ∑ i, (1-d i^2) = 5-a := by simp [Finset.sum_sub_distrib,hsum]
  have hdlow (i : Fin 5) : s ≤ d i := by
    apply (sq_le_sq₀ hs (hd i)).1
    have hh := Finset.single_le_sum (s := Finset.univ) (f := fun j => 1-d j^2)
      (fun j _ => by nlinarith only [(sq_le_sq₀ (hd j) zero_le_one).2 (hd1 j)]) (Finset.mem_univ i)
    rw [htotal] at hh
    linarith only [hh,hss]
  have hweight (i : Fin 5) : (1+s)*(1-d i) ≤ 1-d i^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr (hdlow i)) (sub_nonneg.mpr (hd1 i))
    nlinarith only [hm]
  have hle := Finset.sum_le_sum fun (i : Fin 5) (_ : i ∈ Finset.univ) => hweight i
  rw [← Finset.mul_sum, htotal] at hle
  have hp : 0 < 1+s := by positivity
  apply (le_of_mul_le_mul_left ?_ hp)
  calc
    _ ≤ 5-a := hle
    _ = (1+s)*(1-s) := by nlinarith only [hss]

variable {κ : Type*} [Fintype κ]

theorem dot_self_of_norm_one {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) : v.ofLp ⬝ᵥ v.ofLp = 1 := by
  have hn : ‖v‖^2 = (1 : ℝ)^2 := congrArg (fun t : ℝ => t^2) hv
  rw [EuclideanSpace.real_norm_sq_eq, one_pow] at hn
  simpa only [dotProduct, pow_two] using hn

theorem Internal.flat_norm_lp (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x)*(y ⬝ᵥ y)) (x y : Fin 5 → ℝ) :
    ‖WithLp.toLp 2 (G *ᵥ productVector x y)‖^2 = (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
  rw [EuclideanSpace.real_norm_sq_eq, ← hflat x y]
  change (∑ i, (G *ᵥ productVector x y) i ^ 2) = (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y)
  simp only [pow_two, dotProduct]

theorem Internal.squared_slice_pairing (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (w : EuclideanSpace ℝ κ) (hw : ‖w‖ = 1)
    (x y : Fin 5 → ℝ) :
    (x ⬝ᵥ (gramSlice G w *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [slice_pairing, ← flat_norm_lp G hflat]
  have h := abs_real_inner_le_norm w (WithLp.toLp 2 (G *ᵥ productVector x y))
  rw [hw, one_mul] at h
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h

private theorem slice_contraction (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (w : EuclideanSpace ℝ κ) (hw : ‖w‖ = 1) :
    ((1 : Coeff) - (gramSlice G w)ᵀ * gramSlice G w).PosSemidef :=
  Internal.contraction_of_squared_pairing _ (squared_slice_pairing G hflat w hw)

theorem Internal.bessel_slice (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (w : Fin 2 → EuclideanSpace ℝ κ) (hw : Orthonormal ℝ w)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x)*(y ⬝ᵥ y)) (v : Fin 5 → ℝ) (hv : v ⬝ᵥ v = 1) :
    (v ⬝ᵥ (gramSlice G (w 0) *ᵥ v))^2 + (v ⬝ᵥ (gramSlice G (w 1) *ᵥ v))^2 ≤ 1 := by
  have h := hw.sum_inner_products_le (s := Finset.univ) (WithLp.toLp 2 (G *ᵥ productVector v v))
  simp only [Fin.sum_univ_two, ← slice_pairing, Real.norm_eq_abs, sq_abs, flat_norm_lp G hflat, hv, mul_one] at h
  exact h

theorem Internal.diag_on_basis {n : ℕ} (d : Fin n → ℝ) (P : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (∑ j, (P j).ofLp ⬝ᵥ (Matrix.diagonal d *ᵥ (P j).ofLp)) = ∑ i, d i := by
  have hcols (i : Fin n) : (∑ j, (P j).ofLp i ^ 2) = 1 := by
    simpa only [EuclideanSpace.basisFun_inner, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i, one_pow]
      using P.sum_sq_inner_left (EuclideanSpace.basisFun (Fin n) ℝ i)
  simp only [Matrix.mulVec_diagonal, dotProduct]
  calc
    _ = ∑ j, ∑ i, d i * (P j).ofLp i ^ 2 := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum,hcols,mul_one]

private theorem sym_slice_energy_bound (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (w : Fin 2 → EuclideanSpace ℝ κ) (hw : Orthonormal ℝ w)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x)*(y ⬝ᵥ y)) (d : Fin 5 → ℝ) (hD : gramSlice G (w 0) = Matrix.diagonal d) :
    energy (symmetricPart (gramSlice G (w 1))) ≤ 5 - (∑ i, d i) ^ 2 / 5 := by
  let B := gramSlice G (w 1)
  let S := symmetricPart B
  let hS := symmetricPart_hermitian B
  let P := hS.eigenvectorBasis
  let v (i : Fin 5) := (P i).ofLp
  let A (i : Fin 5) := v i ⬝ᵥ (Matrix.diagonal d *ᵥ v i)
  have hv (i : Fin 5) : v i ⬝ᵥ v i = 1 := dot_self_of_norm_one _ (P.orthonormal.1 i)
  have hval (i : Fin 5) : v i ⬝ᵥ (B *ᵥ v i) = hS.eigenvalues i := by
    rw [← quadratic_symmetricPart]
    symm
    simpa only [star_trivial,RCLike.re_to_real] using hS.eigenvalues_eq i
  have hi (i : Fin 5) : (hS.eigenvalues i)^2 ≤ 1 - A i ^ 2 := by
    have hb := bessel_slice G w hw hflat (v i) (hv i)
    rw [hD, show gramSlice G (w 1) = B from rfl, hval] at hb
    change A i ^ 2 + (hS.eigenvalues i)^2 ≤ 1 at hb
    linarith only [hb]
  have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5))
    (fun _ => (1 : ℝ)) A
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hcs
  rw [show (∑ i, A i) = ∑ i, d i from diag_on_basis d P] at hcs
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hh
  change energy S ≤ _
  rw [energy_eigenvalues S hS]
  linarith only [hh, hcs]

/-- For a unit output direction orthogonal to the top direction and with skew
rank at most two, the Rayleigh lower bound of its span controls the fifth
eigenvalue. The input coordinates have already been aligned to the top slice. -/
private theorem fifth_bound_of_aligned_skew_direction (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (w : Fin 2 → EuclideanSpace ℝ κ) (hw : Orthonormal ℝ w)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x)*(y ⬝ᵥ y)) (d : Fin 5 → ℝ) (hD : gramSlice G (w 0) = Matrix.diagonal d)
    (hd : ∀ i, 0 ≤ d i) (a m : ℝ) (ha : 4 ≤ a)
    (htop : (G * Gᵀ) *ᵥ (w 0).ofLp = a • (w 0).ofLp)
    (hskew : (alternatingPart (gramSlice G (w 1))).rank ≤ 2)
    (hRayleigh : m ≤ (w 1).ofLp ⬝ᵥ ((G * Gᵀ) *ᵥ (w 1).ofLp)) :
    m ≤ 7 - (4 + Real.sqrt (a - 4)) ^ 2 / 5 := by
  have hd1 (i : Fin 5) : d i ≤ 1 := by
    have h := squared_slice_pairing G hflat (w 0) (hw.1 0) (Pi.single i 1) (Pi.single i 1)
    simpa [hD, abs_of_nonneg (hd i)] using h
  have hsum : ∑ i, d i^2 = a := by
    have h := slice_energy G (w 0)
    rw [hD, htop, dotProduct_smul, smul_eq_mul] at h
    have hh := dot_self_of_norm_one _ (hw.1 0)
    rw [hh,mul_one] at h
    rw [← h]
    simp [energy, Matrix.diagonal_apply, ite_pow]
  let K := alternatingPart (gramSlice G (w 1))
  have hK := energy_le_rank K (skew_contraction_from_bilinear _
    (squared_slice_pairing G hflat (w 1) (hw.1 1)))
  have hK₂ : energy K ≤ 2 := hK.trans (by exact_mod_cast hskew)
  have hS := sym_slice_energy_bound G w hw hflat d hD
  have hT := deficit_bound d hd hd1 a ha hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hT
  have htrace : 4 + Real.sqrt (a - 4) ≤ ∑ i, d i := by linarith only [hT]
  have hsquare := (sq_le_sq₀ (by positivity : 0 ≤ 4 + Real.sqrt (a - 4))
    (Finset.sum_nonneg fun i _ => hd i)).2 htrace
  rw [← slice_energy,energy_split] at hRayleigh
  change m ≤ energy (symmetricPart (gramSlice G (w 1))) + energy K at hRayleigh
  linarith only [hRayleigh,hS,hK₂,hsquare]

end

section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

theorem rayleigh_of_eigenfamily (C : Matrix κ κ ℝ)
    (v : ι → EuclideanSpace ℝ κ) (hv : Orthonormal ℝ v) (l r : ι → ℝ)
    (heig : ∀ i, C *ᵥ (v i).ofLp = l i • (v i).ofLp)
    (y : EuclideanSpace ℝ κ) (hy : y = ∑ i, r i • v i)
    (hyn : ‖y‖ = 1) (m : ℝ) (hl : ∀ i, m ≤ l i) :
    m ≤ y.ofLp ⬝ᵥ (C *ᵥ y.ofLp) := by
  classical
  have hApply : WithLp.toLp 2 (C *ᵥ y.ofLp) = ∑ i, (r i * l i) • v i := by
    change C.toEuclideanLin y = _
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, mul_smul]
    congr 1
    apply WithLp.ofLp_injective
    exact heig i
  have hn : (∑ i, r i * r i) = 1 := by
    have hh : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hyn, one_pow]
    rw [hy, hv.inner_sum _ _ Finset.univ] at hh
    simpa using hh
  have hq : y.ofLp ⬝ᵥ (C *ᵥ y.ofLp) = ∑ i, r i * (r i * l i) := by
    calc
      _ = ⟪y, WithLp.toLp 2 (C *ᵥ y.ofLp)⟫ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        exact dotProduct_comm ..
      _ = _ := by
        rw [hApply, hy]
        simpa using hv.inner_sum r (fun i => r i * l i) Finset.univ
  rw [hq, ← mul_one m, ← hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (hl i) (mul_self_nonneg (r i))
  simpa only [mul_left_comm m, mul_comm m, mul_assoc] using h

variable [DecidableEq κ]

/-- The covariance eigenbasis indexed in decreasing eigenvalue order. -/
noncomputable def orderedEigenvector {C : Matrix κ κ ℝ} (hC : C.IsHermitian)
    (i : Fin (Fintype.card κ)) : EuclideanSpace ℝ κ :=
  hC.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) i)

theorem ordered_eigenvector_orthonormal {C : Matrix κ κ ℝ} (hC : C.IsHermitian) :
    Orthonormal ℝ (orderedEigenvector hC) :=
  hC.eigenvectorBasis.orthonormal.comp _ (Fintype.equivOfCardEq (Fintype.card_fin _)).injective

theorem ordered_eigenvector_mulVec {C : Matrix κ κ ℝ} (hC : C.IsHermitian)
    (i : Fin (Fintype.card κ)) :
    C *ᵥ (orderedEigenvector hC i).ofLp = hC.eigenvalues₀ i • (orderedEigenvector hC i).ofLp := by
  simpa only [orderedEigenvector, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    using hC.mulVec_eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) i)

/-- Positions of the second through fifth covariance eigenvectors. -/
private def middleIndex (hk : 5 ≤ Fintype.card κ) (i : Fin 4) : Fin (Fintype.card κ) :=
  Fin.castLE hk i.succ

/-- In coordinates where the top covariance eigendirection has nonnegative
diagonal slice, a unit direction in the second-to-fifth eigenspace with
alternating rank at most two gives a bound on the fifth covariance eigenvalue. -/
private theorem fifth_eigenvalue_bound_of_aligned_skew_direction (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (C : Matrix κ κ ℝ) (hC : C.IsHermitian) (hGram : G * Gᵀ = C)
    (hk : 5 ≤ Fintype.card κ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (d : Fin 5 → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hD : gramSlice G (orderedEigenvector hC ⟨0, by omega⟩) = Matrix.diagonal d)
    (ha : 4 ≤ hC.eigenvalues₀ ⟨0, by omega⟩)
    (y : EuclideanSpace ℝ κ) (hy : ‖y‖ = 1)
    (hspan : y ∈ Submodule.span ℝ (Set.range (orderedEigenvector hC ∘ middleIndex hk)))
    (hskew : (alternatingPart (gramSlice G y)).rank ≤ 2) :
    hC.eigenvalues₀ ⟨4, by omega⟩ ≤
      7 - (4 + Real.sqrt (hC.eigenvalues₀ ⟨0, by omega⟩ - 4)) ^ 2 / 5 := by
  subst C
  let u (i : Fin (Fintype.card κ)) := orderedEigenvector hC i
  let v (i : Fin 4) := u (middleIndex hk i)
  let top : Fin (Fintype.card κ) := ⟨0, by omega⟩
  let bottom : Fin (Fintype.card κ) := ⟨4, by omega⟩
  have hu := ordered_eigenvector_orthonormal hC
  have hv : Orthonormal ℝ v :=
    hu.comp _ ((Fin.castLE_injective hk).comp (Fin.succ_injective 4))
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hlin : y = ∑ i, r i • v i := hr.symm
  have horth (i : Fin 4) : ⟪u top, v i⟫ = 0 := by
    apply hu.inner_eq_zero
    intro e
    have he := congrArg Fin.val e
    change 0 = i.val + 1 at he
    omega
  have hinner : ⟪u top, y⟫ = 0 := by
    rw [hlin, inner_sum]
    simp only [inner_smul_right, horth, mul_zero, Finset.sum_const_zero]
  let w : Fin 2 → EuclideanSpace ℝ κ := ![u top, y]
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · have hun : ‖u top‖ = 1 := hu.norm_eq_one top
      simp [w, hun]
    · simpa [w] using hinner
    · simpa [w, real_inner_comm] using hinner
    · simp [w, hy]
  have hRayleigh : hC.eigenvalues₀ bottom ≤ y.ofLp ⬝ᵥ ((G * Gᵀ) *ᵥ y.ofLp) :=
    rayleigh_of_eigenfamily _ v hv _ r
      (fun i => ordered_eigenvector_mulVec hC (middleIndex hk i))
      y hlin hy _ (fun i => hC.eigenvalues₀_antitone (show middleIndex hk i ≤ bottom by
        change i.val + 1 ≤ 4
        omega))
  exact fifth_bound_of_aligned_skew_direction G w hw hflat d hD hd
    (hC.eigenvalues₀ top) (hC.eigenvalues₀ bottom) ha (ordered_eigenvector_mulVec hC top)
    hskew hRayleigh

end

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An odd determinant bounds the second largest covariance eigenvalue
when each unit direction gives a contracting five-by-five slice. -/
private theorem second_eigenvalue_le_four_of_contracting_slices (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hcontract : ∀ (x : EuclideanSpace ℝ κ), ‖x‖ = 1 →
      ((1 : Matrix (Fin 5) (Fin 5) ℝ) - (gramSlice G x)ᵀ * gramSlice G x).PosSemidef)
    (hS : (G * Gᵀ).IsHermitian) (hk : 2 ≤ Fintype.card κ) :
    hS.eigenvalues₀ ⟨1, by omega⟩ ≤ 4 := by
  let w (i : Fin 2) := orderedEigenvector hS (Fin.castLE hk i)
  have hw : Orthonormal ℝ w :=
    (ordered_eigenvector_orthonormal hS).comp _ (Fin.castLE_injective hk)
  let u := w 0
  let v := w 1
  obtain ⟨a, b, hab, hsing⟩ := singular_unit_in_orthonormal_plane
    (by decide : Odd (Fintype.card (Fin 5))) (gramSlice G) u v
    (hw.norm_eq_one 0) (hw.norm_eq_one 1) (hw.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1))
  have henergy := energy_le_four_of_singular _ (hcontract _ hab) hsing
  rw [slice_energy] at henergy
  let r : Fin 2 → ℝ := ![a,b]
  have hlin : a • u + b • v = ∑ i, r i • w i := by
    simp [Fin.sum_univ_two, r, u, v]
  have hRayleigh := rayleigh_of_eigenfamily (G * Gᵀ) w hw
    (hS.eigenvalues₀ ∘ Fin.castLE hk) r
    (fun i => ordered_eigenvector_mulVec hS (Fin.castLE hk i))
    _ hlin hab (hS.eigenvalues₀ (Fin.castLE hk 1)) (fun i => hS.eigenvalues₀_antitone (by
      change i.val ≤ (1 : ℕ)
      omega))
  exact hRayleigh.trans henergy

/-- An odd determinant forces the second largest output Gram eigenvalue below
or at four for every real five-by-five norm composition. -/
theorem second_eigenvalue_le_four (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hS : (G * Gᵀ).IsHermitian) (hk : 2 ≤ Fintype.card κ) :
    hS.eigenvalues₀ ⟨1, by omega⟩ ≤ 4 := by
  exact second_eigenvalue_le_four_of_contracting_slices G (slice_contraction G hflat) hS hk

omit [DecidableEq κ] in
/-- For unit-direction contractions into five-by-five matrices, all covariance
eigenvalues except the largest are at most four, and the largest is at most five. -/
theorem contraction_slice_covariance_trace_le (T : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hpair : ∀ (w : EuclideanSpace ℝ κ), ‖w‖ = 1 → ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (gramSlice T w *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hk : 2 ≤ Fintype.card κ) :
    (T * Tᵀ).trace ≤ 4 * (Fintype.card κ : ℝ) + 1 := by
  classical
  have hS : (T * Tᵀ).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self T
  have hc w hw := Internal.contraction_of_squared_pairing (gramSlice T w) (hpair w hw)
  have hsecond := second_eigenvalue_le_four_of_contracting_slices T hc hS hk
  let top : Fin (Fintype.card κ) := ⟨0, by omega⟩
  let w := orderedEigenvector hS top
  have hw : ‖w‖ = 1 := (ordered_eigenvector_orthonormal hS).norm_eq_one top
  have htop : hS.eigenvalues₀ top ≤ 5 := by
    have he := energy_le_rank (gramSlice T w) (hc w hw)
    have hr : ((gramSlice T w).rank : ℝ) ≤ 5 := by
      exact_mod_cast Matrix.rank_le_width (gramSlice T w)
    rw [slice_energy T w, show (T * Tᵀ) *ᵥ w.ofLp =
      hS.eigenvalues₀ top • w.ofLp from ordered_eigenvector_mulVec hS top,
      dotProduct_smul, dot_self_of_norm_one w hw, smul_eq_mul, mul_one] at he
    exact he.trans hr
  have hterm (i : Fin (Fintype.card κ)) :
      hS.eigenvalues₀ i ≤ 4 + if i = top then 1 else 0 := by
    by_cases hi : i = top
    · subst i
      exact htop.trans (by norm_num)
    · have hpos : (⟨1, by omega⟩ : Fin (Fintype.card κ)) ≤ i := by
        have hz : i.val ≠ 0 := fun h => hi (Fin.ext h)
        change 1 ≤ i.val
        omega
      simpa [hi] using (hS.eigenvalues₀_antitone hpos).trans hsecond
  let e : Fin (Fintype.card κ) ≃ κ := Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    (T * Tᵀ).trace = ∑ i : Fin (Fintype.card κ), hS.eigenvalues₀ i := by
      rw [hS.trace_eq_sum_eigenvalues]
      change (∑ i : κ, hS.eigenvalues i) = _
      simpa only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
        using (e.sum_comp hS.eigenvalues).symm
    _ ≤ ∑ i : Fin (Fintype.card κ), (4 + if i = top then 1 else 0) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul, mul_comm]

end

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The leading covariance eigenvalue of a real five-by-five norm composition
is at most five. -/
theorem top_eigenvalue_le_five (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hC : (G * Gᵀ).IsHermitian)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 0 < Fintype.card κ) :
    hC.eigenvalues₀ ⟨0, hk⟩ ≤ 5 := by
  let i : Fin (Fintype.card κ) := ⟨0, hk⟩
  let w := orderedEigenvector hC i
  have hw : ‖w‖ = 1 := (ordered_eigenvector_orthonormal hC).norm_eq_one i
  have hen := energy_le_rank (gramSlice G w) (slice_contraction G hflat w hw)
  have hrank : ((gramSlice G w).rank : ℝ) ≤ 5 := by
    exact_mod_cast Matrix.rank_le_width (gramSlice G w)
  rw [slice_energy, ordered_eigenvector_mulVec hC i, dotProduct_smul,
    dot_self_of_norm_one w hw, smul_eq_mul, mul_one] at hen
  exact hen.trans hrank

end

section
variable {κ : Type*} [Fintype κ]

/-- Re-express the two inputs in the columns of U and V. -/
private noncomputable def changeInputCoordinates (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (U V : Matrix (Fin 5) (Fin 5) ℝ) : Matrix κ (Fin 5 × Fin 5) ℝ :=
  G * (U ⊗ₖ V)

theorem dot_mulVec_mulVec {n : Type*} [Fintype n] (U : Matrix n n ℝ) (x y : n → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ ((Uᵀ * U) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private theorem productVector_as_vec (x y : Fin 5 → ℝ) :
    productVector x y = (Matrix.vecMulVec y x).vec := by
  ext ⟨i,j⟩
  exact mul_comm (x i) (y j)

theorem kronecker_productVector (U V : Matrix (Fin 5) (Fin 5) ℝ) (x y : Fin 5 → ℝ) :
    (U ⊗ₖ V) *ᵥ productVector x y = productVector (U *ᵥ x) (V *ᵥ y) := by
  simp only [productVector_as_vec, Matrix.kronecker_mulVec_vec, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Independent orthogonal changes of the two input coordinates preserve norm composition. -/
private theorem flat_changeInputCoordinates (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (U V : Matrix.orthogonalGroup (Fin 5) ℝ) (x y : Fin 5 → ℝ) :
    (changeInputCoordinates G U V *ᵥ productVector x y) ⬝ᵥ
      (changeInputCoordinates G U V *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [changeInputCoordinates, ← Matrix.mulVec_mulVec, kronecker_productVector, hflat,
    dot_mulVec_mulVec, dot_mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp U.property,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp V.property, Matrix.one_mulVec, Matrix.one_mulVec]

omit [Fintype κ] in
/-- Independent orthogonal changes of input coordinates preserve the output covariance exactly. -/
private theorem changeInputCoordinates_covariance (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (U V : Matrix.orthogonalGroup (Fin 5) ℝ) :
    changeInputCoordinates G U V * (changeInputCoordinates G U V)ᵀ = G * Gᵀ := by
  rw [changeInputCoordinates, Matrix.transpose_mul, ← Matrix.kroneckerMap_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (U.val ⊗ₖ V.val), ← Matrix.mul_kronecker_mul,
    (Matrix.mem_orthogonalGroup_iff _ _).mp U.property, (Matrix.mem_orthogonalGroup_iff _ _).mp V.property,
    Matrix.one_kronecker_one, Matrix.one_mul]

/-- The slice transforms by the same independent changes of basis on its two inputs. -/
private theorem gramSlice_changeInputCoordinates (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (U V : Matrix (Fin 5) (Fin 5) ℝ) (w : EuclideanSpace ℝ κ) :
    gramSlice (changeInputCoordinates G U V) w = Uᵀ * gramSlice G w * V := by
  have hrow (A : Matrix κ (Fin 5 × Fin 5) ℝ) : ((gramSlice A w)ᵀ).vec = w.ofLp ᵥ* A := rfl
  apply Matrix.transpose_injective
  apply Matrix.vec_inj.mp
  rw [hrow, changeInputCoordinates, ← Matrix.vecMul_vecMul, ← hrow,
    Matrix.vec_vecMul_kronecker, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

end

private theorem real_inner_mulVec_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (x y : EuclideanSpace ℝ n) :
    ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), WithLp.toLp 2 (A *ᵥ y.ofLp)⟫ =
      ⟪x, WithLp.toLp 2 ((Aᵀ * A) *ᵥ y.ofLp)⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm (A *ᵥ y.ofLp), dot_mulVec_mulVec, dotProduct_comm x.ofLp]

/-- A square real matrix admits independent orthogonal bases of the inputs in
which its matrix is diagonal with nonnegative entries. -/
theorem Internal.exists_real_orthogonal_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    ∃ L R : Matrix.orthogonalGroup n ℝ,
      ∃ d : n → ℝ, (∀ i, 0 ≤ d i) ∧ L.valᵀ * A * R.val = Matrix.diagonal d := by
  classical
  have hH : (Aᵀ * A).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      using Matrix.isHermitian_mul_conjTranspose_self Aᵀ
  let d (i : n) := Real.sqrt (hH.eigenvalues i)
  let v := hH.eigenvectorBasis
  have hnonneg (i : n) : 0 ≤ hH.eigenvalues i :=
    Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i
  have hsq (i : n) : d i ^ 2 = hH.eigenvalues i := Real.sq_sqrt (hnonneg i)
  have hd {i : n} (hi : hH.eigenvalues i ≠ 0) : d i ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hnonneg i) (Ne.symm hi))
  let u (i : n) := (d i)⁻¹ • WithLp.toLp 2 (A *ᵥ (v i).ofLp)
  have hinner (i j : n) :
      ⟪WithLp.toLp 2 (A *ᵥ (v i).ofLp), WithLp.toLp 2 (A *ᵥ (v j).ofLp)⟫ =
        hH.eigenvalues j * ⟪v i, v j⟫ := by
    rw [real_inner_mulVec_mulVec, hH.mulVec_eigenvectorBasis]
    exact real_inner_smul_right _ _ _
  have hu : Orthonormal ℝ ({i | hH.eigenvalues i ≠ 0}.domRestrict u) := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [Set.domRestrict, u]
    rw [real_inner_smul_left, real_inner_smul_right, hinner, orthonormal_iff_ite.mp v.orthonormal]
    by_cases hij : i.val = j.val
    · have h : i = j := Subtype.ext hij
      subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, ← hsq i.val]
      field_simp [hd i.property]
    · rw [ite_eq_right hij, ite_eq_right (fun h => hij (congrArg Subtype.val h))]
      simp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ n) (ι := n)
    (by simp [finrank_euclideanSpace]) (v := u)
    (s := {i | hH.eigenvalues i ≠ 0}) hu
  let e := EuclideanSpace.basisFun n ℝ
  let L : Matrix.orthogonalGroup n ℝ :=
    ⟨e.toBasis.toMatrix b, e.toMatrix_orthonormalBasis_mem_orthogonal b⟩
  let R : Matrix.orthogonalGroup n ℝ := hH.eigenvectorUnitary
  have hcols (j : n) : WithLp.toLp 2 (A *ᵥ (v j).ofLp) = d j • b j := by
    by_cases hj : hH.eigenvalues j = 0
    · have hzero := hinner j j
      rw [hj, zero_mul, inner_self_eq_zero] at hzero
      simpa only [d, hj, Real.sqrt_zero, zero_smul] using hzero
    · rw [hb j hj]
      change _ = d j • ((d j)⁻¹ • _)
      rw [smul_smul, mul_inv_cancel₀ (hd hj), one_smul]
  have hAR : A * R.val = L.val * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hc := congrArg (fun z : EuclideanSpace ℝ n => z.ofLp i) (hcols j)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, R, L, e, v,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Module.Basis.toMatrix_apply,
      EuclideanSpace.basisFun_repr, mul_comm] using hc
  refine ⟨L, R, d, fun i => Real.sqrt_nonneg _, ?_⟩
  rw [Matrix.mul_assoc, hAR, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp L.property, Matrix.one_mul]

private theorem alternatingPart_transpose (B : Coeff) :
    (alternatingPart B)ᵀ = -alternatingPart B := by
  ext i j
  simp [alternatingPart_apply]
  ring

/-- A unit transverse direction with skew energy at most two whenever its slice is contractive. -/
theorem Internal.exists_unit_skew_energy_le_two (V : (Fin 4 → ℝ) →ₗ[ℝ] Coeff) :
    ∃ y : Fin 4 → ℝ, y ⬝ᵥ y = 1 ∧
      ((∀ u v : Fin 5 → ℝ, (u ⬝ᵥ (V y *ᵥ v))^2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v)) →
        energy (V y) ≤ 2 + energy (symmetricPart (V y))) := by
  let K := alternatingPart.comp V
  obtain ⟨x, hx, hr⟩ := D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo.exists_nonzero_rank_le_two
    K (fun x => alternatingPart_transpose (V x))
  have hxnonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hpos : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne hxnonneg (fun he => hx (dotProduct_self_eq_zero.mp he.symm))
  let y : Fin 4 → ℝ := (Real.sqrt (x ⬝ᵥ x))⁻¹ • x
  have hy : y ⬝ᵥ y = 1 := by
    dsimp [y]
    rw [smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hKrank : (K y).rank ≤ 2 := by
    change (K ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x)).rank ≤ 2
    rw [map_smul, smul_eq_diagonal_mul]
    exact (Matrix.rank_mul_le_right _ _).trans hr
  refine ⟨y, hy, fun hpair => ?_⟩
  have hK : energy (K y) ≤ 2 :=
    (energy_le_rank _ (skew_contraction_from_bilinear _ hpair)).trans
      (by exact_mod_cast hKrank)
  have hsum := energy_split (V y)
  change energy (V y) = energy (symmetricPart (V y)) + energy (K y) at hsum
  linarith only [hsum, hK]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- An orthogonal input alignment that puts a zero singular value in the last slot. -/
private theorem exists_singular_slice_alignment (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (w : EuclideanSpace ℝ κ) (hsing : (gramSlice G w).det = 0) :
    ∃ H : Matrix κ (Fin 5 × Fin 5) ℝ, ∃ d : Fin 5 → ℝ,
      H * Hᵀ = G * Gᵀ ∧
      (∀ x y, (H *ᵥ productVector x y) ⬝ᵥ (H *ᵥ productVector x y) =
        (x ⬝ᵥ x) * (y ⬝ᵥ y)) ∧
      gramSlice H w = diagonal d ∧ (∀ i, 0 ≤ d i) ∧ d (Fin.last 4) = 0 := by
  obtain ⟨U, V, d, hd, hdiag⟩ := Internal.exists_real_orthogonal_diagonalization (gramSlice G w)
  have hprod : ∏ i, d i = 0 := by
    rw [← Matrix.det_diagonal, ← hdiag, Matrix.det_mul, Matrix.det_mul, hsing, mul_zero, zero_mul]
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  let σ := Equiv.swap (Fin.last 4) i
  let P : Matrix.orthogonalGroup (Fin 5) ℝ :=
    ⟨σ⁻¹.permMatrix ℝ, (Matrix.mem_orthogonalGroup_iff _ _).mpr (by
      rw [Matrix.transpose_permMatrix, inv_inv, ← Matrix.permMatrix_mul, mul_inv_cancel,
        Matrix.permMatrix_one])⟩
  let X := changeInputCoordinates G U V
  have hX : gramSlice X w = diagonal d :=
    (gramSlice_changeInputCoordinates G U V w).trans hdiag
  refine ⟨changeInputCoordinates X P P, d ∘ σ,
    (changeInputCoordinates_covariance X P P).trans (changeInputCoordinates_covariance G U V),
    flat_changeInputCoordinates X (flat_changeInputCoordinates G hflat U V) P P,
    ?_, fun j => hd (σ j), ?_⟩
  · rw [gramSlice_changeInputCoordinates, hX]
    change (σ⁻¹.permMatrix ℝ)ᵀ * diagonal d * σ⁻¹.permMatrix ℝ = _
    rw [Matrix.transpose_permMatrix, inv_inv]
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
    simpa only [inv_inv, Equiv.Perm.inv_def, Equiv.symm_symm, Function.comp_id, Function.id_comp]
      using (Matrix.submatrix_diagonal_equiv d σ)
  · simpa [σ] using hi

omit [DecidableEq κ] in
/-- Choose a unit low-rank alternating slice in a span generated by four
orthonormal output directions. -/
private theorem exists_rank_two_skew_mate (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (v : Fin 4 → EuclideanSpace ℝ κ) (hv : Orthonormal ℝ v) :
    ∃ y : EuclideanSpace ℝ κ, ‖y‖ = 1 ∧ y ∈ Submodule.span ℝ (Set.range v) ∧
      (alternatingPart (gramSlice G y)).rank ≤ 2 := by
  let expand : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ := Fintype.linearCombination ℝ v
  have hexpand : Function.Injective expand :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hv.linearIndependent
  let A := alternatingPart.comp ((gramSlice G).comp expand)
  obtain ⟨c, hc, hcrank⟩ :=
    D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo.exists_nonzero_rank_le_two A
      (fun c => alternatingPart_transpose (gramSlice G (expand c)))
  let z := expand c
  have hz : z ≠ 0 := by
    intro h
    exact hc (hexpand (by simpa only [map_zero] using h))
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let y := NormedSpace.normalize z
  refine ⟨y, NormedSpace.norm_normalize hz, ?_, ?_⟩
  · change ‖z‖⁻¹ • z ∈ _
    apply Submodule.smul_mem
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    exact ⟨c, (Fintype.linearCombination_apply ℝ v c).symm⟩
  · have hscale : alternatingPart (gramSlice G y) = ‖z‖⁻¹ • A c := by
      change alternatingPart (gramSlice G (‖z‖⁻¹ • expand c)) = _
      rw [map_smul, map_smul]
      rfl
    rw [hscale, Matrix.rank_smul_of_mem_nonZeroDivisors (A c)
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hn))]
    exact hcrank

private theorem exists_singular_plane_skew_mate (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (C : Matrix κ κ ℝ) (hC : C.IsHermitian) (hk : 5 ≤ Fintype.card κ)
    (w : EuclideanSpace ℝ κ) (hwn : ‖w‖ = 1)
    (hw : w ∈ Submodule.span ℝ (Set.range
      (orderedEigenvector hC ∘ (Fin.castLE hk : Fin 5 → Fin (Fintype.card κ))))) :
    ∃ y : EuclideanSpace ℝ κ, ‖y‖ = 1 ∧ ⟪w, y⟫ = 0 ∧
      (alternatingPart (gramSlice G y)).rank ≤ 2 ∧
      hC.eigenvalues₀ ⟨4, by omega⟩ ≤ y.ofLp ⬝ᵥ (C *ᵥ y.ofLp) := by
  let v := orderedEigenvector hC ∘ (Fin.castLE hk : Fin 5 → Fin (Fintype.card κ))
  let E := Submodule.span ℝ (Set.range v)
  let W := (ℝ ∙ w)ᗮ ⊓ E
  have hv := (ordered_eigenvector_orthonormal hC).comp _ (Fin.castLE_injective hk)
  have hE : Module.finrank ℝ E = 5 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hv.linearIndependent
  have hle : (ℝ ∙ w) ≤ E := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact hw
  have hd := Submodule.finrank_add_inf_finrank_orthogonal hle
  change Module.finrank ℝ (ℝ ∙ w) + Module.finrank ℝ W = Module.finrank ℝ E at hd
  have hline : Module.finrank ℝ (ℝ ∙ w) = 1 :=
    finrank_span_singleton (by intro hz; rw [hz, norm_zero] at hwn; norm_num at hwn)
  have hW : 4 ≤ Module.finrank ℝ W := by omega
  let b (i : Fin 4) := stdOrthonormalBasis ℝ W (Fin.castLE hW i)
  let z (i : Fin 4) : EuclideanSpace ℝ κ := b i
  have hz : Orthonormal ℝ z := by
    have hb : Orthonormal ℝ b := (stdOrthonormalBasis ℝ W).orthonormal.comp _
      (Fin.castLE_injective hW)
    exact (orthonormal_iff_ite.mpr fun i j => (orthonormal_iff_ite.mp hb) i j)
  obtain ⟨y, hy, hspan, hrank⟩ := exists_rank_two_skew_mate G z hz
  have hyW : y ∈ W := (Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact (b i).property)) hspan
  have hyE : y ∈ E := hyW.2
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hyE
  refine ⟨y, hy, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hyW.1, hrank, ?_⟩
  exact rayleigh_of_eigenfamily C v hv _ r
    (fun i => ordered_eigenvector_mulVec hC (Fin.castLE hk i))
    y hr.symm hy _ (fun i => hC.eigenvalues₀_antitone (by
      change i.val ≤ 4
      omega))

/-- Align a singular slice in the leading plane and choose an orthogonal direction
whose symmetric energy controls the fifth eigenvalue. The witnesses share the
same coordinates and covariance. -/
theorem Internal.exists_aligned_fifth_border_data (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hC : (G * Gᵀ).IsHermitian) (hk : 5 ≤ Fintype.card κ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    ∃ (H : Matrix κ (Fin 5 × Fin 5) ℝ) (u v y : EuclideanSpace ℝ κ)
      (α β : ℝ) (d : Fin 5 → ℝ),
      let w := α • u + β • v
      (∀ x z, (H *ᵥ productVector x z) ⬝ᵥ (H *ᵥ productVector x z) =
        (x ⬝ᵥ x) * (z ⬝ᵥ z)) ∧
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      (H * Hᵀ).toEuclideanLin u = hC.eigenvalues₀ ⟨0, by omega⟩ • u ∧
      (H * Hᵀ).toEuclideanLin v = hC.eigenvalues₀ ⟨1, by omega⟩ • v ∧
      ‖w‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪w, y⟫ = 0 ∧
      gramSlice H w = diagonal d ∧ (∀ j, 0 ≤ d j) ∧ d (Fin.last 4) = 0 ∧
      hC.eigenvalues₀ ⟨4, by omega⟩ ≤ 2 + energy (symmetricPart (gramSlice H y)) := by
  let l (i : Fin 5) := hC.eigenvalues₀ (Fin.castLE hk i)
  let u := orderedEigenvector hC (Fin.castLE hk (0 : Fin 5))
  let v := orderedEigenvector hC (Fin.castLE hk (1 : Fin 5))
  have hvectors := ordered_eigenvector_orthonormal hC
  have hu : ‖u‖ = 1 := hvectors.norm_eq_one _
  have hv : ‖v‖ = 1 := hvectors.norm_eq_one _
  have huv : ⟪u, v⟫ = 0 := hvectors.inner_eq_zero (by
    intro he
    have he' := congrArg Fin.val he
    change 0 = 1 at he'
    omega)
  obtain ⟨α, β, hw, hsing⟩ := singular_unit_in_orthonormal_plane
    (by decide : Odd (Fintype.card (Fin 5))) (gramSlice G) u v hu hv huv
  let w := α • u + β • v
  obtain ⟨H, d, hsame, hHflat, hD, hnonneg, hd⟩ :=
    exists_singular_slice_alignment G hflat w hsing
  have hwspan : w ∈ Submodule.span ℝ (Set.range
      (orderedEigenvector hC ∘ (Fin.castLE hk : Fin 5 → Fin (Fintype.card κ)))) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ α (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ β (Submodule.subset_span ⟨1, rfl⟩))
  obtain ⟨y, hy, hwy, hrank, hRayleigh⟩ :=
    exists_singular_plane_skew_mate H (G * Gᵀ) hC hk w hw hwspan
  have hHu : (H * Hᵀ).toEuclideanLin u = l 0 • u := by
    rw [hsame]
    apply WithLp.ofLp_injective
    exact ordered_eigenvector_mulVec hC _
  have hHv : (H * Hᵀ).toEuclideanLin v = l 1 • v := by
    rw [hsame]
    apply WithLp.ofLp_injective
    exact ordered_eigenvector_mulVec hC _
  have hK := energy_le_rank (alternatingPart (gramSlice H y))
    (skew_contraction_from_bilinear _ (squared_slice_pairing H hHflat y hy))
  have hK₂ : energy (alternatingPart (gramSlice H y)) ≤ 2 :=
    hK.trans (by exact_mod_cast hrank)
  have henergy : energy (gramSlice H y) = y.ofLp ⬝ᵥ ((G * Gᵀ) *ᵥ y.ofLp) := by
    rw [slice_energy, hsame]
  rw [← henergy, energy_split] at hRayleigh
  exact ⟨H, u, v, y, α, β, d, hHflat, hu, hv, huv, hHu, hHv, hw, hy, hwy, hD, hnonneg,
    hd, by linarith only [hRayleigh, hK₂]⟩

/-- The fifth covariance eigenvalue is bounded by the leading eigenvalue
for any real five-by-five norm composition with at least five output coordinates. -/
theorem fifth_eigenvalue_squared_trace_bound (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hC : (G * Gᵀ).IsHermitian) (hk : 5 ≤ Fintype.card κ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (ha : 4 ≤ hC.eigenvalues₀ ⟨0, by omega⟩) :
    hC.eigenvalues₀ ⟨4, by omega⟩ ≤
      7 - (4 + Real.sqrt (hC.eigenvalues₀ ⟨0, by omega⟩ - 4)) ^ 2 / 5 := by
  obtain ⟨U, V, d, hd, hdiag⟩ :=
    Internal.exists_real_orthogonal_diagonalization (gramSlice G (orderedEigenvector hC ⟨0, by omega⟩))
  let H := changeInputCoordinates G U V
  have hsame : H * Hᵀ = G * Gᵀ := changeInputCoordinates_covariance G U V
  have haligned : gramSlice H (orderedEigenvector hC ⟨0, by omega⟩) = diagonal d :=
    (gramSlice_changeInputCoordinates G U V _).trans hdiag
  let v := orderedEigenvector hC ∘ middleIndex hk
  have hv : Orthonormal ℝ v := (ordered_eigenvector_orthonormal hC).comp _
    ((Fin.castLE_injective hk).comp (Fin.succ_injective 4))
  obtain ⟨y, hy, hspan, hrank⟩ := exists_rank_two_skew_mate H v hv
  exact fifth_eigenvalue_bound_of_aligned_skew_direction H (G * Gᵀ) hC hsame hk
    (flat_changeInputCoordinates G hflat U V) d hd haligned ha y hy hspan hrank

theorem fifth_eigenvalue_bound (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hC : (G * Gᵀ).IsHermitian) (hk : 5 ≤ Fintype.card κ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x)*(y ⬝ᵥ y))
    (ha : 4 ≤ hC.eigenvalues₀ ⟨0, by omega⟩) :
    hC.eigenvalues₀ ⟨4, by omega⟩ ≤ 4 - 2 * Real.sqrt (hC.eigenvalues₀ ⟨0, by omega⟩ - 4) := by
  have h := fifth_eigenvalue_squared_trace_bound G hC hk hflat ha
  nlinarith only [h, sq_nonneg (1 - Real.sqrt (hC.eigenvalues₀ ⟨0, by omega⟩ - 4))]

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
