/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveIsotropicSlice
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: A singular reference and an isotropic transverse plane in a real matrix pencil. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation
import D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveIsotropicSlice

section

set_option autoImplicit false

open Matrix
open scoped BigOperators RealInnerProductSpace

open RealFlatRectangularOddPrefix.Internal (slice_trace)
open RealFiveByFiveLeadingSpectrum (singular_unit_in_orthonormal_plane)
open RealFiveByFiveLeadingSpectrum.Internal (contraction_of_squared_pairing energy
  energy_eq_trace exists_real_orthogonal_diagonalization gramSlice rectangularGramSlice)
open D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
  (trace_le_rank_of_complement_posSemidef)

private abbrev E5 := EuclideanSpace ℝ (Fin 5)

theorem exists_rank_four_first_two_reference
    (G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ) (l : Fin 5 → ℝ)
    (hG : G * Gᵀ = diagonal l)
    (horder : l 1 ≤ l 0) (hlower : (63 : ℝ) / 16 ≤ l 1)
    (hcap : ∀ z : E5, ‖z‖ = 1 → ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (gramSlice G z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let w := EuclideanSpace.basisFun (Fin 5) ℝ
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      let z := a • w 0 + b • w 1
      let M := gramSlice G z
      ‖z‖ = 1 ∧ energy M = l 0 * a ^ 2 + l 1 * b ^ 2 ∧
      l 1 ≤ energy M ∧ energy M ≤ 4 ∧ M.det = 0 ∧ M.rank = 4 ∧
      ∃ L R : orthogonalGroup (Fin 5) ℝ, ∃ d : Fin 5 → ℝ, ∃ j : Fin 5,
        L.valᵀ * M * R.val = diagonal d ∧
        (∀ i, 0 ≤ d i) ∧ d j = 0 ∧ (∀ i ≠ j, 0 < d i) := by
  classical
  let w := EuclideanSpace.basisFun (Fin 5) ℝ
  have hw := w.orthonormal
  have hortho : ⟪w 0, w 1⟫ = 0 := hw.inner_eq_zero (by decide)
  obtain ⟨a, b, hunit, hdet⟩ := singular_unit_in_orthonormal_plane
    (by decide : Odd (Fintype.card (Fin 5))) (gramSlice G)
    (w 0) (w 1) (hw.norm_eq_one 0) (hw.norm_eq_one 1) hortho
  let z : E5 := a • w 0 + b • w 1
  let M := gramSlice G z
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hn : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
      simp [z, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hortho,
        norm_smul, hw.norm_eq_one, Real.norm_eq_abs, sq_abs]
    rwa [hunit, one_pow, eq_comm] at hn
  have henergy : energy M = l 0 * a ^ 2 + l 1 * b ^ 2 := by
    rw [energy_eq_trace]
    change ((rectangularGramSlice G z)ᵀ * rectangularGramSlice G z).trace = _
    rw [slice_trace, hG]
    have hz (i : Fin 5) : z.ofLp i = a * (if i = 0 then 1 else 0) +
        b * (if i = 1 then 1 else 0) := by
      change (a • w 0 + b • w 1) i = _
      simp [w, EuclideanSpace.basisFun_apply]
    unfold dotProduct
    simp only [mulVec_diagonal, hz, Fin.sum_univ_succ]
    norm_num
    ring
  have hweighted : l 1 ≤ energy M := by
    rw [henergy]
    calc
      l 1 = l 1 * a ^ 2 + l 1 * b ^ 2 := by
        rw [← mul_add, hab, mul_one]
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right horder (sq_nonneg a)) _
  have henergyRank : energy M ≤ (M.rank : ℝ) := by
    rw [energy_eq_trace, ← Matrix.rank_transpose_mul_self M]
    exact trace_le_rank_of_complement_posSemidef _
      (contraction_of_squared_pairing M (hcap z hunit))
  have hrankLower : 4 ≤ M.rank := by
    by_contra! h
    have h3 : (M.rank : ℝ) ≤ 3 := by exact_mod_cast (show M.rank ≤ 3 by omega)
    linarith
  obtain ⟨L, R, d, hd0, hdiag⟩ := exists_real_orthogonal_diagonalization M
  have hdiagDet : (diagonal d).det = 0 := by
    rw [← hdiag, det_mul, det_mul, hdet, mul_zero, zero_mul]
  rw [det_diagonal] at hdiagDet
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hdiagDet
  have hrankDiag : (diagonal d).rank = M.rank := by
    have hL : IsUnit L.valᵀ := ⟨⟨L.valᵀ, L.val,
      (mem_orthogonalGroup_iff' _ _).mp L.property,
      (mem_orthogonalGroup_iff _ _).mp L.property⟩, rfl⟩
    have hR : IsUnit R.val := ⟨⟨R.val, R.valᵀ,
      (mem_orthogonalGroup_iff _ _).mp R.property,
      (mem_orthogonalGroup_iff' _ _).mp R.property⟩, rfl⟩
    rw [← hdiag, rank_mul_eq_left_of_isUnit_det R.val _
      (R.val.isUnit_iff_isUnit_det.mp hR), rank_mul_eq_right_of_isUnit_det L.valᵀ _
      (L.valᵀ.isUnit_iff_isUnit_det.mp hL)]
  let support := Finset.univ.filter (fun i => d i ≠ 0)
  have hcard : support.card = M.rank := by
    rw [← hrankDiag, rank_diagonal, Fintype.card_subtype]
  have hsub : support ⊆ Finset.univ.erase j := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact (Finset.mem_filter.mp hi).2 hj
  have hfour : (Finset.univ.erase j).card = 4 := by simp
  have hrank : M.rank = 4 := by
    have h := Finset.card_le_card hsub
    omega
  have hsupp : support = Finset.univ.erase j :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hupper : energy M ≤ 4 := by simpa [hrank] using henergyRank
  refine ⟨a, b, hab, hunit, henergy, hweighted, hupper, hdet, hrank,
    L, R, d, j, hdiag, hd0, hj, ?_⟩
  intro i hij
  have hi : i ∈ support := by rw [hsupp]; exact Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  exact lt_of_le_of_ne (hd0 i) (Ne.symm (Finset.mem_filter.mp hi).2)


end

section

set_option autoImplicit false

open scoped InnerProductSpace Matrix

namespace TransverseCoefficientPlane

abbrev Coefficients := EuclideanSpace ℝ (Fin 4)

/-- In the first four coefficient directions, two real linear constraints
leave room for a two-dimensional plane. -/
theorem exists_plane (a : Coefficients) (corner : Coefficients →ₗ[ℝ] ℝ) :
    ∃ P : Submodule ℝ Coefficients, Module.finrank ℝ P = 2 ∧
      ∀ z ∈ P, ⟪a, z⟫_ℝ = 0 ∧ corner z = 0 := by
  let F := (innerSL ℝ a).toLinearMap.prod corner
  have hrank : Module.finrank ℝ F.range ≤ 2 := by
    simpa [Module.finrank_prod, CommSemiring.finrank_self] using F.range.finrank_le
  have hnullity := F.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at hnullity
  have hdim : 2 ≤ Module.finrank ℝ F.ker := by omega
  obtain ⟨basisVectors, hIndependent⟩ := exists_linearIndependent_of_le_finrank hdim
  let S := Submodule.span ℝ (Set.range basisVectors)
  refine ⟨S.map F.ker.subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hIndependent, Fintype.card_fin]
  · intro z hz
    have hzKer : z ∈ F.ker := by
      obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hz
      exact x.property
    have hzero := LinearMap.mem_ker.mp hzKer
    exact ⟨congrArg Prod.fst hzero, congrArg Prod.snd hzero⟩


-- Specialize the functional to the aligned pencil's last matrix entry.
example (a : Coefficients)
    (A : (Fin 5 → ℝ) →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ) :
    ∃ P : Submodule ℝ Coefficients, Module.finrank ℝ P = 2 ∧
      ∀ z ∈ P, (Fin.snoc (fun i => z i) 0) ⬝ᵥ (Fin.snoc (fun i => a i) 0) = 0 ∧
        A (Fin.snoc (fun i => z i) 0) (Fin.last 4) (Fin.last 4) = 0 := by
  let pad : Coefficients →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun z => Fin.snoc (fun i => z i) 0
      map_add' := fun x y => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Pi.add_apply, Fin.snoc_last, add_zero]
        · simp
      map_smul' := fun c x => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Pi.smul_apply, Fin.snoc_last, smul_zero]
        · simp }
  let corner := (Matrix.entryLinearMap ℝ ℝ (Fin.last 4) (Fin.last 4)).comp (A.comp pad)
  obtain ⟨P, hP, h⟩ := exists_plane a corner
  refine ⟨P, hP, fun z hz => ⟨?_, (h z hz).2⟩⟩
  have hperp := (h z hz).1
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hperp
  rw [dotProduct, Fin.sum_univ_castSucc]
  simpa only [Fin.snoc_last, Fin.snoc_castSucc, mul_zero, add_zero] using hperp

end TransverseCoefficientPlane

end

section

set_option autoImplicit false

open scoped Matrix InnerProductSpace
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation.Internal (borderContraction)

namespace OddIsotropicPlane


/-- A two-plane of linear retained blocks and borders contains a unit direction
where the signed complementary-minor contraction vanishes. -/
private theorem exists_unit_border_pfaffian_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Submodule ℝ E) (hP : Module.finrank ℝ P = 2)
    (K : Fin 4 → Fin 4 → E →L[ℝ] ℝ) (b c : Fin 4 → E →L[ℝ] ℝ) :
    ∃ z ∈ P, ‖z‖ = 1 ∧ borderContraction (fun i j => K i j z) (fun i => b i z) (fun i => c i z) = 0 := by
  let f (z : P) := borderContraction (fun i j => K i j z) (fun i => b i z) (fun i => c i z)
  have hrank : 1 < Module.rank ℝ P := by
    rw [← Module.finrank_eq_rank, hP]
    norm_num
  have hcont : Continuous f := by
    dsimp only [f, borderContraction]
    fun_prop
  have hodd (z : P) : f (-z) = -f z := by
    simp only [f, borderContraction, Submodule.coe_neg, map_neg]
    ring
  have hs := isConnected_sphere hrank (0 : P) (r := 1) zero_le_one
  obtain ⟨x, hx⟩ := hs.nonempty
  have hneg : -x ∈ Metric.sphere (0 : P) 1 := by simpa using hx
  have hzero : ∃ z ∈ Metric.sphere (0 : P) 1, f z = 0 := by
    rcases le_total (f x) 0 with h | h
    · exact hs.isPreconnected.intermediate_value hx hneg hcont.continuousOn
        ⟨h, (hodd x).symm ▸ neg_nonneg.mpr h⟩
    · exact hs.isPreconnected.intermediate_value hneg hx hcont.continuousOn
        ⟨(hodd x).symm ▸ neg_nonpos.mpr h, h⟩
  obtain ⟨z, hz, hzero⟩ := hzero
  have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  exact ⟨z, z.property, hnorm, hzero⟩


private abbrev V4 := Fin 4 → ℝ
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev E4 := EuclideanSpace ℝ (Fin 4)

-- This determinant realization follows R183's PointwiseHodge.lean.
private def columns (u v b c : V4) : M4 :=
  fun i j => ![u, v, b, c] j i

private def wedge (u v : V4) : M4 :=
  fun i j => u i * v j - v i * u j

private theorem phi_wedge (u v b c : V4) :
    borderContraction (wedge u v) b c = (columns u v b c).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
    Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [columns, wedge, borderContraction, Fin.succAbove, Fin.castSucc, Fin.succ]
  ring

private theorem columns_mul (Q : M4) (u v b c : V4) :
    columns (Q *ᵥ u) (Q *ᵥ v) (Q *ᵥ b) (Q *ᵥ c) = Q * columns u v b c := by
  ext i j
  fin_cases j <;> rfl

private theorem congruence_wedge (Q : M4) (u v : V4) :
    Q * wedge u v * Qᵀ = wedge (Q *ᵥ u) (Q *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, wedge]
  ring

private theorem phi_congr_wedge (Q : M4) (u v b c : V4) :
    borderContraction (Q * wedge u v * Qᵀ) (Q *ᵥ b) (Q *ᵥ c) =
      Q.det * borderContraction (wedge u v) b c := by
  rw [congruence_wedge, phi_wedge, phi_wedge, columns_mul, Matrix.det_mul]

private theorem phi_add (K L : M4) (b c : V4) :
    borderContraction (K + L) b c = borderContraction K b c + borderContraction L b c := by
  simp only [borderContraction, Matrix.add_apply]
  ring

private theorem skew_decomp (K : M4) (hK : Kᵀ = -K) :
    K =
      wedge ![1, 0, 0, 0] ![0, K 0 1, K 0 2, K 0 3] +
      wedge ![0, 1, 0, 0] ![0, 0, K 1 2, K 1 3] +
      wedge ![0, 0, 1, 0] ![0, 0, 0, K 2 3] := by
  have hs (i j : Fin 4) : K j i = -K i j := congrFun (congrFun hK i) j
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [wedge, Matrix.add_apply] <;>
    first | linarith only [hs 0 0] | linarith only [hs 1 1] |
      linarith only [hs 2 2] | linarith only [hs 3 3] |
      exact hs _ _

/-- The canonical six-minor contraction obeys signed determinant covariance. -/
private theorem phi_congr (K Q : M4) (b c : V4) (hK : Kᵀ = -K) :
    borderContraction (Q * K * Qᵀ) (Q *ᵥ b) (Q *ᵥ c) = Q.det * borderContraction K b c := by
  rw [skew_decomp K hK]
  simp only [Matrix.add_mul, phi_add, phi_congr_wedge, mul_add]

def skewApply (K : M4) : E4 →ₗ[ℝ] E4 where
  toFun x := WithLp.toLp 2 (K *ᵥ WithLp.ofLp x)
  map_add' x y := by
    change WithLp.toLp 2 (K *ᵥ (WithLp.ofLp x + WithLp.ofLp y)) = _
    rw [Matrix.mulVec_add]
    rfl
  map_smul' r x := by
    change WithLp.toLp 2 (K *ᵥ (r • WithLp.ofLp x)) = _
    rw [Matrix.mulVec_smul]
    rfl

private theorem inner_skewApply (K : M4) (x y : E4) :
    ⟪x, skewApply K y⟫_ℝ = WithLp.ofLp x ⬝ᵥ (K *ᵥ WithLp.ofLp y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [skewApply, dotProduct_comm]

def borderSpan (b c : E4) : Submodule ℝ E4 :=
  Submodule.span ℝ (Set.range ![b, c])

private theorem mem_borderOrthogonal {b c x : E4} (hx : x ∈ (borderSpan b c)ᗮ) :
    ⟪x, b⟫_ℝ = 0 ∧ ⟪x, c⟫_ℝ = 0 := by
  constructor
  · exact ((borderSpan b c).mem_orthogonal' x).mp hx b (Submodule.subset_span ⟨0, rfl⟩)
  · exact ((borderSpan b c).mem_orthogonal' x).mp hx c (Submodule.subset_span ⟨1, rfl⟩)

private theorem dot_mul (Q : M4) (x : E4) (i : Fin 4) :
    (Q *ᵥ WithLp.ofLp x) i = ⟪WithLp.toLp 2 (Q i), x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mulVec, dotProduct_comm]

private theorem congr_entry (K Q : M4) (i j : Fin 4) :
    (Q * K * Qᵀ) i j =
      ⟪WithLp.toLp 2 (Q i), skewApply K (WithLp.toLp 2 (Q j))⟫_ℝ := by
  rw [inner_skewApply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

private theorem gram_det_ne_zero (b c : E4) (hbc : LinearIndependent ℝ ![b, c]) :
    ⟪b, b⟫_ℝ * ⟪c, c⟫_ℝ - ⟪b, c⟫_ℝ * ⟪c, b⟫_ℝ ≠ 0 := by
  intro hdet
  have hsym : ⟪c, b⟫_ℝ = ⟪b, c⟫_ℝ := real_inner_comm _ _
  let w := ⟪b, b⟫_ℝ • c - ⟪b, c⟫_ℝ • b
  have hw : ⟪w, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hsym] at *
    linear_combination ⟪b, b⟫_ℝ * hdet
  have hw' : w = 0 := inner_self_eq_zero.mp hw
  have hb : ⟪b, b⟫_ℝ ≠ 0 := fun h => hbc.ne_zero 0 (inner_self_eq_zero.mp h)
  have h := (Fintype.linearIndependent_iff.mp hbc) ![-⟪b, c⟫_ℝ, ⟪b, b⟫_ℝ] (by
    simpa [Fin.sum_univ_two, w, sub_eq_neg_add] using hw')
  exact hb (by simpa using h 1)

/-- For independent borders, the entire common orthogonal complement is isotropic. -/
private theorem independent_isotropic (K : M4) (b c : E4) (hK : Kᵀ = -K)
    (hbc : LinearIndependent ℝ ![b, c]) (hphi : borderContraction K (WithLp.ofLp b) (WithLp.ofLp c) = 0)
    (x y : E4) (hx : x ∈ (borderSpan b c)ᗮ) (hy : y ∈ (borderSpan b c)ᗮ) :
    ⟪x, skewApply K y⟫_ℝ = 0 := by
  let Q : M4 := ![WithLp.ofLp x, WithLp.ofLp y, WithLp.ofLp b, WithLp.ofLp c]
  have hb : Q *ᵥ WithLp.ofLp b = ![0, 0, ⟪b, b⟫_ℝ, ⟪c, b⟫_ℝ] := by
    ext i
    fin_cases i <;> rw [dot_mul] <;>
      simp [Q, (mem_borderOrthogonal hx).1, (mem_borderOrthogonal hy).1]
  have hc : Q *ᵥ WithLp.ofLp c = ![0, 0, ⟪b, c⟫_ℝ, ⟪c, c⟫_ℝ] := by
    ext i
    fin_cases i <;> rw [dot_mul] <;>
      simp [Q, (mem_borderOrthogonal hx).2, (mem_borderOrthogonal hy).2]
  have h := phi_congr K Q (WithLp.ofLp b) (WithLp.ofLp c) hK
  rw [hphi, hb, hc, mul_zero] at h
  simp only [borderContraction, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, zero_mul, mul_zero, sub_zero, add_zero] at h
  rw [congr_entry] at h
  have hdet := gram_det_ne_zero b c hbc
  rw [mul_comm ⟪b, c⟫_ℝ ⟪c, b⟫_ℝ] at hdet
  exact (mul_eq_zero.mp h).resolve_right hdet

private theorem skew_inner (K : M4) (hK : Kᵀ = -K) (x y : E4) :
    ⟪x, skewApply K y⟫_ℝ = -⟪y, skewApply K x⟫_ℝ := by
  simp only [inner_skewApply]
  have h := Matrix.dotProduct_transpose_mulVec K (WithLp.ofLp y) (WithLp.ofLp x)
  rw [hK, Matrix.neg_mulVec, dotProduct_neg] at h
  linarith only [h]

private theorem diagonal_zero (K : M4) (hK : Kᵀ = -K) (x : E4) :
    ⟪x, skewApply K x⟫_ℝ = 0 := by
  linarith only [skew_inner K hK x x]

private theorem pair_finrank_le (x y : E4) :
    Module.finrank ℝ (borderSpan x y) ≤ 2 := by
  have h := finrank_range_le_card (R := ℝ) ![x, y]
  rw [Fintype.card_fin] at h
  exact h

/-- With dependent borders a two-plane is still available for every skew matrix. -/
private theorem dependent_exists_isotropic (K : M4) (b c : E4) (hK : Kᵀ = -K)
    (hbc : ¬ LinearIndependent ℝ ![b, c]) :
    ∃ V : Submodule ℝ E4, Module.finrank ℝ V = 2 ∧ V ≤ (borderSpan b c)ᗮ ∧
      ∀ x ∈ V, ∀ y ∈ V, ⟪x, skewApply K y⟫_ℝ = 0 := by
  let U := (borderSpan b c)ᗮ
  have hle := pair_finrank_le b c
  have hne : Module.finrank ℝ (borderSpan b c) ≠ 2 := by
    intro heq
    apply hbc
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_fin]
    exact heq.symm
  have hsum := (borderSpan b c).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  have hrank : 3 ≤ Module.finrank ℝ U := by dsimp [U]; omega
  have hpos : 0 < Module.finrank ℝ U := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let T := borderSpan (x : E4) (skewApply K x)
  have hT : Module.finrank ℝ T ≤ 2 := pair_finrank_le _ _
  have hTsum := T.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hTsum
  have hDsum := U.finrank_sup_add_finrank_inf_eq Tᗮ
  have hsup : Module.finrank ℝ (U ⊔ Tᗮ : Submodule ℝ E4) ≤ 4 := by
    simpa only [finrank_euclideanSpace_fin] using (Submodule.finrank_le (U ⊔ Tᗮ))
  have hDpos : 0 < Module.finrank ℝ (U ⊓ Tᗮ : Submodule ℝ E4) := by omega
  obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hDpos
  have hxne : (x : E4) ≠ 0 := fun h => hx (Subtype.ext h)
  have hyne : (y : E4) ≠ 0 := fun h => hy (Subtype.ext h)
  have hyU : (y : E4) ∈ U := y.property.1
  have hyT : (y : E4) ∈ Tᗮ := y.property.2
  have horth := mem_borderOrthogonal hyT
  have hxy : ⟪(x : E4), (y : E4)⟫_ℝ = 0 := (real_inner_comm _ _).trans horth.1
  have hKxy : ⟪(x : E4), skewApply K y⟫_ℝ = 0 := by
    rw [skew_inner K hK, horth.2, neg_zero]
  have hKyx : ⟪(y : E4), skewApply K x⟫_ℝ = 0 := horth.2
  have hli : LinearIndependent ℝ ![(x : E4), (y : E4)] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hxy
      · exact horth.1
      · exact (hij rfl).elim
  refine ⟨borderSpan x y, ?_, ?_, ?_⟩
  · have h := finrank_span_eq_card hli
    rw [Fintype.card_fin] at h
    exact h
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact x.property
    · exact hyU
  · intro u hu v hv
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
    simp [Fin.sum_univ_two, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, diagonal_zero K hK, hKxy, hKyx]

private theorem exists_isotropic_of_phi_zero (K : M4) (b c : E4) (hK : Kᵀ = -K)
    (hphi : borderContraction K (WithLp.ofLp b) (WithLp.ofLp c) = 0) :
    ∃ V : Submodule ℝ E4, Module.finrank ℝ V = 2 ∧ V ≤ (borderSpan b c)ᗮ ∧
      ∀ x ∈ V, ∀ y ∈ V, ⟪x, skewApply K y⟫_ℝ = 0 := by
  by_cases hbc : LinearIndependent ℝ ![b, c]
  · refine ⟨(borderSpan b c)ᗮ, ?_, le_rfl, fun x hx y hy => ?_⟩
    · have hdim : Module.finrank ℝ (borderSpan b c) = 2 := by
        have h := finrank_span_eq_card hbc
        rw [Fintype.card_fin] at h
        exact h
      exact Submodule.finrank_add_finrank_orthogonal' (by
        rw [hdim, finrank_euclideanSpace_fin])
    · exact independent_isotropic K b c hK hbc hphi x y hx hy
  · exact dependent_exists_isotropic K b c hK hbc

/-- The R182 unit zero gives a physical two-plane in the common border
orthogonal complement on which the skew form vanishes. -/
theorem exists_unit_isotropic_plane
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Submodule ℝ E) (hP : Module.finrank ℝ P = 2)
    (K : Fin 4 → Fin 4 → E →L[ℝ] ℝ) (b c : Fin 4 → E →L[ℝ] ℝ)
    (hK : ∀ z ∈ P, (fun i j => K i j z : M4)ᵀ = -(fun i j => K i j z : M4)) :
    ∃ z ∈ P, ‖z‖ = 1 ∧ borderContraction (fun i j => K i j z) (fun i => b i z) (fun i => c i z) = 0 ∧
      ∃ V : Submodule ℝ E4, Module.finrank ℝ V = 2 ∧
      V ≤ (borderSpan (WithLp.toLp 2 (fun i => b i z)) (WithLp.toLp 2 (fun i => c i z)))ᗮ ∧
      ∀ x ∈ V, ∀ y ∈ V, ⟪x, skewApply (fun i j => K i j z) y⟫_ℝ = 0 := by
  obtain ⟨z, hz, hnorm, hphi⟩ := exists_unit_border_pfaffian_zero P hP K b c
  exact ⟨z, hz, hnorm, hphi, exists_isotropic_of_phi_zero _ _ _ (hK z hz) hphi⟩

end OddIsotropicPlane

end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveIsotropicSlice
