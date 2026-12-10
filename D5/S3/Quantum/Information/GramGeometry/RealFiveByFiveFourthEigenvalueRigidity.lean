/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFourthEigenvalueRigidity
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveFourthEigenvalueRigidity
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: The fifth eigenvalue is at most two when the fourth is at least four. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
import D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Tactic.LinearCombination

/-!
# Fourth-eigenvalue rigidity for a real five-by-five Gram

A common alignment of the top-five coefficient pencil and exact cancellation
on a transverse plane give a low-energy unit slice.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity

open private pfaffian_cancellation saturated_retained_block_annihilations from
  D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation

private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev V4 := Fin 4 → ℝ

section AlignedPencil

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev I5 := Fin 4 ⊕ Unit
private abbrev M5 := Matrix I5 I5 ℝ

private theorem dot_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem dot_mulVec_sq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (Bᵀ * B) *ᵥ x = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]

/-- Saturation at one coefficient determines its entire column of the evaluation Gram. -/
private theorem coefficient_gram_column {n m : Type*} [Fintype n] [Fintype m]
    (F : (n → ℝ) →ₗ[ℝ] (m → ℝ)) (q : ℝ)
    (hcap : ∀ z, F z ⬝ᵥ F z ≤ q * (z ⬝ᵥ z)) (a : n → ℝ)
    (hsat : F a ⬝ᵥ F a = q * (a ⬝ᵥ a)) (b : n → ℝ) :
    F a ⬝ᵥ F b = q * (a ⬝ᵥ b) := by
  classical
  let B := LinearMap.toMatrix' F
  have hB (z : n → ℝ) : B *ᵥ z = F z :=
    DFunLike.congr_fun (Matrix.toLin'_toMatrix' F) z
  let D : Matrix n n ℝ := q • 1 - Bᵀ * B
  have hD : D.PosSemidef := by
    refine (posSemidef_iff_dotProduct_mulVec).2 ⟨?_, ?_⟩
    · change Dᵀ = D
      simp [D, transpose_mul]
    · intro z
      simpa only [star_trivial, D, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, dot_mulVec_sq, hB] using sub_nonneg.mpr (hcap z)
  have hz : D *ᵥ a = 0 := hD.dotProduct_mulVec_zero_iff.mp (by
    simp only [star_trivial, D, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dot_mulVec_sq, hB, hsat, sub_self])
  have ht := congrArg (fun w => b ⬝ᵥ w) hz
  simp only [D, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, dotProduct_transpose_mulVec, hB, dotProduct_zero] at ht
  rw [dotProduct_comm a b]
  exact (sub_eq_zero.mp ht).symm

private theorem skew_of_quadratic_zero (K : M4)
    (h : ∀ x, x ⬝ᵥ K *ᵥ x = 0) : Kᵀ = -K := by
  have hbilin (x y : V 4) : x ⬝ᵥ K *ᵥ y + y ⬝ᵥ K *ᵥ x = 0 := by
    have hxy := h (x + y)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, h, zero_add, add_zero] at hxy
    simpa only [add_comm] using hxy
  ext i j
  have hentry := hbilin (Pi.single j 1) (Pi.single i 1)
  change K j i = -K i j
  apply add_eq_zero_iff_eq_neg.mp
  simpa [mulVec_single, single_dotProduct] using hentry

private theorem dot_skew_zero (K : M4) (hK : Kᵀ = -K) (x : V 4) :
    x ⬝ᵥ K *ᵥ x = 0 := by
  have h := dotProduct_transpose_mulVec K x x
  rw [hK, neg_mulVec, dotProduct_neg] at h
  linarith only [h]

private theorem dot_orthogonal_mulVec (K : M4) (hK : Kᵀ * K = 1) (x y : V 4) :
    (K *ᵥ x) ⬝ᵥ (K *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_comm (K *ᵥ x), ← dotProduct_transpose_mulVec K x (K *ᵥ y),
    mulVec_mulVec, hK, one_mulVec]

/-- Two retained skew isometries with pointwise perpendicular outputs anticommute. -/
private theorem anticommute_of_evaluation (J K : M4) (hJ : Jᵀ = -J) (hK : Kᵀ = -K)
    (hcross : ∀ x : V 4, (J *ᵥ x) ⬝ᵥ (K *ᵥ x) = 0) :
    J * K = -(K * J) := by
  have hs : (Jᵀ * K)ᵀ = -(Jᵀ * K) := skew_of_quadratic_zero _ fun x => by
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
    exact hcross x
  simpa [transpose_mul, hJ, hK] using hs.symm

private theorem quaternion_product_skew (J K : M4) (hJ : Jᵀ = -J) (hK : Kᵀ = -K)
    (hanti : J * K = -(K * J)) : (J * K)ᵀ = -(J * K) := by
  rw [transpose_mul, hK, hJ, neg_mul_neg, hanti, neg_neg]

private theorem quaternion_product_isometry (J K : M4) (hJ : Jᵀ * J = 1)
    (hK : Kᵀ * K = 1) : (J * K)ᵀ * (J * K) = 1 := by
  rw [transpose_mul, mul_assoc, ← mul_assoc Jᵀ, hJ, one_mul, hK]

private theorem quaternion_frame (J K : M4) (hJ : Jᵀ = -J) (hK : Kᵀ = -K)
    (hj : Jᵀ * J = 1) (hk : Kᵀ * K = 1) (hanti : J * K = -(K * J))
    (x : V 4) :
    let W : M4 := Matrix.of fun i j => (![x, J *ᵥ x, K *ᵥ x, (J * K) *ᵥ x] : Fin 4 → V 4) j i
    Wᵀ * W = (x ⬝ᵥ x) • 1 := by
  let Q := J * K
  have hq := quaternion_product_skew J K hJ hK hanti
  have hqo := quaternion_product_isometry J K hj hk
  have hjx := dot_skew_zero J hJ x
  have hkx := dot_skew_zero K hK x
  have hqx := dot_skew_zero Q hq x
  have hjk : (J *ᵥ x) ⬝ᵥ (K *ᵥ x) = 0 := by
    rw [dotProduct_comm (J *ᵥ x), ← dotProduct_transpose_mulVec J x (K *ᵥ x),
      hJ, neg_mulVec, dotProduct_neg, mulVec_mulVec, hqx, neg_zero]
  have hjq : (J *ᵥ x) ⬝ᵥ (Q *ᵥ x) = 0 := by
    rw [show Q *ᵥ x = J *ᵥ K *ᵥ x from (mulVec_mulVec x J K).symm,
      dot_orthogonal_mulVec J hj, hkx]
  have hkq : (K *ᵥ x) ⬝ᵥ (Q *ᵥ x) = 0 := by
    change (K *ᵥ x) ⬝ᵥ (J * K) *ᵥ x = 0
    rw [hanti, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
      dot_orthogonal_mulVec K hk, hjx, neg_zero]
  intro W
  ext i j
  change (![x, J *ᵥ x, K *ᵥ x, Q *ᵥ x] : Fin 4 → V 4) i ⬝ᵥ
    (![x, J *ᵥ x, K *ᵥ x, Q *ᵥ x] : Fin 4 → V 4) j = ((x ⬝ᵥ x) • (1 : M4)) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, hjx, hkx, hqx, hjk, hjq, hkq,
      dot_orthogonal_mulVec J hj, dot_orthogonal_mulVec K hk, dot_orthogonal_mulVec Q hqo,
      dotProduct_comm]


/-- Pointwise orthogonality to the first three quaternionic directions forces a single
scalar multiple of the fourth as a linear operator. -/
private theorem scalar_of_quaternion_perpendicular (J K T : M4) (hJ : Jᵀ = -J) (hK : Kᵀ = -K)
    (hj : Jᵀ * J = 1) (hk : Kᵀ * K = 1) (hanti : J * K = -(K * J))
    (h₀ : ∀ x : V 4, x ⬝ᵥ (T *ᵥ x) = 0)
    (h₁ : ∀ x : V 4, (J *ᵥ x) ⬝ᵥ (T *ᵥ x) = 0)
    (h₂ : ∀ x : V 4, (K *ᵥ x) ⬝ᵥ (T *ᵥ x) = 0) :
    ∃ c : ℝ, T = c • (J * K) := by
  let Q := J * K
  have hQ : Qᵀ * Q = 1 := quaternion_product_isometry J K hj hk
  have hpoint (x : V 4) (hx : x ≠ 0) : ∃ c : ℝ, T *ᵥ x = c • (Q *ᵥ x) := by
    let v : Fin 4 → V 4 := ![x, J *ᵥ x, K *ᵥ x, Q *ᵥ x]
    let W : M4 := Matrix.of fun i j => v j i
    have hW : Wᵀ * W = (x ⬝ᵥ x) • 1 := quaternion_frame J K hJ hK hj hk hanti x
    have hn : x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_self_eq_zero.mp h)
    have hu : IsUnit Wᵀ := isUnit_of_mul_isUnit_left (by
      rw [hW]
      rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hn))
    let c := (Q *ᵥ x ⬝ᵥ T *ᵥ x) / (x ⬝ᵥ x)
    refine ⟨c, mulVec_injective_iff_isUnit.mpr hu ?_⟩
    have he (i : Fin 4) : v i ⬝ᵥ v 3 = ((x ⬝ᵥ x) • (1 : M4)) i 3 :=
      congrArg (fun M : M4 => M i 3) hW
    ext i
    change v i ⬝ᵥ T *ᵥ x = v i ⬝ᵥ (c • (Q *ᵥ x))
    rw [dotProduct_smul, smul_eq_mul, show Q *ᵥ x = v 3 from rfl, he]
    fin_cases i
    · simpa [v] using h₀ x
    · simpa [v] using h₁ x
    · simpa [v] using h₂ x
    · simp [v, c, Matrix.smul_apply, div_mul_cancel₀ _ hn]
  let S := (Qᵀ * T).mulVecLin
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := S) fun x => by
      by_cases hx : x = 0
      · intro hi
        exact hi.ne_zero (0 : Fin 2) hx
      obtain ⟨a, ha⟩ := hpoint x hx
      apply fun h => (LinearIndependent.pair_iff' hx).mp h a ?_
      change a • x = (Qᵀ * T) *ᵥ x
      rw [← mulVec_mulVec, ha, mulVec_smul, mulVec_mulVec, hQ, one_mulVec]
  refine ⟨c, ext_of_mulVec_single fun i => ?_⟩
  let x : V 4 := Pi.single i 1
  have hu : IsUnit Qᵀ := isUnit_of_mul_isUnit_left (hQ ▸ isUnit_one)
  apply mulVec_injective_iff_isUnit.mpr hu
  change Qᵀ *ᵥ T *ᵥ x = Qᵀ *ᵥ (c • Q) *ᵥ x
  have he := DFunLike.congr_fun hc x
  change (Qᵀ * T) *ᵥ x = c • x at he
  rw [mulVec_mulVec, he, smul_mulVec, mulVec_smul, mulVec_mulVec, hQ, one_mulVec]


private def retained : M5 →ₗ[ℝ] M4 where
  toFun B := B.toBlocks₁₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def padded (x : V 4) : I5 → ℝ := Sum.elim x 0

private def pureBlock (L : M4) : M5 := fromBlocks L 0 0 0

private theorem retained_mulVec (B : M5) (x : V 4) :
    (B *ᵥ padded x) ∘ Sum.inl = retained B *ᵥ x := by
  funext i
  simp [mulVec, dotProduct, padded, retained, Fintype.sum_sum_type, toBlocks₁₁]

private theorem pureBlock_mulVec (L : M4) (x : V 4) :
    pureBlock L *ᵥ padded x = padded (L *ᵥ x) := by
  funext i
  cases i <;> simp [pureBlock, mulVec, dotProduct, Fintype.sum_sum_type, padded]

private theorem dot_padded (x : V 4) (y : I5 → ℝ) :
    padded x ⬝ᵥ y = x ⬝ᵥ (y ∘ Sum.inl) := by
  simp [dotProduct, padded, Fintype.sum_sum_type]

private theorem retained_gram (A : V 5 →ₗ[ℝ] M5)
    (hcap : ∀ z x, (A z *ᵥ x) ⬝ᵥ (A z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (a b : V 5) (L : M4) (ha : a ⬝ᵥ a = 1)
    (hA : A a = pureBlock L) (hL : Lᵀ * L = 1) (x : V 4) :
    (L *ᵥ x) ⬝ᵥ (retained (A b) *ᵥ x) = (a ⬝ᵥ b) * (x ⬝ᵥ x) := by
  let F : V 5 →ₗ[ℝ] (I5 → ℝ) := (mulVecBilin ℝ ℝ).flip (padded x) ∘ₗ A
  have hFa : F a = padded (L *ᵥ x) := by
    change A a *ᵥ padded x = _
    rw [hA, pureBlock_mulVec]
  have hq : padded x ⬝ᵥ padded x = x ⬝ᵥ x := dot_padded x _
  have hs : F a ⬝ᵥ F a = (x ⬝ᵥ x) * (a ⬝ᵥ a) := by
    rw [hFa, dot_padded, ha, mul_one]
    exact dot_orthogonal_mulVec L hL x x
  have hh := coefficient_gram_column F (x ⬝ᵥ x) (fun z => by
    change (A z *ᵥ padded x) ⬝ᵥ (A z *ᵥ padded x) ≤ _
    simpa only [mul_comm (x ⬝ᵥ x), hq] using hcap z (padded x)) a hs b
  rw [hFa, dot_padded] at hh
  change _ ⬝ᵥ ((A b *ᵥ padded x) ∘ Sum.inl) = _ at hh
  rw [retained_mulVec, mul_comm] at hh
  exact hh

/-- All retained blocks of one pencil lie in the same unital quaternion span. -/
private theorem common_quaternion_span (A : V 5 →ₗ[ℝ] M5)
    (hcap : ∀ z x, (A z *ᵥ x) ⬝ᵥ (A z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (a b c : V 5) (J K : M4)
    (haa : a ⬝ᵥ a = 1) (hbb : b ⬝ᵥ b = 1) (hcc : c ⬝ᵥ c = 1)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0)
    (hA : A a = pureBlock 1) (hB : A b = pureBlock J) (hC : A c = pureBlock K)
    (hJ : Jᵀ = -J) (hK : Kᵀ = -K) (hj : Jᵀ * J = 1) (hk : Kᵀ * K = 1) :
    J * K = -(K * J) ∧ ∀ z, ∃ t : ℝ,
      retained (A z) = (a ⬝ᵥ z) • 1 + (b ⬝ᵥ z) • J + (c ⬝ᵥ z) • K + t • (J * K) := by
  have g₀ := fun z => retained_gram A hcap a z 1 haa hA (by simp)
  have g₁ := fun z => retained_gram A hcap b z J hbb hB hj
  have g₂ := fun z => retained_gram A hcap c z K hcc hC hk
  have hanti : J * K = -(K * J) := anticommute_of_evaluation J K hJ hK fun x => by
    have h := g₁ c x
    change (J *ᵥ x) ⬝ᵥ (A c).toBlocks₁₁ *ᵥ x = _ at h
    simpa [hC, pureBlock, hbc] using h
  refine ⟨hanti, fun z => ?_⟩
  let w := z - ((a ⬝ᵥ z) • a + (b ⬝ᵥ z) • b + (c ⬝ᵥ z) • c)
  have hwa : a ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_add, dotProduct_smul, haa, hab, hac]
  have hwb : b ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_add, dotProduct_smul, hbb, hbc, dotProduct_comm b a, hab]
  have hwc : c ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_add, dotProduct_smul, hcc, dotProduct_comm c a,
      dotProduct_comm c b, hac, hbc]
  obtain ⟨t, ht⟩ := scalar_of_quaternion_perpendicular J K (retained (A w)) hJ hK hj hk hanti
    (fun x => by simpa [one_mulVec, hwa] using g₀ w x)
    (fun x => by simpa [hwb] using g₁ w x)
    (fun x => by simpa [hwc] using g₂ w x)
  have hz : z = (a ⬝ᵥ z) • a + (b ⬝ᵥ z) • b + (c ⬝ᵥ z) • c + w := by dsimp [w]; abel
  have he := congrArg (retained ∘ₗ A) hz
  refine ⟨t, ?_⟩
  simpa only [LinearMap.comp_apply, map_add, map_smul, hA, hB, hC, ht,
    show ∀ L, retained (pureBlock L) = L from fun _ => rfl] using he


private theorem kernel_of_common_span (A : V 5 →ₗ[ℝ] M5) (a b c : V 5) (J K : M4)
    (hJ : Jᵀ = -J) (hK : Kᵀ = -K) (hj : Jᵀ * J = 1) (hk : Kᵀ * K = 1)
    (hanti : J * K = -(K * J))
    (hspan : ∀ z, ∃ t : ℝ,
      retained (A z) = (a ⬝ᵥ z) • 1 + (b ⬝ᵥ z) • J + (c ⬝ᵥ z) • K + t • (J * K)) :
    ∃ z : V 5, z ⬝ᵥ z = 1 ∧ retained (A z) = 0 := by
  let x : V 4 := Pi.single 0 1
  have hxx : x ⬝ᵥ x = 1 := by simp [x]
  let F := (mulVecBilin ℝ ℝ).flip x ∘ₗ retained ∘ₗ A
  have hker : F.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have he : retained (A z) *ᵥ x = 0 := LinearMap.mem_ker.mp hz
  obtain ⟨t, ht⟩ := hspan z
  let W : M4 := Matrix.of fun i j =>
    (![x, J *ᵥ x, K *ᵥ x, (J * K) *ᵥ x] : Fin 4 → V 4) j i
  have hW : Wᵀ * W = 1 := by
    simpa only [hxx, one_smul] using quaternion_frame J K hJ hK hj hk hanti x
  let d : V 4 := ![a ⬝ᵥ z, b ⬝ᵥ z, c ⬝ᵥ z, t]
  have hd : W *ᵥ d = 0 := by
    rw [ht] at he
    convert he using 1
    rw [add_mulVec, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
      smul_mulVec, one_mulVec]
    ext i
    change ∑ j : Fin 4, W i j * d j = _
    simp [W, d, Fin.sum_univ_succ, mul_comm, add_assoc]
  have hd0 : d = 0 := by
    rw [← one_mulVec d, ← hW, ← mulVec_mulVec, hd, mulVec_zero]
  have hcoeff (i : Fin 4) : d i = 0 := congrFun hd0 i
  have hzero : retained (A z) = 0 := by
    rw [ht]
    simp only [show a ⬝ᵥ z = 0 from hcoeff 0, show b ⬝ᵥ z = 0 from hcoeff 1,
      show c ⬝ᵥ z = 0 from hcoeff 2, show t = 0 from hcoeff 3, zero_smul, add_zero]
  have hpos : 0 < z ⬝ᵥ z := lt_of_le_of_ne (dot_self_nonneg z)
    (Ne.symm (fun h => hn (dotProduct_self_eq_zero.mp h)))
  refine ⟨(Real.sqrt (z ⬝ᵥ z))⁻¹ • z, ?_, by simp [hzero]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hs := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  nlinarith [Real.sq_sqrt hpos.le]

private def borderBlock (L : M4) (h k : V 4) : M5 :=
  fromBlocks L (replicateCol Unit h) (replicateRow Unit k) 0

private theorem border_energy (e : I5 ≃ Fin 5) (L : M4) (h k : V 4) :
    energy (reindex e e (borderBlock L h k)) =
      (Lᵀ * L + vecMulVec k k + vecMulVec h h).trace := by
  rw [energy_eq_trace, transpose_reindex, reindex_apply, reindex_apply,
    submatrix_mul_equiv _ _ _ e.symm, show ∀ M : M5, (M.submatrix e.symm e.symm).trace = M.trace
      from fun M => Equiv.sum_comp e.symm (fun i => M i i), borderBlock,
    fromBlocks_transpose, transpose_replicateRow, transpose_replicateCol, transpose_zero,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, ← vecMulVec_eq Unit,
    trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂, Fintype.sum_unique, replicateRow_mul_replicateCol_apply]
  change (Lᵀ * L + vecMulVec k k).trace + h ⬝ᵥ h =
    (Lᵀ * L + vecMulVec k k + vecMulVec h h).trace
  simp only [trace_add, trace_vecMulVec]

private theorem deficit_of_cap {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (q : ℝ) (h : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ q * (x ⬝ᵥ x)) :
    (q • 1 - Bᵀ * B).PosSemidef := by
  refine (posSemidef_iff_dotProduct_mulVec).2 ⟨?_, fun x => ?_⟩
  · change (q • 1 - Bᵀ * B)ᵀ = q • 1 - Bᵀ * B
    simp [transpose_mul]
  · simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dot_mulVec_sq] using sub_nonneg.mpr (h x)

private theorem energy_le_two_of_retained_zero (e : I5 ≃ Fin 5) (B : M5)
    (hB : retained B = 0)
    (hr : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ x)
    (hl : ∀ x, (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) ≤ x ⬝ᵥ x) :
    energy (reindex e e B) ≤ 2 := by
  let last : I5 := Sum.inr ()
  let v : I5 → ℝ := Pi.single last 1
  have hv : v ⬝ᵥ v = 1 := by simp [v]
  have col := hr v
  have row := hl v
  rw [hv, show B *ᵥ v = B.col last by simp [v, mulVec_single]] at col
  rw [hv, show Bᵀ *ᵥ v = Bᵀ.col last by simp [v, mulVec_single]] at row
  have hzero (i j : Fin 4) : B (Sum.inl i) (Sum.inl j) = 0 :=
    congrArg (fun M : M4 => M i j) hB
  rw [energy_eq_trace, transpose_reindex, reindex_apply, reindex_apply,
    submatrix_mul_equiv _ _ _ e.symm, show ∀ M : M5, (M.submatrix e.symm e.symm).trace = M.trace
      from fun M => Equiv.sum_comp e.symm (fun i => M i i)]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, hzero, mul_zero, Finset.sum_const_zero, zero_add]
  simp only [dotProduct, Matrix.col_apply, transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, last] at col row
  linarith [mul_self_nonneg (B (Sum.inr ()) (Sum.inr ()))]

private def upperBorder : M5 →ₗ[ℝ] V 4 where
  toFun B i := B (.inl i) (.inr ())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lowerBorder : M5 →ₗ[ℝ] V 4 where
  toFun B i := B (.inr ()) (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def SchurDefect (B : M5) : M4 :=
  1 - ((retained B)ᵀ * retained B + vecMulVec (lowerBorder B) (lowerBorder B) +
    vecMulVec (upperBorder B) (upperBorder B))

private theorem borderBlock_eq (B : M5) (hd : B (.inr ()) (.inr ()) = 0) :
    B = borderBlock (retained B) (upperBorder B) (lowerBorder B) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · cases j; rfl
  · cases i; rfl
  · cases i; cases j; exact hd

private theorem transverse_unit (e : I5 ≃ Fin 5) (B : M5)
    (hd : B (.inr ()) (.inr ()) = 0) (hskew : (retained B)ᵀ = -retained B)
    (hSchur : (SchurDefect B).PosSemidef) (henergy : 4 ≤ energy (reindex e e B))
    (hr : (1 - Bᵀ * B).PosSemidef) (hl : (1 - B * Bᵀ).PosSemidef) :
    let K := retained B
    let h := upperBorder B
    let k := lowerBorder B
    Kᵀ * K + vecMulVec h h + vecMulVec k k = 1 ∧ K *ᵥ h = 0 ∧ K *ᵥ k = 0 := by
  dsimp only
  have htrace : (SchurDefect B).trace = 4 - energy (reindex e e B) := by
    rw [show reindex e e B = reindex e e (borderBlock (retained B) (upperBorder B) (lowerBorder B))
      from congrArg (reindex e e) (borderBlock_eq B hd), border_energy]
    simp only [SchurDefect, trace_sub, trace_one, Fintype.card_fin, Nat.cast_ofNat]
  have hz : SchurDefect B = 0 :=
    hSchur.trace_eq_zero_iff.mp
      (le_antisymm (by linarith only [htrace, henergy]) hSchur.trace_nonneg)
  have hs := (sub_eq_zero.mp hz).symm
  change (retained B)ᵀ * retained B + vecMulVec (lowerBorder B) (lowerBorder B) +
    vecMulVec (upperBorder B) (upperBorder B) = 1 at hs
  refine ⟨by rw [add_right_comm, hs], ?_⟩
  have hblock := borderBlock_eq B hd
  exact saturated_retained_block_annihilations (retained B) (upperBorder B) (lowerBorder B)
    hskew hs
    (by change (1 - (borderBlock _ _ _)ᵀ * borderBlock _ _ _).PosSemidef
        rwa [← hblock])
    (by change (1 - borderBlock _ _ _ * (borderBlock _ _ _)ᵀ).PosSemidef
        rwa [← hblock])

private theorem transverse_homogeneous
    (K : V 2 →ₗ[ℝ] M4) (h k : V 2 →ₗ[ℝ] V 4)
    (hu : ∀ z, z ⬝ᵥ z = 1 →
      (K z)ᵀ * K z + vecMulVec (h z) (h z) + vecMulVec (k z) (k z) = 1 ∧
      K z *ᵥ h z = 0 ∧ K z *ᵥ k z = 0) (z : V 2) :
    (K z)ᵀ * K z + vecMulVec (h z) (h z) + vecMulVec (k z) (k z) = (z ⬝ᵥ z) • 1 ∧
    K z *ᵥ h z = 0 ∧ K z *ᵥ k z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  have hpos : 0 < z ⬝ᵥ z := lt_of_le_of_ne (dot_self_nonneg z)
    (Ne.symm (fun h => hz (dotProduct_self_eq_zero.mp h)))
  let r := Real.sqrt (z ⬝ᵥ z)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : r * r = z ⬝ᵥ z := by simpa only [pow_two] using Real.sq_sqrt hpos.le
  let w : V 2 := r⁻¹ • z
  have hw : w ⬝ᵥ w = 1 := by
    dsimp only [w]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hsq]
    field_simp
  have hzw : z = r • w := by simp [w, smul_smul, hr]
  obtain ⟨hs, hh, hk⟩ := hu w hw
  have hK : K z = r • K w := by rw [← map_smul, ← hzw]
  have hH : h z = r • h w := by rw [← map_smul, ← hzw]
  have hL : k z = r • k w := by rw [← map_smul, ← hzw]
  rw [hK, hH, hL]
  simp only [transpose_smul, smul_mul_smul, smul_vecMulVec, vecMulVec_smul, smul_smul,
    smul_mulVec, mulVec_smul, hh, hk, smul_zero, and_self, and_true]
  rw [← smul_add, ← smul_add, hs, hsq]

/-- Core rigidity after one common alignment. The transverse Schur bound is isolated in
the hypothesis so the proof can also consume an independently derived bound. -/
private theorem aligned_pencil_rigidity_of_schur (e : I5 ≃ Fin 5) (A : V 5 →ₗ[ℝ] M5)
    (hr : ∀ z x, (A z *ᵥ x) ⬝ᵥ (A z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (hl : ∀ z x, ((A z)ᵀ *ᵥ x) ⬝ᵥ ((A z)ᵀ *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (a : V 5) (haa : a ⬝ᵥ a = 1) (ha : A a = pureBlock 1)
    (p : V 2 →ₗ[ℝ] V 5) (hp : ∀ z w, p z ⬝ᵥ p w = z ⬝ᵥ w)
    (hperp : ∀ z, a ⬝ᵥ p z = 0) (hcorner : ∀ z, A (p z) (.inr ()) (.inr ()) = 0)
    (henergy : ∀ z, z ⬝ᵥ z = 1 → 4 ≤ energy (reindex e e (A (p z))))
    (hSchur : ∀ z, z ⬝ᵥ z = 1 → (SchurDefect (A (p z))).PosSemidef) :
    ∃ z : V 5, z ⬝ᵥ z = 1 ∧ retained (A z) = 0 ∧ energy (reindex e e (A z)) ≤ 2 := by
  let K := retained ∘ₗ A ∘ₗ p
  let h := upperBorder ∘ₗ A ∘ₗ p
  let k := lowerBorder ∘ₗ A ∘ₗ p
  have hs (z : V 2) : (K z)ᵀ = -K z :=
    skew_of_quadratic_zero (K z) fun x => by
      simpa [K, one_mulVec, hperp z] using retained_gram A hr a (p z) 1 haa ha (by simp) x
  have hu (z : V 2) (hz : z ⬝ᵥ z = 1) :
      (K z)ᵀ * K z + vecMulVec (h z) (h z) + vecMulVec (k z) (k z) = 1 ∧
      K z *ᵥ h z = 0 ∧ K z *ᵥ k z = 0 := by
    have hq : p z ⬝ᵥ p z = 1 := (hp z z).trans hz
    exact transverse_unit e (A (p z)) (hcorner z) (hs z) (hSchur z hz) (henergy z hz)
      (by simpa only [hq, one_smul] using deficit_of_cap _ _ (hr (p z)))
      (by simpa only [hq, one_smul, transpose_transpose] using deficit_of_cap _ _ (hl (p z)))
  have H := transverse_homogeneous K h k hu
  obtain ⟨hh, hk, ho⟩ := pfaffian_cancellation K h k hs
    (fun z => (H z).1) (fun z => (H z).2.1) (fun z => (H z).2.2)
  have hb (z : V 2) : A (p z) = pureBlock (K z) := by
    have hu : upperBorder (A (p z)) = 0 := DFunLike.congr_fun hh z
    have hl : lowerBorder (A (p z)) = 0 := DFunLike.congr_fun hk z
    calc
      A (p z) = borderBlock (K z) (upperBorder (A (p z))) (lowerBorder (A (p z))) :=
        borderBlock_eq _ (hcorner z)
      _ = pureBlock (K z) := by simp [hu, hl, pureBlock, borderBlock]
  let b : V 2 := Pi.single 0 1
  let c : V 2 := Pi.single 1 1
  have hbb : b ⬝ᵥ b = 1 := by simp [b]
  have hcc : c ⬝ᵥ c = 1 := by simp [c]
  have hj : (K b)ᵀ * K b = 1 := by simpa only [hbb, one_smul] using ho b
  have hk' : (K c)ᵀ * K c = 1 := by simpa only [hcc, one_smul] using ho c
  obtain ⟨hanti, hspan⟩ := common_quaternion_span A hr a (p b) (p c) (K b) (K c)
    haa ((hp b b).trans hbb) ((hp c c).trans hcc) (hperp b) (hperp c)
    ((hp b c).trans (by simp [b, c])) ha (hb b) (hb c) (hs b) (hs c) hj hk'
  obtain ⟨z, hz, hz0⟩ := kernel_of_common_span A a (p b) (p c) (K b) (K c)
    (hs b) (hs c) hj hk' hanti hspan
  exact ⟨z, hz, hz0, energy_le_two_of_retained_zero e (A z) hz0
    (by simpa only [hz, one_mul] using hr z) (by simpa only [hz, one_mul] using hl z)⟩


private theorem dot_bordered (x y : V 4) (r s : ℝ) :
    Sum.elim x (fun _ : Unit => r) ⬝ᵥ Sum.elim y (fun _ : Unit => s) = x ⬝ᵥ y + r * s := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- The Schur defect at a transverse slice follows from the contractive line
through the common aligned reference. The scalar corner of the slice is zero. -/
private theorem transverse_schur (L : M4) (h k : V 4) (hskew : Lᵀ = -L)
    (hcap : ∀ (t : ℝ) (v : I5 → ℝ),
      let B := pureBlock 1 + t • borderBlock L h k
      (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ (1 + t * t) * (v ⬝ᵥ v)) :
    (1 - (Lᵀ * L + vecMulVec k k + vecMulVec h h)).PosSemidef := by
  refine (posSemidef_iff_dotProduct_mulVec).2 ⟨?_, ?_⟩
  · change (1 - (Lᵀ * L + vecMulVec k k + vecMulVec h h))ᵀ =
      1 - (Lᵀ * L + vecMulVec k k + vecMulVec h h)
    simp [transpose_mul, transpose_vecMulVec]
  intro x
  let r := h ⬝ᵥ x
  let y := L *ᵥ x
  let f := fun t : ℝ => (x ⬝ᵥ x) + r*r - (y ⬝ᵥ y) - (k ⬝ᵥ x)^2 -
    2*r*(x ⬝ᵥ h) - 2*t*r*(y ⬝ᵥ h) + t^2*r^2*(1 - h ⬝ᵥ h)
  have hc : Continuous f := by dsimp only [f]; fun_prop
  have hnonzero (t : ℝ) (ht : t ≠ 0) : 0 ≤ f t := by
    let v := Sum.elim x (fun _ : Unit => t*r)
    let B := pureBlock 1 + t • borderBlock L h k
    have hB : B *ᵥ v = Sum.elim (x + t • y + (t*t*r) • h)
        (fun _ : Unit => t * (k ⬝ᵥ x)) := by
      change (pureBlock 1 + t • borderBlock L h k) *ᵥ v = _
      rw [add_mulVec, smul_mulVec]
      dsimp only [pureBlock, borderBlock]
      rw [fromBlocks_mulVec, fromBlocks_mulVec]
      have hi : v ∘ Sum.inl = x := rfl
      have ho : v ∘ Sum.inr = fun _ => t*r := rfl
      rw [hi, ho]
      ext i
      rcases i with i | i
      · change _ = x i + t * y i + (t*t*r) * h i
        have hcol : (replicateCol Unit h *ᵥ (fun _ => t*r)) i = h i * (t*r) := by
          simp [mulVec, dotProduct, replicateCol_apply]
        simp [hcol, y, Pi.add_apply, Pi.smul_apply]
        ring
      · cases i
        simp [replicateRow_mulVec_eq_const, Pi.add_apply, Pi.smul_apply]
    have hc := hcap t v
    change (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ (1 + t*t) * (v ⬝ᵥ v) at hc
    rw [hB, dot_bordered, show v ⬝ᵥ v = (x ⬝ᵥ x) + (t*r)*(t*r) from dot_bordered x x _ _] at hc
    have hz : x ⬝ᵥ y = 0 := dot_skew_zero L hskew x
    have hpoly :
        (1 + t*t) * ((x ⬝ᵥ x) + (t*r)*(t*r)) -
          ((x + t • y + (t*t*r) • h) ⬝ᵥ (x + t • y + (t*t*r) • h) +
            (t * (k ⬝ᵥ x)) * (t * (k ⬝ᵥ x))) = t^2 * f t := by
      simp only [f, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, dotProduct_comm y x, dotProduct_comm h x, dotProduct_comm h y, hz]
      ring
    exact nonneg_of_mul_nonneg_right (hpoly ▸ sub_nonneg.mpr hc) (sq_pos_of_ne_zero ht)
  have hzero : 0 ≤ f 0 := by
    have hclosed : IsClosed {t : ℝ | 0 ≤ f t} := isClosed_le continuous_const hc
    have hsub : ({0} : Set ℝ)ᶜ ⊆ {t : ℝ | 0 ≤ f t} :=
      fun t ht => hnonzero t (by simpa using ht)
    apply hclosed.closure_subset_iff.mpr hsub
    rw [closure_compl_singleton]
    exact Set.mem_univ _
  simp only [f, zero_mul, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, add_zero] at hzero
  simp only [star_trivial, sub_mulVec, one_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
    dot_mulVec_sq, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm x k, dotProduct_comm x h]
  dsimp only [r, y] at hzero
  rw [dotProduct_comm x h] at hzero
  nlinarith only [hzero]

/-- Exact rigidity for an aligned pencil with an isometrically parameterized transverse
plane of zero corner and unit energy at least four. -/
private theorem aligned_pencil_rigidity (e : I5 ≃ Fin 5) (A : V 5 →ₗ[ℝ] M5)
    (hr : ∀ z x, (A z *ᵥ x) ⬝ᵥ (A z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (hl : ∀ z x, ((A z)ᵀ *ᵥ x) ⬝ᵥ ((A z)ᵀ *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x))
    (a : V 5) (haa : a ⬝ᵥ a = 1) (ha : A a = pureBlock 1)
    (p : V 2 →ₗ[ℝ] V 5) (hp : ∀ z w, p z ⬝ᵥ p w = z ⬝ᵥ w)
    (hperp : ∀ z, a ⬝ᵥ p z = 0) (hcorner : ∀ z, A (p z) (.inr ()) (.inr ()) = 0)
    (henergy : ∀ z, z ⬝ᵥ z = 1 → 4 ≤ energy (reindex e e (A (p z)))) :
    ∃ z : V 5, z ⬝ᵥ z = 1 ∧ retained (A z) = 0 ∧ energy (reindex e e (A z)) ≤ 2 := by
  apply aligned_pencil_rigidity_of_schur e A hr hl a haa ha p hp hperp hcorner henergy
  intro z hz
  have hs : (retained (A (p z)))ᵀ = -retained (A (p z)) :=
    skew_of_quadratic_zero _ fun x => by
      simpa [one_mulVec, hperp z] using retained_gram A hr a (p z) 1 haa ha (by simp) x
  apply transverse_schur _ _ _ hs
  intro t v
  have hnorm : (a + t • p z) ⬝ᵥ (a + t • p z) = 1 + t*t := by
    simp [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, haa, hperp z,
      dotProduct_comm (p z) a, hp z z, hz]
  have hc := hr (a + t • p z) v
  rw [hnorm, map_add, map_smul, ha] at hc
  rw [show A (p z) = borderBlock _ _ _ from borderBlock_eq _ (hcorner z)] at hc
  exact hc


end AlignedPencil

open scoped RealInnerProductSpace
open D5.S3.Quantum.Information.GramGeometry.RealFlatRectangularOddPrefix.Internal
open D5.S3.Quantum.Foundation.FlatRealCompositionGram

private abbrev CoefficientSpace := EuclideanSpace ℝ (Fin 5)
private abbrev RawPencil := CoefficientSpace →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ

/-- The registered raw Gram factor supplies this cap on each unit coefficient. -/
private def UnitProductCap (A : RawPencil) : Prop :=
  ∀ z : CoefficientSpace, ‖z‖ = 1 → ∀ u v : Fin 5 → ℝ,
    (u ⬝ᵥ (A z *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v)

/-- Energy on the top four coefficient modes, with the fifth coordinate set to zero. -/
private def TopFourEnergy (A : RawPencil) : Prop :=
  ∀ z : CoefficientSpace, ‖z‖ = 1 → z (Fin.last 4) = 0 → 4 ≤ energy (A z)

/-- Data to construct after choosing a singular top-four unit reference. One left and
one right physical change act on the entire pencil. -/
private structure CommonAlignment (A : RawPencil) where
  e : I5 ≃ Fin 5
  coeff : V 5 ≃ₗ[ℝ] CoefficientSpace
  norm_sq : ∀ z, ‖coeff z‖ ^ 2 = z ⬝ᵥ z
  left : orthogonalGroup (Fin 5) ℝ
  right : orthogonalGroup (Fin 5) ℝ
  pencil : V 5 →ₗ[ℝ] M5
  aligned : ∀ z, reindex e e (pencil z) =
    (left : Matrix _ _ ℝ)ᵀ * A (coeff z) * (right : Matrix _ _ ℝ)
  energy_eq : ∀ z, energy (reindex e e (pencil z)) = energy (A (coeff z))
  cap : ∀ z x, (pencil z *ᵥ x) ⬝ᵥ (pencil z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x)
  cap_transpose : ∀ z x, ((pencil z)ᵀ *ᵥ x) ⬝ᵥ ((pencil z)ᵀ *ᵥ x) ≤
    (z ⬝ᵥ z) * (x ⬝ᵥ x)
  reference : V 5
  reference_unit : reference ⬝ᵥ reference = 1
  reference_top_four : coeff reference (Fin.last 4) = 0
  reference_block : pencil reference = pureBlock 1

/-- Construct a common alignment from the raw unit cap and top-four energy. -/
private def CommonAlignmentObligation : Prop :=
  ∀ A : RawPencil, UnitProductCap A → TopFourEnergy A → Nonempty (CommonAlignment A)

/-- Choose an isometric plane in the intersection of the top-four modes, the
reference orthogonal complement and the scalar corner kernel. -/
private def TransversePlaneObligation : Prop :=
  ∀ (A : RawPencil) (w : CommonAlignment A),
    ∃ p : V 2 →ₗ[ℝ] V 5,
      (∀ z u, p z ⬝ᵥ p u = z ⬝ᵥ u) ∧
      (∀ z, w.reference ⬝ᵥ p z = 0) ∧
      (∀ z, w.pencil (p z) (.inr ()) (.inr ()) = 0) ∧
      (∀ z, w.coeff (p z) (Fin.last 4) = 0)

/-- The three real coordinate constraints cut out a subspace of dimension at least
two in the common coefficient space. -/
private theorem transverse_plane_exists : TransversePlaneObligation := by
  intro A w
  let coeffPi := WithLp.linearEquiv 2 ℝ (V 5)
  let corner : M5 →ₗ[ℝ] ℝ :=
    { toFun := fun M => M (.inr ()) (.inr ()), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  let refDot : V 5 →ₗ[ℝ] ℝ :=
    { toFun := fun z => w.reference ⬝ᵥ z, map_add' := fun _ _ => dotProduct_add _ _ _,
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  let F : CoefficientSpace →ₗ[ℝ] V 3 := LinearMap.pi
    ![(LinearMap.proj (Fin.last 4)) ∘ₗ coeffPi.toLinearMap ∘ₗ
        w.coeff.toLinearMap ∘ₗ coeffPi.toLinearMap,
      refDot ∘ₗ coeffPi.toLinearMap,
      corner ∘ₗ w.pencil ∘ₗ coeffPi.toLinearMap]
  let S := F.ker
  have hdim : 2 ≤ Module.finrank ℝ S := by
    have h := F.finrank_range_add_finrank_ker
    have hb := F.range.finrank_le
    have hd : Module.finrank ℝ CoefficientSpace = 5 := by
      rw [coeffPi.finrank_eq]
      simp
    change Module.finrank ℝ F.range + Module.finrank ℝ S = _ at h
    rw [hd] at h
    have hb' : Module.finrank ℝ F.range ≤ 3 := by simpa using hb
    omega
  let b := stdOrthonormalBasis ℝ S
  let v : Fin 2 → S := b ∘ Fin.castLEEmb hdim
  have hv : Orthonormal ℝ v := b.orthonormal.comp _ (Fin.castLEEmb hdim).injective
  let P : V 2 →ₗ[ℝ] S := ∑ i, (LinearMap.proj i).smulRight (v i)
  let p := coeffPi.toLinearMap ∘ₗ S.subtype ∘ₗ P
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro z u
    have hP (x : V 2) : P x = ∑ i, x i • v i := by
      simp [P]
    have h := hv.inner_sum z u Finset.univ
    rw [← hP, ← hP, S.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm] at h
    exact h
  · intro z
    have h := congrFun (LinearMap.mem_ker.mp (P z).property) (1 : Fin 3)
    exact h
  · intro z
    have h := congrFun (LinearMap.mem_ker.mp (P z).property) (2 : Fin 3)
    exact h
  · intro z
    have h := congrFun (LinearMap.mem_ker.mp (P z).property) (0 : Fin 3)
    exact h

private theorem common_frobenius_pairing (L R : orthogonalGroup (Fin 5) ℝ)
    (A B : Matrix (Fin 5) (Fin 5) ℝ) :
    (((L.valᵀ * A * R.val)ᵀ) * (L.valᵀ * B * R.val)).trace = (Aᵀ * B).trace := by
  have hL := (mem_orthogonalGroup_iff _ _).mp L.property
  have hR := (mem_orthogonalGroup_iff _ _).mp R.property
  simp only [transpose_mul, transpose_transpose]
  calc
    _ = (R.valᵀ * ((Aᵀ * (L.val * L.valᵀ) * B) * R.val)).trace := by
      simp only [mul_assoc]
    _ = (Aᵀ * B).trace := by
      rw [hL, mul_one, trace_mul_comm R.valᵀ, mul_assoc, hR, mul_one]

private theorem diagonal_of_singular_energy (M : Matrix (Fin 5) (Fin 5) ℝ)
    (hc : ((1 : Matrix (Fin 5) (Fin 5) ℝ) - Mᵀ * M).PosSemidef)
    (hd : M.det = 0) (he : 4 ≤ energy M) :
    ∃ L R : orthogonalGroup (Fin 5) ℝ, ∃ j : Fin 5,
      L.valᵀ * M * R.val = diagonal (fun i => if i = j then 0 else 1) := by
  obtain ⟨L, R, d, hd0, hLR⟩ := exists_real_orthogonal_diagonalization M
  let Q := L.valᵀ * M * R.val
  have hL := (mem_orthogonalGroup_iff _ _).mp L.property
  have hR := (mem_orthogonalGroup_iff' _ _).mp R.property
  have hQGram : Qᵀ * Q = R.valᵀ * (Mᵀ * M) * R.val := by
    simp only [Q, transpose_mul, transpose_transpose]
    calc
      _ = R.valᵀ * ((Mᵀ * (L.val * L.valᵀ) * M) * R.val) := by simp only [mul_assoc]
      _ = _ := by simp [hL, mul_assoc]
  have hQpsd : ((1 : Matrix (Fin 5) (Fin 5) ℝ) - Qᵀ * Q).PosSemidef := by
    rw [hQGram]
    simpa only [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, mul_one, hR]
      using hc.conjTranspose_mul_mul_same R.val
  change Q = diagonal d at hLR
  have hQsq : Qᵀ * Q = diagonal (fun i => d i ^ 2) := by
    rw [hLR, diagonal_transpose, diagonal_mul_diagonal]
    simp only [pow_two]
  have hd1 (i : Fin 5) : d i ^ 2 ≤ 1 := by
    rw [hQsq, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff] at hQpsd
    exact sub_nonneg.mp (hQpsd i)
  have hQdet : Q.det = 0 := by simp [Q, det_mul, hd]
  have hj : ∃ j, d j = 0 := by
    have ht := hQdet
    rw [hLR, det_diagonal] at ht
    obtain ⟨j, _, h⟩ := Finset.prod_eq_zero_iff.mp ht
    exact ⟨j,h⟩
  obtain ⟨j, hj⟩ := hj
  have htr : (Qᵀ * Q).trace = energy M := by
    rw [energy_eq_trace, hQGram, trace_mul_comm _ R.val, ← mul_assoc,
      (mem_orthogonalGroup_iff _ _).mp R.property, one_mul]
  have hsum : 4 ≤ ∑ i, d i ^ 2 := by
    rw [hQsq, trace_diagonal] at htr
    exact htr.symm ▸ he
  have hc4 : (Finset.univ.erase j).card = 4 := by simp
  have herase : (∑ i ∈ Finset.univ.erase j, d i ^ 2) = ∑ i, d i ^ 2 := by
    have h := Finset.sum_erase_add Finset.univ (fun i => d i ^ 2) (Finset.mem_univ j)
    simp [hj] at h ⊢
  have hz : (∑ i ∈ Finset.univ.erase j, (1 - d i ^ 2)) = 0 := by
    have hge := Finset.sum_nonneg (s := Finset.univ.erase j)
      (fun i _ => sub_nonneg.mpr (hd1 i))
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc4, mul_one, herase] at hge ⊢
    push_cast at hge ⊢
    linarith
  have hones := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ.erase j)
    (fun i _ => sub_nonneg.mpr (hd1 i))).mp hz
  refine ⟨L, R, j, hLR.trans (congrArg diagonal ?_)⟩
  funext i
  by_cases hij : i = j
  · simp [hij, hj]
  · have hh := hones i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    have hi : d i = 1 := by
      apply (sq_eq_sq₀ (hd0 i) zero_le_one).mp
      linarith
    simp [hij, hi]

private theorem homogeneous_product_cap (A : RawPencil) (hA : UnitProductCap A)
    (z : CoefficientSpace) (x y : V 5) :
    (x ⬝ᵥ (A z *ᵥ y)) ^ 2 ≤ ‖z‖ ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  by_cases hz : z = 0
  · simp [hz]
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let w := r⁻¹ • z
  have hw : ‖w‖ = 1 := by
    rw [show w = r⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hzw : z = r • w := by simp [w, smul_smul, hr.ne']
  calc
    _ = r ^ 2 * (x ⬝ᵥ (A w *ᵥ y)) ^ 2 := by
      rw [show A z = r • A w by rw [← map_smul, ← hzw], smul_mulVec, dotProduct_smul,
        smul_eq_mul, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hA w hw x y) (sq_nonneg r)

private theorem cap_of_pairing {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ x y, (x ⬝ᵥ (B *ᵥ y)) ^ 2 ≤ q * ((x ⬝ᵥ x) * (y ⬝ᵥ y))) (y : ι → ℝ) :
    (B *ᵥ y) ⬝ᵥ (B *ᵥ y) ≤ q * (y ⬝ᵥ y) := by
  let d := (B *ᵥ y) ⬝ᵥ (B *ᵥ y)
  by_cases hd : d = 0
  · change d ≤ _
    rw [hd]
    exact mul_nonneg hq (dot_self_nonneg y)
  have hp : 0 < d := lt_of_le_of_ne (dot_self_nonneg (B *ᵥ y)) (Ne.symm hd)
  have hs : d*d ≤ d * (q * (y ⬝ᵥ y)) := by
    simpa only [d, pow_two, mul_left_comm q] using h (B *ᵥ y) y
  exact le_of_mul_le_mul_left hs hp

private theorem dot_relabel {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (x y : κ → ℝ) : (x ∘ e) ⬝ᵥ (y ∘ e) = x ⬝ᵥ y :=
  Equiv.sum_comp e fun i => x i * y i

private theorem reindexed_pairing (e : I5 ≃ Fin 5) (T : Matrix (Fin 5) (Fin 5) ℝ)
    (x y : I5 → ℝ) :
    x ⬝ᵥ (reindex e.symm e.symm T *ᵥ y) =
      (x ∘ e.symm) ⬝ᵥ (T *ᵥ (y ∘ e.symm)) := by
  have hmul : reindex e.symm e.symm T *ᵥ y = (T *ᵥ (y ∘ e.symm)) ∘ e := by
    ext i
    change ∑ j : I5, T (e i) (e j) * y j = ∑ j : Fin 5, T (e i) j * y (e.symm j)
    simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp e (fun j => T (e i) j * y (e.symm j))
  rw [hmul, ← dot_relabel e (x ∘ e.symm)]
  have hx : (x ∘ e.symm) ∘ e = x := funext fun i => by simp
  rw [hx]

/-- A singular unit in the top-four modes fixes one common orthogonal input and output
alignment, preserving the product cap and the registered energy. -/
private theorem common_alignment_exists : CommonAlignmentObligation := by
  intro A hcap henergy
  let C := (WithLp.linearEquiv 2 ℝ (V 5)).symm
  let u : CoefficientSpace := C (Pi.single 0 1)
  let v : CoefficientSpace := C (Pi.single 1 1)
  have hC (z : V 5) : ‖C z‖ ^ 2 = z ⬝ᵥ z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
    rfl
  have hu : ‖u‖ = 1 := by
    have h : ‖u‖ ^ 2 = 1 := (hC _).trans (by simp)
    nlinarith [norm_nonneg u]
  have hv : ‖v‖ = 1 := by
    have h : ‖v‖ ^ 2 = 1 := (hC _).trans (by simp)
    nlinarith [norm_nonneg v]
  have huv : ⟪u,v⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change Pi.single (1 : Fin 5) (1 : ℝ) ⬝ᵥ Pi.single 0 1 = 0
    simp
  obtain ⟨a, b, hz, hd⟩ :=
    RealFiveByFiveLeadingSpectrum.singular_unit_in_orthonormal_plane
      (by decide : Odd (Fintype.card (Fin 5))) A u v hu hv huv
  let z := a • u + b • v
  have hz4 : z (Fin.last 4) = 0 := by
    change a * (Pi.single 0 1 : V 5) (Fin.last 4) + b * (Pi.single 1 1 : V 5) (Fin.last 4) = 0
    simp
  obtain ⟨L, R, j, hLR⟩ := diagonal_of_singular_energy (A z)
    (contraction_of_squared_pairing _ (hcap z hz)) hd (henergy z hz hz4)
  let e₀ : I5 ≃ Fin 5 := (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans
    finSumFinEquiv
  let e := e₀.trans (Equiv.swap (e₀ (.inr ())) j)
  have hej : e (.inr ()) = j := by
    change Equiv.swap (e₀ (.inr ())) j (e₀ (.inr ())) = j
    exact Equiv.swap_apply_left _ _
  let T := mulRightLinearMap (Fin 5) ℝ R.val ∘ₗ
    mulLeftLinearMap (Fin 5) ℝ L.valᵀ ∘ₗ A ∘ₗ C.toLinearMap
  let P := (reindexLinearEquiv ℝ ℝ e.symm e.symm).toLinearMap ∘ₗ T
  have hP (x : V 5) : P x = reindex e.symm e.symm (L.valᵀ * A (C x) * R.val) := rfl
  have hrev (x : V 5) : reindex e e (P x) = L.valᵀ * A (C x) * R.val := by
    rw [hP]
    ext i k
    change (L.valᵀ * A (C x) * R.val) (e (e.symm i)) (e (e.symm k)) = _
    simp
  have henergy' (x : V 5) : energy (reindex e e (P x)) = energy (A (C x)) := by
    rw [hrev, energy_eq_trace, energy_eq_trace, common_frobenius_pairing L R]
  have hpair (x : V 5) (r s : I5 → ℝ) :
      (r ⬝ᵥ (P x *ᵥ s)) ^ 2 ≤ (x ⬝ᵥ x) * ((r ⬝ᵥ r) * (s ⬝ᵥ s)) := by
    let r' := r ∘ e.symm
    let s' := s ∘ e.symm
    rw [hP, reindexed_pairing]
    change (r' ⬝ᵥ (L.valᵀ * A (C x) * R.val) *ᵥ s') ^ 2 ≤ _
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
    have h := homogeneous_product_cap A hcap (C x) (L.val *ᵥ r') (R.val *ᵥ s')
    rw [hC, RealFiveByFiveLeadingSpectrum.dot_mulVec_mulVec,
      RealFiveByFiveLeadingSpectrum.dot_mulVec_mulVec,
      (mem_orthogonalGroup_iff' _ _).mp L.property,
      (mem_orthogonalGroup_iff' _ _).mp R.property, one_mulVec, one_mulVec,
      dot_relabel e.symm r r, dot_relabel e.symm s s] at h
    rwa [dotProduct_comm]
  refine ⟨{ e := e, coeff := C, norm_sq := hC, left := L, right := R, pencil := P,
            aligned := hrev, energy_eq := henergy'
            cap := (fun x => cap_of_pairing _ _ (dot_self_nonneg x) (hpair x)),
            cap_transpose := ?_, reference := C.symm z, reference_unit := ?_,
            reference_top_four := ?_, reference_block := ?_ }⟩
  · intro x
    apply cap_of_pairing _ _ (dot_self_nonneg x)
    intro r s
    rw [dotProduct_transpose_mulVec, mul_comm (r ⬝ᵥ r)]
    exact hpair x s r
  · rw [← hC, LinearEquiv.apply_symm_apply, hz, one_pow]
  · rw [LinearEquiv.apply_symm_apply]
    exact hz4
  · rw [hP, LinearEquiv.apply_symm_apply, hLR]
    ext i k
    have ha (r : I5) : e r = j ↔ r = .inr () := by
      nth_rw 1 [← hej]
      exact e.injective.eq_iff
    change (diagonal (fun r : Fin 5 => if r = j then (0 : ℝ) else 1)) (e i) (e k) =
      pureBlock 1 i k
    simp only [diagonal_apply, e.injective.eq_iff, ha]
    rcases i with i | i <;> rcases k with k | k
    · simp [pureBlock, one_apply]
    · simp [pureBlock]
    · simp [pureBlock]
    · cases i; cases k; simp [pureBlock]

/-- The exact aligned theorem gives the raw-pencil energy conclusion once the common
alignment has been constructed. -/
private theorem raw_pencil_energy_le_two_of_alignment
    (halign : CommonAlignmentObligation)
    (A : RawPencil) (hcap : UnitProductCap A) (henergy : TopFourEnergy A) :
    ∃ z : CoefficientSpace, ‖z‖ = 1 ∧ energy (A z) ≤ 2 := by
  obtain ⟨w⟩ := halign A hcap henergy
  obtain ⟨p, hp, hperp, hcorner, htop⟩ := transverse_plane_exists A w
  have hnorm (z : V 5) (hz : z ⬝ᵥ z = 1) : ‖w.coeff z‖ = 1 := by
    have hs := (w.norm_sq z).trans hz
    nlinarith [norm_nonneg (w.coeff z)]
  obtain ⟨z, hz, _, he⟩ := aligned_pencil_rigidity w.e w.pencil w.cap w.cap_transpose
    w.reference w.reference_unit w.reference_block p hp hperp hcorner fun u hu => by
      rw [w.energy_eq]
      exact henergy _ (hnorm _ ((hp u u).trans hu)) (htop u)
  exact ⟨w.coeff z, hnorm z hz, (w.energy_eq z) ▸ he⟩

/-- The registered G factor and ordered Rayleigh readout transfer the conditional
pencil result to the original raw PSD Gram. -/
private theorem raw_product_bounded_fifth_le_two_of_alignment
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (halign : CommonAlignmentObligation) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    4 ≤ l 3 → l 4 ≤ 2 := by
  classical
  let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
    (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
  change 4 ≤ l 3 → l 4 ≤ 2
  intro hfour
  obtain ⟨_, G, _, _, hG, hnorm⟩ :=
    exists_rectangular_prefix_factors (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) B hB hbound
  change G * Gᵀ = diagonal l at hG
  have hl : Antitone l := fun _ _ h => hB.isHermitian.eigenvalues₀_antitone h
  have henergy (z : EuclideanSpace ℝ (Fin 5)) :
      energy (gramSlice G z) = ∑ i : Fin 5, l i * z i ^ 2 := by
    rw [energy_eq_trace]
    change ((rectangularGramSlice G z)ᵀ * rectangularGramSlice G z).trace = _
    rw [slice_trace, hG]
    unfold dotProduct
    exact Finset.sum_congr rfl fun i _ => by
      rw [mulVec_diagonal]
      ring
  have hn (z : EuclideanSpace ℝ (Fin 5)) (hz : ‖z‖ = 1) : ∑ i : Fin 5, z i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hz, one_pow]
  have hpair (z : EuclideanSpace ℝ (Fin 5)) (hz : ‖z‖ = 1) (x y : Fin 5 → ℝ) :
      (x ⬝ᵥ (gramSlice G z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [slice_pairing]
    have h := abs_real_inner_le_norm z
      (WithLp.toLp 2 (G *ᵥ productVector x y) : EuclideanSpace ℝ (Fin 5))
    rw [hz, one_mul] at h
    have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq] at hs
    exact hs.trans (by simpa only [pow_two, dotProduct] using hnorm x y)
  obtain ⟨z, hz, he⟩ := raw_pencil_energy_le_two_of_alignment halign (gramSlice G) hpair
    (fun x hx hx0 => by
    rw [henergy, ← mul_one (4 : ℝ), ← hn x hx, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = Fin.last 4
    · rw [hi, hx0]; norm_num
    · have hi3 : i ≤ (3 : Fin 5) := by
        have hb := i.isLt
        have hne : i.val ≠ 4 := fun h => hi (Fin.ext h)
        change i.val ≤ 3
        omega
      exact mul_le_mul_of_nonneg_right (hfour.trans (hl hi3)) (sq_nonneg _))
  apply le_trans _ he
  rw [henergy, ← mul_one (l 4), ← hn z hz, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hl (Fin.le_last i)) (sq_nonneg _)

/-- A real raw PSD Gram with the unit product cap has fifth-largest eigenvalue at
most two whenever its fourth-largest eigenvalue is at least four. -/
theorem raw_product_bounded_five_by_five_fifth_eigenvalue_le_two_of_fourth_ge_four
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    4 ≤ l 3 → l 4 ≤ 2 :=
  raw_product_bounded_fifth_le_two_of_alignment B hB hbound common_alignment_exists

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity
