/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveMiddleFifthBound
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: A strict fifth-eigenvalue bound under the four-mode deficit budget. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAdaptedFrame
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveMiddleFifthBound

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAdaptedFrame

section

open Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace MatrixOrder Matrix.Norms.Frobenius
open RealFiveByFiveAdaptedFrame.ExactFifthBound
  (firstBlockProjection trace_isotropic_skew_gram)

local notation "E₅" => EuclideanSpace ℝ (Fin 5)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem trace_abs_conjugation (B U : M₄) (hU : Uᵀ * U = 1) :
    (CFC.abs (U * B * Uᵀ)).trace = (CFC.abs B).trace := by
  have hP : (U * CFC.abs B * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.mp (CFC.abs_nonneg B)).mul_mul_conjTranspose_same U
  have hB : CFC.abs B * CFC.abs B = Bᵀ * B := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      CFC.abs_mul_abs B
  have hSq :
      (U * CFC.abs B * Uᵀ) * (U * CFC.abs B * Uᵀ) =
        (U * B * Uᵀ)ᵀ * (U * B * Uᵀ) := by
    calc
      _ = U * (CFC.abs B * (Uᵀ * U) * CFC.abs B) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, mul_one, hB, SkewBlock.gram_conjugation _ _ hU]
  have hs : CFC.abs (U * B * Uᵀ) = U * CFC.abs B * Uᵀ := by
    change CFC.sqrt (star (U * B * Uᵀ) * (U * B * Uᵀ)) = _
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact CFC.sqrt_unique hSq hP.nonneg
  rw [hs, SkewBlock.trace_orthogonal_conjugation _ _ hU]

/-- The exact fifth bound at the adapted isotropic slice. The trace split,
symmetric estimates, and full-pencil energy comparison are geometric inputs. -/
private theorem fifth_lt_of_adapted_covariance
    (a z : E₅) (hz : ‖z‖ = 1) (A : E₅ →ₗ[ℝ] M₄)
    (d : Fin 4 → ℝ) (hd₀ : ∀ j, 0 ≤ d j) (hd₁ : ∀ j, d j ≤ 1)
    (W : Submodule ℝ E₄)
    (b c : E₄) (hbW : b ∈ W) (hcW : c ∈ W)
    (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4) (U : M₄) (hU : Uᵀ * U = 1)
    (L R : M₂) (hR : Rᵀ = -R) (v fifth : ℝ)
    (hcap : ∀ (q : E₅) (x : E₄), ‖(A q).toEuclideanLin x‖ ≤ ‖q‖ * ‖x‖) :
    let u : ℝ := ∑ j, (1 - d j ^ 2)
    let f := u / (1 - u)
    let S (q : E₅) := (1 / 2 : ℝ) • (A q + (A q)ᵀ)
    let K := PolarCommuting.skewPart A
    let C := (K z)ᵀ * K z + S z * S z + vecMulVec b.ofLp b.ofLp + vecMulVec c.ofLp c.ofLp
    let P : M₄ := Matrix.toEuclideanLin.symm W.starProjection.toLinearMap
    let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks 0 (-Lᵀ) L R
    u ≤ 1 / 16 → v ≤ 3 / 16 - 2 * u →
    (P * C).trace ≤ 2 + Real.sqrt u + u →
    K z = U * reindex e e B * Uᵀ →
    1 - P = U * reindex e e firstBlockProjection * Uᵀ →
    C.trace = 4 - v →
    (∀ m : ℝ, B.toEuclideanLin.singularValues 2 = m →
      SkewBlock.frobSq (S z) ≤ f * (1 - m ^ 2)) →
    (∀ w : E₅, ‖w‖ = 1 → ⟪a, w⟫_ℝ = 0 →
      SkewBlock.frobSq (S w) ≤ f ∧ fifth ≤ 2 + SkewBlock.frobSq (S w) + ‖K w‖ ^ 2) →
    fifth < (88013 : ℝ) / 30000 := by
  intro u f S K C P B hu hv hcov hblock hproj htotal hsym henergy
  obtain ⟨hBcap, hLcap⟩ := RetainedSkew.singular_caps_of_adapted_slice z hz A hcap e U hU L R hblock
  have hu₀ : 0 ≤ u := by
    apply Finset.sum_nonneg
    intro j _
    have hj := (sq_le_sq₀ (hd₀ j) zero_le_one).mpr (hd₁ j)
    nlinarith only [hj]
  have hden : 0 < 1 - u := by linarith
  have hf₀ : 0 ≤ f := div_nonneg hu₀ hden.le
  have hf : f ≤ 1 / 15 := by
    change u / (1 - u) ≤ _
    apply (div_le_iff₀ hden).mpr
    linarith
  have hPmap : P.toEuclideanLin = W.starProjection.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have hPt : Pᵀ = P := by
    apply Matrix.toEuclideanLin.injective
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      hPmap, W.starProjection_isSymmetric.adjoint_eq]
  have hPP : P * P = P := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, hPmap]
    apply LinearMap.ext
    intro x
    exact W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x)
  have hfix (x : E₄) (hx : x ∈ W) : P *ᵥ x.ofLp = x.ofLp := by
    have h : P.toEuclideanLin x = x := by
      rw [hPmap]
      exact W.starProjection_eq_self_iff.mpr hx
    exact congrArg WithLp.ofLp h
  have hSt : (S z)ᵀ = S z := by
    simp [S, transpose_smul, transpose_add, add_comm]
  have hBskew : Bᵀ = -B := by
    simp [B, fromBlocks_transpose, fromBlocks_neg, hR]
  obtain ⟨M, m, Q, hm, hmM, hQ, hcanon⟩ :=
    SkewPlane.exists_orthogonal_canonical_four B hBskew
  have ⟨hMval, _, hmval, _⟩ := SkewBlock.paired_singularValues B Q M m hQ hcanon hm hmM
  have hM : M ≤ 1 := hMval ▸ hBcap
  have hLcap₁ : L.toEuclideanLin.singularValues 1 ≤ 1 :=
    (L.toEuclideanLin.singularValues_antitone (by decide : (0 : ℕ) ≤ 1)).trans hLcap
  obtain ⟨ht₀, hmdef, _, hpolar⟩ :=
    SkewBlock.deficit_and_polar_sum L R Q M m hQ hcanon hm hmM hM hLcap hLcap₁
  let t := 2 - (L.toEuclideanLin.singularValues 0) ^ 2 -
    (L.toEuclideanLin.singularValues 1) ^ 2
  change 0 ≤ t at ht₀
  change 1 - m ^ 2 ≤ t at hmdef
  have hLenergy := (SkewBlock.frobSq_det_of_singularValues L).1
  have hskew := trace_isotropic_skew_gram e U hU _ _ L R hblock hproj
  have hskew' : ((1 - P) * ((K z)ᵀ * K z)).trace = 2 - t := by
    rw [hskew, hLenergy]
    dsimp only [t]
    ring
  have hsplit := IsotropicBudget.trace_split (K z) (S z) P b.ofLp c.ofLp t
    hPt hPP hSt (hfix b hbW) (hfix c hcW) hskew'
  change C.trace = (P * C).trace + (2 - t) + SkewBlock.frobSq (S z * (1 - P)) at hsplit
  have ht_exact : t ≤ v + Real.sqrt u + u + SkewBlock.frobSq (S z * (1 - P)) := by
    linarith only [htotal, hsplit, hcov]
  have ht_split : t ≤ v + Real.sqrt u + u + SkewBlock.frobSq (S z) :=
    ht_exact.trans (add_le_add_right (IsotropicBudget.projected_frobSq_le (S z) P hPt hPP hSt) _)
  have hq₀ := Real.sqrt_nonneg u
  have hq₂ := Real.sq_sqrt hu₀
  have hq : Real.sqrt u ≤ 1 / 4 := by
    apply (sq_le_sq₀ hq₀ (by norm_num)).mp
    rw [hq₂]
    norm_num
    exact hu
  have hnumer : v + Real.sqrt u + u ≤ 3 / 8 := by
    have hh : 0 ≤ (1 / 4 - Real.sqrt u) * (1 - 1 / 4 - Real.sqrt u) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hh, hq₂, hv]
  have ht_le : t ≤ 45 / 112 := by
    linarith only [ht_split, hnumer, hsym m hmval,
      mul_le_mul_of_nonneg_left hmdef hf₀, mul_le_mul_of_nonneg_right hf ht₀]
  have hmpos : 0 < m := by
    by_contra! h
    have hmzero : m = 0 := le_antisymm h hm
    rw [hmzero] at hmdef
    linarith
  have hKunit : IsUnit (K z) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [hblock, SkewBlock.det_orthogonal_conjugation _ _ hU, Matrix.det_reindex_self,
      (SkewBlock.frobSq_det_of_canonical B Q M m hQ hcanon).2]
    exact ne_of_gt (mul_pos (pow_pos (hmpos.trans_le hmM) 2) (pow_pos hmpos 2))
  obtain ⟨_, w, _, _, _, hw, haw, _, _, _, hwK⟩ :=
    PolarCommuting.exists_polar_unit_commuting_with_bessel_bound a z hz A hKunit hcap
  have htrace := SkewPlane.trace_abs_block_transfer e L R hR
  change (CFC.abs (reindex e e B)).trace ^ 2 / 4 =
    (L.toEuclideanLin.singularValues 0 + L.toEuclideanLin.singularValues 1) ^ 2 +
      SkewBlock.frobSq R / 2 at htrace
  have hRpos : 0 ≤ SkewBlock.frobSq R :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbudget : (1 + Real.sqrt (1 - t)) ^ 2 ≤ (CFC.abs (K z)).trace ^ 2 / 4 := by
    rw [hblock, trace_abs_conjugation _ _ hU, htrace]
    have hlow := hpolar (by change t ≤ 1; linarith)
    linarith only [hlow, hRpos]
  have hsqrt : (77 : ℝ) / 100 < Real.sqrt (1 - t) := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by linarith)]
    linarith
  have hstrict : ((177 : ℝ) / 100) ^ 2 < (1 + Real.sqrt (1 - t)) ^ 2 :=
    (sq_lt_sq₀ (by norm_num) (by positivity)).mpr (by linarith)
  obtain ⟨hwS, hwFifth⟩ := henergy w hw haw
  linarith only [hwS, hwFifth, hwK, hf, hbudget, hstrict]

end

section

open Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius

open RealFiveByFiveAlignedCovariance
open RealFiveByFiveAdaptedFrame.IsotropicBudget

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "E₅" => EuclideanSpace ℝ (Fin 5)
local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "Four" => Fin 2 ⊕ Fin 2

private theorem pad_unit (z : E₄) (hz : ‖z‖ = 1) : ‖pad z‖ = 1 := by
  have h : ‖pad z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    change (∑ i : Fin 4, (@Fin.snoc 4 (fun _ => ℝ) z.ofLp 0 i.castSucc) ^ 2) +
      (@Fin.snoc 4 (fun _ => ℝ) z.ofLp 0 (Fin.last 4)) ^ 2 = 1
    rw [Fin.snoc_last, zero_pow (by decide : 2 ≠ 0), add_zero]
    simp only [Fin.snoc_castSucc]
    rw [← EuclideanSpace.real_norm_sq_eq, hz, one_pow]
  nlinarith only [h, norm_nonneg (pad z)]

private theorem fifth_lt_of_frame
    {G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ} {l : Fin 5 → ℝ}
    (F : Frame G l) (hl : Antitone l) (htop : l 0 ≤ 4)
    (hbudget : (4 - l 1) + (4 - l 2) + (4 - l 3) ≤ 3 / 16) :
    let u := ∑ j, (1 - F.d j ^ 2)
    let f := u / (1 - u)
    (∀ w : E₅, ‖w‖ = 1 → ⟪F.a, w⟫_ℝ = 0 →
      SkewBlock.frobSq (sym (top (F.pencil w))) ≤ f) →
    (∀ z ∈ F.plane, ‖z‖ = 1 →
      ∀ (e : Four ≃ Fin 4) (U : M₄) (B : Matrix Four Four ℝ), Uᵀ * U = 1 → Bᵀ = -B →
      skew (top (F.pencil (pad z))) = U * reindex e e B * Uᵀ →
      ∀ m : ℝ, B.toEuclideanLin.singularValues 2 = m →
        SkewBlock.frobSq (sym (top (F.pencil (pad z)))) ≤ f * (1 - m ^ 2)) →
    l 4 < (88013 : ℝ) / 30000 := by
  intro u f hsym hsymz
  obtain ⟨z, hzP, hz, V, hV, hW, hb, hc, hiso, hcov⟩ := F.exists_isotropic_covariance
  let B := F.pencil (pad z)
  let X := top B
  let A := retained.comp F.pencil
  let v := 4 - (Bᵀ * B).trace
  have hz' := pad_unit z hz
  obtain ⟨e, U, L, R, hU, hR, hblock, hproj⟩ :=
    exists_adapted_basis V hV hW (skew X) (skew_transpose X) hiso
  have hv : v ≤ 3 / 16 - 2 * u := (F.transverse_defect hl htop hbudget z hz).2
  have hcap (q : E₅) (x : E₄) : ‖(A q).toEuclideanLin x‖ ≤ ‖q‖ * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow]
    exact retained_cap _ _ (F.cap q) x
  refine fifth_lt_of_adapted_covariance F.a (pad z) hz' A F.d
    (fun i => (F.d_pos i).le) F.d_le_one Vᗮ (border B) (border Bᵀ) hb hc
    e U hU L R hR v (l 4) hcap F.defect_le hv hcov hblock hproj ?_ ?_ ?_
  · have he := trace_covariance B
    dsimp only at he
    have hzB : B (.inr ()) (.inr ()) = 0 := F.plane_corner z hzP
    rw [hzB, zero_pow (by decide : 2 ≠ 0), add_zero] at he
    change _ = 4 - (4 - (Bᵀ * B).trace)
    rw [sub_sub_cancel]
    exact he.symm
  · have hskew : (fromBlocks 0 (-Lᵀ) L R)ᵀ = -fromBlocks 0 (-Lᵀ) L R := by
      simp [fromBlocks_transpose, fromBlocks_neg, hR]
    exact hsymz z hzP hz e U _ hU hskew hblock
  · intro w hw haw
    exact ⟨hsym w hw haw, weighted_energy_comparison F hl w hw⟩

/-- The exact ceiling for a genuine common aligned frame. -/
private theorem fifth_lt_of_aligned_frame
    {G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ} {l : Fin 5 → ℝ}
    (F : Frame G l) (hl : Antitone l) (htop : l 0 ≤ 4)
    (hbudget : (4 - l 1) + (4 - l 2) + (4 - l 3) ≤ 3 / 16) :
    l 4 < (88013 : ℝ) / 30000 := by
  apply fifth_lt_of_frame F hl htop hbudget
  · intro w hw haw
    have h := symmetric_from_frame F w hw haw 0
      (fun x _ => dotProduct_star_self_nonneg _)
    simpa only [sub_zero, mul_one] using h
  · intro z hzP hz e U B hU hB hblock m hm
    exact symmetric_from_frame F (pad z) (pad_unit z hz) (F.plane_orth z hzP) (m ^ 2)
      (skew_floor_of_adapted _ e U hU B hB hblock m hm)

/-- The quantitative ceiling at the original leading-factor interface. -/
theorem fifth_lt_of_leading_factor
    (G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ) (l : Fin 5 → ℝ)
    (hl : Antitone l) (hG : G * Gᵀ = diagonal l)
    (hcap : ∀ z : E₅, ‖z‖ = 1 → ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.gramSlice G z *ᵥ y)) ^ 2
        ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (htop : l 0 ≤ 4)
    (hbudget : (4 - l 1) + (4 - l 2) + (4 - l 3) ≤ 3 / 16) :
    l 4 < (88013 : ℝ) / 30000 := by
  have h12 := hl (show (1 : Fin 5) ≤ 2 by decide)
  have h13 := hl (show (1 : Fin 5) ≤ 3 by decide)
  have hlower : (63 : ℝ) / 16 ≤ l 1 := by linarith only [h12, h13, hbudget]
  obtain ⟨F⟩ := exists_frame G l hl hG hlower hcap
  exact fifth_lt_of_aligned_frame F hl htop hbudget

end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveMiddleFifthBound
