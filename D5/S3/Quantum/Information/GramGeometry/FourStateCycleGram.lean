/- GID: D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/FourStateCycleGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact phase feasibility and least realization dimension of the four-state overlap cycle. -/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # The Gram matrix of a four-state overlap cycle

Use the paired ordering `(0, 1, 2, 3)` with opposite pairs `(0, 1)` and `(2, 3)`.
The oriented cycle is `0 → 2 → 1 → 3 → 0`.

Chien and Waldron (arXiv:1312.5393, Example 2.5 and Sections 3–4) give the
cycle ambiguity, cycle-product invariants, and spanning-tree reconstruction.
Reff (Theorem 5.1) gives the spectrum of a unit gain cycle, which applies to the equal-modulus
case after scaling and adding the identity. Here the weighted four-cycle
is resolved jointly in its moduli, phase, and realization dimension.
-/

namespace D5.S3.Quantum.Information.GramGeometry.FourStateCycleGram

open Matrix
open scoped ComplexOrder MatrixOrder

private noncomputable def cross (a b c d : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, (d : ℂ) * star z; b, c]

/-- Four-state Gram matrix in the paired ordering. -/
noncomputable def cycleGram (a b c d : ℝ) (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, a, (d : ℂ) * star z;
     0, 1, b, c;
     a, b, 1, 0;
     (d : ℂ) * z, c, 0, 1]

/-- The product of overlaps around the oriented cycle. -/
def cycleProduct (G : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  G 0 2 * G 2 1 * G 1 3 * G 3 0

/-- The exact upper bound on the real part of the unit phase. -/
noncomputable def phaseThreshold (a b c d : ℝ) : ℝ :=
  ((1 - a ^ 2 - b ^ 2) * (1 - c ^ 2 - d ^ 2) - (a * d) ^ 2 - (b * c) ^ 2) /
    (2 * a * b * c * d)

private noncomputable def residual (x y : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ), -w; -star w, (y : ℂ)]

private theorem block_form (a b c d : ℝ) (z : ℂ) :
    (cycleGram a b c d z).submatrix (finSumFinEquiv (m := 2) (n := 2))
        finSumFinEquiv =
      fromBlocks 1 (cross a b c d z) (cross a b c d z)ᴴ 1 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [cycleGram, cross, finSumFinEquiv]

private theorem residual_det (x y : ℝ) (w : ℂ) :
    (residual x y w).det = ((x * y - ‖w‖ ^ 2 : ℝ) : ℂ) := by
  simp [residual, det_fin_two, Complex.mul_conj', pow_two]

private theorem residual_psd (x y : ℝ) (w : ℂ) :
    (residual x y w).PosSemidef ↔ 0 ≤ x ∧ 0 ≤ y ∧ ‖w‖ ^ 2 ≤ x * y := by
  constructor
  · intro h
    have hx := h.diag_nonneg (i := 0)
    have hy := h.diag_nonneg (i := 1)
    have hd := h.det_nonneg
    rw [residual_det] at hd
    exact ⟨by simpa [residual] using hx, by simpa [residual] using hy,
      sub_nonneg.mp (by exact_mod_cast hd)⟩
  · rintro ⟨hx, hy, hd⟩
    have H : (residual x y w).IsHermitian := by
      apply IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [residual]
    have hdet := H.det_eq_prod_eigenvalues
    rw [residual_det, Fin.prod_univ_two] at hdet
    have htrace := H.trace_eq_sum_eigenvalues
    rw [trace_fin_two, Fin.sum_univ_two] at htrace
    have ht : x + y = H.eigenvalues 0 + H.eigenvalues 1 := by
      exact by simpa [residual] using congrArg Complex.re htrace
    have hp : x * y - ‖w‖ ^ 2 = H.eigenvalues 0 * H.eigenvalues 1 :=
      by simpa [← Complex.ofReal_pow, Complex.mul_re] using congrArg Complex.re hdet
    have hs : 0 ≤ H.eigenvalues 0 + H.eigenvalues 1 := by linarith
    have hm : 0 ≤ H.eigenvalues 0 * H.eigenvalues 1 := by linarith
    apply H.posSemidef_iff_eigenvalues_nonneg.mpr
    have h0 : 0 ≤ H.eigenvalues 0 := le_of_not_gt fun hn =>
      (not_lt_of_ge hm) (mul_neg_of_neg_of_pos hn (by linarith))
    have h1 : 0 ≤ H.eigenvalues 1 := le_of_not_gt fun hn =>
      (not_lt_of_ge hm) (mul_neg_of_pos_of_neg (by linarith) hn)
    intro i
    fin_cases i
    · exact h0
    · exact h1

private theorem normSq_unit {z : ℂ} (hz : ‖z‖ = 1) : Complex.normSq z = 1 := by
  simp [Complex.normSq_eq_norm_sq, hz]

private theorem mul_star_unit {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  simpa [Complex.star_def, hz] using Complex.mul_conj' z

private theorem schur_eq (a b c d : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    1 - (cross a b c d z)ᴴ * cross a b c d z =
      residual (1 - a ^ 2 - b ^ 2) (1 - c ^ 2 - d ^ 2)
        (((a * d : ℝ) : ℂ) * star z + (b * c : ℝ)) := by
  have hu := mul_star_unit hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cross, residual, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  · ring
  · ring
  · ring
  · simp only [Complex.star_def] at hu ⊢
    linear_combination -(d : ℂ)^2 * hu

private theorem squared_offDiagonal (p q : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(p : ℂ) * star z + q‖ ^ 2 = p ^ 2 + q ^ 2 + 2 * p * q * z.re := by
  rw [Complex.sq_norm]
  have hu := normSq_unit hz
  rw [Complex.normSq_apply] at hu ⊢
  simp [Complex.mul_re, Complex.mul_im, pow_two] at hu ⊢
  linear_combination p ^ 2 * hu

private theorem gap_psd (a b c d : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (cycleGram a b c d z).PosSemidef ↔
      0 ≤ 1 - a ^ 2 - b ^ 2 ∧ 0 ≤ 1 - c ^ 2 - d ^ 2 ∧
      ‖((a * d : ℝ) : ℂ) * star z + (b * c : ℝ)‖ ^ 2 ≤
        (1 - a ^ 2 - b ^ 2) * (1 - c ^ 2 - d ^ 2) := by
  rw [← posSemidef_submatrix_equiv (finSumFinEquiv (m := 2) (n := 2)), block_form]
  let : Invertible (1 : Matrix (Fin 2) (Fin 2) ℂ) := invertibleOne
  have hs := PosDef.fromBlocks₁₁ (cross a b c d z) 1
    (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef)
  simpa only [inv_one, Matrix.mul_one, schur_eq a b c d hz, residual_psd] using hs

/-- Feasibility at fixed phase is the two column bounds and the closed-form threshold. -/
theorem phase_feasible_iff {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {z : ℂ} (hz : ‖z‖ = 1) :
    (cycleGram a b c d z).PosSemidef ↔
      a ^ 2 + b ^ 2 ≤ 1 ∧ c ^ 2 + d ^ 2 ≤ 1 ∧ z.re ≤ phaseThreshold a b c d := by
  rw [gap_psd a b c d hz, squared_offDiagonal _ _ hz]
  have hp : 0 < 2 * a * b * c * d := by positivity
  rw [phaseThreshold, le_div_iff₀ hp]
  constructor <;> rintro ⟨hx, hy, h⟩ <;> exact ⟨by linarith, by linarith, by linarith only [h]⟩

private theorem re_bounds {z : ℂ} (hz : ‖z‖ = 1) : -1 ≤ z.re ∧ z.re ≤ 1 := by
  simpa [hz, abs_le] using Complex.abs_re_le_norm z

private theorem eq_neg_one_iff {z : ℂ} (hz : ‖z‖ = 1) : z.re = -1 ↔ z = -1 := by
  refine ⟨fun hr => ?_, fun h => by simp [h]⟩
  have hu := normSq_unit hz
  rw [Complex.normSq_apply, hr] at hu
  have hi : z.im = 0 := by nlinarith
  exact Complex.ext (by simpa using hr) (by simpa using hi)

/-- A phase can occur exactly when the determinant bound holds at phase `-1`. -/
theorem phase_exists_iff {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    (∃ z : ℂ, ‖z‖ = 1 ∧ (cycleGram a b c d z).PosSemidef) ↔
      a ^ 2 + b ^ 2 ≤ 1 ∧ c ^ 2 + d ^ 2 ≤ 1 ∧
      (a * d - b * c) ^ 2 ≤ (1 - a ^ 2 - b ^ 2) * (1 - c ^ 2 - d ^ 2) := by
  constructor
  · rintro ⟨z, hz, hg⟩
    obtain ⟨hx, hy, hg⟩ := (gap_psd a b c d hz).mp hg
    rw [squared_offDiagonal _ _ hz] at hg
    have h := mul_nonneg (show 0 ≤ 2 * (a * d) * (b * c) by positivity)
      (show 0 ≤ z.re + 1 by linarith [(re_bounds hz).1])
    exact ⟨by linarith, by linarith, by linarith only [h, hg]⟩
  · rintro ⟨hx, hy, hg⟩
    have hz : ‖(-1 : ℂ)‖ = 1 := by simp
    refine ⟨-1, hz, (gap_psd a b c d hz).mpr ⟨by linarith, by linarith, ?_⟩⟩
    rw [squared_offDiagonal _ _ hz]
    simp only [Complex.neg_re, Complex.one_re]
    linarith only [hg]


private theorem rank_block_diag (S : Matrix (Fin 2) (Fin 2) ℂ) :
    (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 S).rank = 2 + S.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin 2) ℂ ℂ
  let A := (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 S).mulVecLin
  have hmap : Submodule.map e.toLinearMap A.range = (⊤ : Submodule ℂ (Fin 2 → ℂ)).prod
      S.mulVecLin.range := by
    have h : e.toLinearMap.comp A = ((LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
        S.mulVecLin).comp e.toLinearMap := by
      apply LinearMap.ext
      intro v
      change e (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 S *ᵥ v) =
        (v ∘ Sum.inl, S *ᵥ (v ∘ Sum.inr))
      simp only [fromBlocks_mulVec, one_mulVec, zero_mulVec, add_zero, zero_add]
      rfl
    rw [← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _ e.range,
      LinearMap.range_prodMap, LinearMap.range_id]
  change Module.finrank ℂ A.range = 2 + S.rank
  rw [(e.ofSubmodules _ _ hmap).finrank_eq, (Submodule.prodEquiv _ _).finrank_eq,
    Module.finrank_prod, finrank_top, Module.finrank_pi, Fintype.card_fin]
  rfl

private theorem rank_schur (a b c d : ℝ) (z : ℂ) :
    (cycleGram a b c d z).rank = 2 + (1 - (cross a b c d z)ᴴ * cross a b c d z).rank := by
  let B := cross a b c d z
  let S := 1 - Bᴴ * B
  let L := fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 Bᴴ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let U := fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) B 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hL : L.det ≠ 0 := by simp [L]
  have hU : U.det ≠ 0 := by simp [U]
  have h : fromBlocks 1 B Bᴴ 1 = L * fromBlocks 1 0 0 S * U := by
    let : Invertible (1 : Matrix (Fin 2) (Fin 2) ℂ) := invertibleOne
    simpa [L, U, S] using fromBlocks_eq_of_invertible₁₁ (1 : Matrix (Fin 2) (Fin 2) ℂ) B Bᴴ 1
  rw [← rank_submatrix (cycleGram a b c d z) (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2)), block_form]
  change (fromBlocks 1 B Bᴴ 1).rank = 2 + S.rank
  rw [h, rank_mul_eq_left_of_det_ne_zero _ _ hU, rank_mul_eq_right_of_det_ne_zero _ _ hL,
    rank_block_diag]

private theorem det_cycleGram (a b c d : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (cycleGram a b c d z).det =
      (((1 - a ^ 2 - b ^ 2) * (1 - c ^ 2 - d ^ 2) -
        ‖((a * d : ℝ) : ℂ) * star z + (b * c : ℝ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← det_submatrix_equiv_self (finSumFinEquiv (m := 2) (n := 2)), block_form,
    det_fromBlocks_one₁₁, schur_eq a b c d hz, residual_det]

private theorem rank_residual {x y : ℝ} {w : ℂ} (h : (residual x y w).PosSemidef) :
    ((residual x y w).rank = 2 ↔ ‖w‖ ^ 2 < x * y) ∧
    ((residual x y w).rank = 1 ↔ ‖w‖ ^ 2 = x * y ∧ (0 < x ∨ 0 < y)) ∧
    ((residual x y w).rank = 0 ↔ x = 0 ∧ y = 0) := by
  classical
  let S := residual x y w
  let E := h.1.eigenvalues
  have hx := (residual_psd x y w).mp h
  have hdet := h.1.det_eq_prod_eigenvalues
  rw [residual_det, Fin.prod_univ_two] at hdet
  have hp : x * y - ‖w‖ ^ 2 = E 0 * E 1 := by
    simpa [E, ← Complex.ofReal_pow, Complex.mul_re] using congrArg Complex.re hdet
  have htrace := h.1.trace_eq_sum_eigenvalues
  rw [trace_fin_two, Fin.sum_univ_two] at htrace
  have ht : x + y = E 0 + E 1 := by simpa [E, residual] using congrArg Complex.re htrace
  have h0 : 0 ≤ E 0 := h.eigenvalues_nonneg 0
  have h1 : 0 ≤ E 1 := h.eigenvalues_nonneg 1
  have hr : S.rank = (if E 0 = 0 then 0 else 1) + (if E 1 = 0 then 0 else 1) := by
    change (residual x y w).rank = _
    rw [h.1.rank_eq_card_non_zero_eigs]
    change Fintype.card {i // E i ≠ 0} = _
    rw [Fintype.card_subtype]
    rw [Finset.card_filter, Fin.sum_univ_two]
    simp only [ne_eq, ite_not]
  change (S.rank = 2 ↔ _) ∧ (S.rank = 1 ↔ _) ∧ (S.rank = 0 ↔ _)
  rw [hr]
  by_cases h0' : E 0 = 0 <;> by_cases h1' : E 1 = 0
  · simp [h0', h1'] at hp ht
    have hxy : x = 0 ∧ y = 0 := ⟨by linarith [hx.1, hx.2.1], by linarith [hx.1, hx.2.1]⟩
    simp [h0', h1', hxy]
  · have hp' : ‖w‖ ^ 2 = x * y := by simp [h0'] at hp; linarith
    have ht' : 0 < x ∨ 0 < y := by
      have : 0 < E 1 := lt_of_le_of_ne h1 (Ne.symm h1')
      by_contra! hn
      simp [h0'] at ht
      linarith [hn.1, hn.2]
    simp [h0', h1', hp', ht']
    exact fun hx' hy' => by simp [h0', hx', hy'] at ht; exact h1' ht.symm
  · have hp' : ‖w‖ ^ 2 = x * y := by simp [h1'] at hp; linarith
    have ht' : 0 < x ∨ 0 < y := by
      have : 0 < E 0 := lt_of_le_of_ne h0 (Ne.symm h0')
      by_contra! hn
      simp [h1'] at ht
      linarith [hn.1, hn.2]
    simp [h0', h1', hp', ht']
    exact fun hx' hy' => by simp [h1', hx', hy'] at ht; exact h0' ht.symm
  · have hp' : ‖w‖ ^ 2 < x * y := by
      have := mul_pos (lt_of_le_of_ne h0 (Ne.symm h0')) (lt_of_le_of_ne h1 (Ne.symm h1'))
      linarith
    simp [h0', h1', hp', hp'.ne]
    exact fun hx' hy' => by rw [hx', hy', zero_mul] at hp'; exact (not_lt_of_ge (sq_nonneg _)) hp'

/-- On the feasible set the determinant and the two residual diagonals classify all ranks. -/
theorem rank_cases {a b c d : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : (cycleGram a b c d z).PosSemidef) :
    let x := 1 - a ^ 2 - b ^ 2
    let y := 1 - c ^ 2 - d ^ 2
    let w := ((a * d : ℝ) : ℂ) * star z + (b * c : ℝ)
    let r := (cycleGram a b c d z).rank
    (r = 4 ↔ ‖w‖ ^ 2 < x * y) ∧
    (r = 3 ↔ ‖w‖ ^ 2 = x * y ∧ (0 < x ∨ 0 < y)) ∧
    (r = 2 ↔ x = 0 ∧ y = 0) ∧ (r = 4 ∨ r = 3 ∨ r = 2) := by
  dsimp only
  have hs := (residual_psd _ _ _).mpr ((gap_psd a b c d hz).mp h)
  obtain ⟨h4, h3, h2⟩ := rank_residual hs
  have hbound := rank_le_width (residual (1 - a ^ 2 - b ^ 2) (1 - c ^ 2 - d ^ 2)
    (((a * d : ℝ) : ℂ) * star z + (b * c : ℝ)))
  rw [rank_schur, schur_eq a b c d hz]
  refine ⟨?_, ?_, ?_, by omega⟩
  · rwa [show ∀ n : ℕ, 2 + n = 4 ↔ n = 2 by omega]
  · rwa [show ∀ n : ℕ, 2 + n = 3 ↔ n = 1 by omega]
  · rwa [show ∀ n : ℕ, 2 + n = 2 ↔ n = 0 by omega]

/-- The rank-two boundary is exactly the alternating moduli with negative unit phase. -/
theorem rank_two_iff {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {z : ℂ} (hz : ‖z‖ = 1) :
    (cycleGram a b c d z).rank = 2 ↔ a = c ∧ b = d ∧ a ^ 2 + b ^ 2 = 1 ∧ z = -1 := by
  rw [rank_schur, schur_eq a b c d hz]
  constructor
  · intro hrank
    let S := residual (1 - a ^ 2 - b ^ 2) (1 - c ^ 2 - d ^ 2)
      (((a * d : ℝ) : ℂ) * star z + (b * c : ℝ))
    have hrank₀ : S.rank = 0 := by
      change 2 + S.rank = 2 at hrank
      omega
    have hrange : S.mulVecLin.range = ⊥ := Submodule.finrank_eq_zero.mp hrank₀
    have hzero : S = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      have hmem : S.mulVecLin (Pi.single j 1) ∈ S.mulVecLin.range := ⟨_, rfl⟩
      rw [hrange, Submodule.mem_bot] at hmem
      rw [Matrix.zero_mulVec]
      exact hmem
    have hx : 1 - a ^ 2 - b ^ 2 = 0 := by
      exact_mod_cast (show ((1 - a ^ 2 - b ^ 2 : ℝ) : ℂ) = 0 from congr_fun₂ hzero 0 0)
    have hy : 1 - c ^ 2 - d ^ 2 = 0 := by
      exact_mod_cast (show ((1 - c ^ 2 - d ^ 2 : ℝ) : ℂ) = 0 from congr_fun₂ hzero 1 1)
    have hoff : ((a * d : ℝ) : ℂ) * star z + (b * c : ℝ) = 0 := by
      apply neg_eq_zero.mp
      exact congr_fun₂ hzero 0 1
    have hw := squared_offDiagonal (a * d) (b * c) hz
    rw [hoff, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hw
    have hm : 0 ≤ 2 * (a * d) * (b * c) * (z.re + 1) :=
      mul_nonneg (by positivity) (by linarith [(re_bounds hz).1])
    have happ : a * d = b * c := by nlinarith only [sq_nonneg (a * d - b * c), hw, hm]
    have hr : z.re = -1 := by
      have hp : 0 < 2 * (a * d) * (b * c) := by positivity
      have hz' : 2 * (a * d) * (b * c) * (z.re + 1) = 0 := by
        nlinarith only [hw, hm, sq_nonneg (a * d - b * c)]
      exact (add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hz').resolve_left hp.ne'))
    have hx' : a ^ 2 + b ^ 2 = 1 := by linarith
    have hy' : c ^ 2 + d ^ 2 = 1 := by linarith
    have he : a ^ 2 = c ^ 2 := by
      calc
        a ^ 2 = a ^ 2 * (c ^ 2 + d ^ 2) := by rw [hy', mul_one]
        _ = c ^ 2 * (a ^ 2 + b ^ 2) := by
          linear_combination congrArg (fun t : ℝ => t ^ 2) happ
        _ = c ^ 2 := by rw [hx', mul_one]
    have hbd : b ^ 2 = d ^ 2 := by linarith
    exact ⟨(sq_eq_sq₀ ha.le hc.le).mp he, (sq_eq_sq₀ hb.le hd.le).mp hbd, hx',
      (eq_neg_one_iff hz).mp hr⟩
  · rintro ⟨rfl, rfl, hn, rfl⟩
    have hdiag : 1 - a ^ 2 - b ^ 2 = 0 := by linarith
    have hoff : ((a * b : ℝ) : ℂ) * star (-1 : ℂ) + (b * a : ℝ) = 0 := by
      simp [mul_comm a b]
    rw [hdiag, hoff, show residual 0 0 0 = 0 by ext i j; fin_cases i <;>
      fin_cases j <;> simp [residual], rank_zero]

private theorem gram_factor {n : ℕ} (V : Matrix (Fin n) (Fin 4) ℂ) :
    gram ℂ (fun j => WithLp.toLp 2 (V.col j)) = Vᴴ * V := by
  rw [Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin n) ℂ)]
  congr 2

private theorem gram_realization {G : Matrix (Fin 4) (Fin 4) ℂ} {n : ℕ} :
    (∃ v : Fin 4 → EuclideanSpace ℂ (Fin n), gram ℂ v = G) ↔ G.PosSemidef ∧ G.rank ≤ n := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨posSemidef_gram ℂ v, ?_⟩
    rw [gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin n) ℂ), rank_conjTranspose_mul_self]
    exact rank_le_height _
  · rintro ⟨hG, hn⟩
    obtain ⟨A, hA⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := G)).mp hG.nonneg
    change G = Aᴴ * A at hA
    let S := Submodule.span ℂ (Set.range A.col)
    let E := S.comap (WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).toLinearMap
    have hE : Module.finrank ℂ E = G.rank := by
      rw [hA, rank_conjTranspose_mul_self, rank_eq_finrank_span_cols]
      exact ((WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).ofSubmodules E S
        (Submodule.map_comap_eq_of_surjective
          (WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).surjective S)).finrank_eq
    let v : Fin 4 → E := fun j => ⟨WithLp.toLp 2 (A.col j), Submodule.subset_span ⟨j, rfl⟩⟩
    have hv : gram ℂ v = G := (gram_factor A).trans hA.symm
    let b := (stdOrthonormalBasis ℂ E).reindex (finCongr hE)
    let W : Matrix (Fin G.rank) (Fin 4) ℂ := of fun i j => (b.repr (v j)).ofLp i
    have hW : Wᴴ * W = G := (gram_eq_conjTranspose_mul b v).symm.trans hv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    let U : Matrix (Fin (G.rank + k)) (Fin 4) ℂ :=
      of fun i j => Fin.addCases (W.col j) (fun _ => 0) i
    refine ⟨fun j => WithLp.toLp 2 (U.col j), (gram_factor U).trans ?_⟩
    refine Eq.trans (show Uᴴ * U = Wᴴ * W from ?_) hW
    ext i j
    simp [Matrix.mul_apply, U, Fin.sum_univ_add]

/-- Realization by four labeled unit states in complex dimension `n`. -/
theorem normal_realization_iff {a b c d : ℝ} {z : ℂ} {n : ℕ} :
    (∃ v : Fin 4 → EuclideanSpace ℂ (Fin n), (∀ i, ‖v i‖ = 1) ∧
      gram ℂ v = cycleGram a b c d z) ↔
    (cycleGram a b c d z).PosSemidef ∧ (cycleGram a b c d z).rank ≤ n := by
  rw [← gram_realization]
  constructor
  · rintro ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, fun i => ?_, hv⟩
    have hdiag : (cycleGram a b c d z) i i = 1 := by fin_cases i <;> rfl
    have h := congrArg Complex.re ((congr_fun (congr_fun hv i) i).trans hdiag)
    change RCLike.re (inner ℂ (v i) (v i)) = 1 at h
    rw [inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)

private theorem cycle_entries (a b c d : ℝ) (z : ℂ) :
    cycleProduct (cycleGram a b c d z) = (a : ℂ) * b * c * d * z := by
  unfold cycleProduct
  change (a : ℂ) * b * c * (d * z) = _
  ring

/-- On the unit circle the feasible phases are empty, a singleton, a closed arc, or the whole
circle according to the position of the threshold. The absolute argument is in `[0, π]`. -/
theorem phase_ranges {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : a ^ 2 + b ^ 2 ≤ 1) (hy : c ^ 2 + d ^ 2 ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    let T := phaseThreshold a b c d
    let P := (cycleGram a b c d z).PosSemidef
    (T < -1 → ¬ P) ∧ (T = -1 → (P ↔ z = -1)) ∧
    (-1 < T → T < 1 → (P ↔ Real.arccos T ≤ |z.arg|)) ∧
    (1 ≤ T → P) := by
  dsimp only
  rw [phase_feasible_iff ha hb hc hd hz]
  simp only [hx, hy, true_and]
  obtain ⟨hl, hu⟩ := re_bounds hz
  refine ⟨fun h hz' => by linarith, fun h => ?_, fun h₁ h₂ => ?_, fun h => hu.trans h⟩
  · rw [h, ← eq_neg_one_iff hz]
    exact ⟨fun h' => le_antisymm h' hl, le_of_eq⟩
  · have hz0 : z ≠ 0 := by
      intro e
      simp [e] at hz
    have harg : |z.arg| ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩⟩
    have hacos : Real.arccos (phaseThreshold a b c d) ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hc := Real.strictAntiOn_cos.le_iff_ge harg hacos
    rwa [Real.cos_abs, Complex.cos_arg hz0, hz, div_one, Real.cos_arccos h₁.le h₂.le] at hc

private theorem equal_offDiagonal {r : ℝ} {z : ℂ} :
    ‖((r * r : ℝ) : ℂ) * star z + (r * r : ℝ)‖ = r ^ 2 * ‖1 + z‖ := by
  rw [← mul_add_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_self_nonneg r),
    show star z + 1 = star (1 + z) by simp [add_comm], norm_star, pow_two]

/-- A common real edge parameter reduces feasibility to a single circular norm inequality. -/
theorem equal_modulus_iff {r : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    (cycleGram r r r r z).PosSemidef ↔ r ^ 2 * (2 + ‖1 + z‖) ≤ 1 := by
  rw [gap_psd r r r r hz]
  rw [equal_offDiagonal]
  have hnn : 0 ≤ r ^ 2 * ‖1 + z‖ := by positivity
  constructor
  · rintro ⟨hx, _, he⟩
    have hf := (sq_le_sq₀ hnn hx).mp (by nlinarith only [he])
    nlinarith only [hf]
  · intro he
    have hx : 0 ≤ 1 - r ^ 2 - r ^ 2 := by nlinarith only [he, hnn]
    refine ⟨hx, hx, ?_⟩
    rw [← pow_two]
    exact (sq_le_sq₀ hnn hx).mpr (by nlinarith only [he])

/-- The equal-modulus condition in angular coordinates, including both signs of the half angle. -/
theorem equal_modulus_angle_iff {r : ℝ} (θ : ℝ) :
    (cycleGram r r r r (Complex.exp ((θ : ℂ) * Complex.I))).PosSemidef ↔
      r ^ 2 * (2 + 2 * |Real.cos (θ / 2)|) ≤ 1 := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  change (cycleGram r r r r z).PosSemidef ↔ _
  rw [equal_modulus_iff hz]
  have hnorm : ‖1 + z‖ = 2 * |Real.cos (θ / 2)| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    have hs := squared_offDiagonal 1 1 hz
    have hp : z.re = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      rw [show z.re = Real.cos θ from Complex.exp_ofReal_mul_I_re θ, ← Real.cos_two_mul]
      congr 1
      ring
    have he : (1 : ℂ) * star z + 1 = star (1 + z) := by simp [add_comm]
    change ‖(1 : ℂ) * star z + 1‖ ^ 2 = _ at hs
    rw [he, norm_star, hp] at hs
    rw [mul_pow, sq_abs]
    linarith only [hs]
  rw [hnorm]

/-- At a fixed unit phase, strictness of the circular norm bound is equivalent to
positive definiteness. -/
theorem equal_modulus_posDef_iff {r : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    (cycleGram r r r r z).PosDef ↔ r ^ 2 * (2 + ‖1 + z‖) < 1 := by
  constructor
  · intro h
    have hle := (equal_modulus_iff hz).mp h.posSemidef
    apply lt_of_le_of_ne hle
    intro he
    have hdet := h.posSemidef.posDef_iff_det_ne_zero.mp h
    rw [det_cycleGram _ _ _ _ hz, equal_offDiagonal, ← pow_two] at hdet
    have hx : r ^ 2 * ‖1 + z‖ = 1 - r ^ 2 - r ^ 2 := by linarith only [he]
    exact hdet (by simp [hx])
  · intro h
    have hpsd := (equal_modulus_iff hz).mpr h.le
    have hx : r ^ 2 * ‖1 + z‖ < 1 - r ^ 2 - r ^ 2 := by linarith only [h]
    have hn : 0 ≤ r ^ 2 * ‖1 + z‖ := by positivity
    have hsq := (sq_lt_sq₀ hn (hn.trans hx.le)).mpr hx
    apply hpsd.posDef_iff_det_ne_zero.mpr
    rw [det_cycleGram _ _ _ _ hz, equal_offDiagonal, ← pow_two]
    exact_mod_cast (sub_pos.mpr hsq).ne'

/-- Positive definiteness at every unit phase holds exactly below modulus one half. -/
theorem equal_modulus_forall_posDef_iff {r : ℝ} :
    (∀ z : ℂ, ‖z‖ = 1 → (cycleGram r r r r z).PosDef) ↔ |r| < 1 / 2 := by
  rw [← sq_lt_sq₀ (abs_nonneg r) (by norm_num), sq_abs]
  constructor
  · intro h
    have hbound := (equal_modulus_posDef_iff (norm_one (α := ℂ))).mp (h 1 (by simp))
    rw [one_add_one_eq_two, Complex.norm_two] at hbound
    linarith
  · intro hr z hz
    apply (equal_modulus_posDef_iff hz).mpr
    have hnorm : ‖1 + z‖ ≤ 2 := by
      simpa [hz, one_add_one_eq_two] using norm_add_le (1 : ℂ) z
    calc
      _ ≤ r ^ 2 * 4 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ < 1 := by linarith

/-- At fixed weights the pair and ordered triple products are phase-independent.
The oriented four-products distinguish phases whenever the weight product is nonzero. -/
theorem lower_degree_ambiguity {a b c d : ℝ}
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    let G := cycleGram a b c d z
    let H := cycleGram a b c d w
    (∀ i j, ‖G i j‖ ^ 2 = ‖H i j‖ ^ 2) ∧
    (∀ i j k, G i j * G j k * G k i = H i j * H j k * H k i) ∧
    cycleProduct G = (a : ℂ) * b * c * d * z ∧
    cycleProduct H = (a : ℂ) * b * c * d * w ∧
    (a * b * c * d ≠ 0 → (cycleProduct G ≠ cycleProduct H ↔ z ≠ w)) := by
  have hz' := mul_star_unit hz
  have hw' := mul_star_unit hw
  dsimp only
  refine ⟨?_, ?_, cycle_entries _ _ _ _ _, cycle_entries _ _ _ _ _, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [cycleGram, hz, hw]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [cycleGram]
    all_goals
      simp only [Complex.star_def] at hz' hw'
      linear_combination (d : ℂ)^2 * hz' - (d : ℂ)^2 * hw'
  · intro habcd
    have h : (a : ℂ) * b * c * d ≠ 0 := by exact_mod_cast habcd
    rw [cycle_entries, cycle_entries]
    exact not_congr ⟨mul_left_cancel₀ h, congrArg _⟩

private theorem rephase_entry {n : ℕ} (t : Fin 4 → ℂ)
    (v : Fin 4 → EuclideanSpace ℂ (Fin n)) (i j : Fin 4) :
    gram ℂ (fun k => star (t k) • v k) i j = t i * star (t j) * gram ℂ v i j := by
  simp only [gram_apply, inner_smul_left, inner_smul_right, ← Complex.star_def, star_star]
  ring

private theorem normalize {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {z : ℂ} {n : ℕ} {v : Fin 4 → EuclideanSpace ℂ (Fin n)}
    (hu : ∀ i, ‖v i‖ = 1) (h01 : gram ℂ v 0 1 = 0) (h23 : gram ℂ v 2 3 = 0)
    (ha' : ‖gram ℂ v 0 2‖ = a) (hb' : ‖gram ℂ v 2 1‖ = b)
    (hc' : ‖gram ℂ v 1 3‖ = c)
    (hz' : cycleProduct (gram ℂ v) = (a : ℂ) * b * c * d * z) :
    ∃ t : Fin 4 → ℂ, (∀ i, ‖t i‖ = 1) ∧
      gram ℂ (fun i => star (t i) • v i) = cycleGram a b c d z := by
  let G := gram ℂ v
  let p := G 0 2 / (a : ℂ)
  let q := G 2 1 / (b : ℂ)
  let r := G 1 3 / (c : ℂ)
  have phase (s : ℂ) (x : ℝ) (hx : 0 < x) (hs : ‖s‖ = x) :
      ‖s / (x : ℂ)‖ = 1 ∧ s = s / (x : ℂ) * (x : ℂ) := by
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    exact ⟨by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, hs, hx.ne'],
      (div_mul_cancel₀ s hx').symm⟩
  obtain ⟨hp, hp'⟩ := phase (G 0 2) a ha ha'
  obtain ⟨hq, hq'⟩ := phase (G 2 1) b hb hb'
  obtain ⟨hr, hr'⟩ := phase (G 1 3) c hc hc'
  change ‖p‖ = 1 at hp
  change ‖q‖ = 1 at hq
  change ‖r‖ = 1 at hr
  change G 0 2 = p * a at hp'
  change G 2 1 = q * b at hq'
  change G 1 3 = r * c at hr'
  let t : Fin 4 → ℂ := ![1, p * q, p, p * q * r]
  have ht : ∀ i, ‖t i‖ = 1 := by
    intro i
    fin_cases i <;> simp [t, hp, hq, hr]
  refine ⟨t, ht, ?_⟩
  let H := gram ℂ (fun i => star (t i) • v i)
  have entry (i j : Fin 4) : H i j = t i * star (t j) * G i j := rephase_entry t v i j
  have diag (i : Fin 4) : H i i = 1 := by
    rw [entry, mul_star_unit (ht i), one_mul]
    change inner ℂ (v i) (v i) = _
    rw [inner_self_eq_norm_sq_to_K, hu]
    norm_num
  have advance (s u α : ℂ) (hs : ‖s‖ = 1) (hu' : ‖u‖ = 1) :
      s * star (s * u) * (u * α) = α := by
    rw [star_mul]
    calc
      s * (star u * star s) * (u * α) = (s * star s) * (u * star u) * α := by ring
      _ = α := by rw [mul_star_unit hs, mul_star_unit hu', one_mul, one_mul]
  have e02 : H 0 2 = (a : ℂ) := by
    rw [entry, hp']
    simpa [t] using advance 1 p a (by simp) hp
  have e21 : H 2 1 = (b : ℂ) := by
    rw [entry, hq']
    exact advance p q b hp hq
  have e13 : H 1 3 = (c : ℂ) := by
    rw [entry, hr']
    exact advance (p * q) r c (by simp [hp, hq]) hr
  have e30 : H 3 0 = (d : ℂ) * z := by
    have h : G 0 2 * G 2 1 * G 1 3 * G 3 0 = (a : ℂ) * b * c * d * z := hz'
    rw [hp', hq', hr'] at h
    have hm : (a : ℂ) * b * c ≠ 0 := by exact_mod_cast (mul_pos (mul_pos ha hb) hc).ne'
    rw [entry]
    change p * q * r * star (1 : ℂ) * G 3 0 = _
    rw [star_one, mul_one]
    apply mul_left_cancel₀ hm
    linear_combination h
  have e01 : H 0 1 = 0 := by rw [entry, show G 0 1 = 0 from h01, mul_zero]
  have e23 : H 2 3 = 0 := by rw [entry, show G 2 3 = 0 from h23, mul_zero]
  have hH : H.IsHermitian := (posSemidef_gram ℂ _).1
  have rev (i j : Fin 4) : H i j = star (H j i) := (hH.apply i j).symm
  change H = _
  ext i j
  fin_cases i <;> fin_cases j
  · exact diag 0
  · exact e01
  · exact e02
  · exact (rev 0 3).trans (by simp [e30, cycleGram, mul_comm])
  · exact (rev 1 0).trans (by simp [e01, cycleGram])
  · exact diag 1
  · exact (rev 1 2).trans (by simp [e21, cycleGram])
  · exact e13
  · exact (rev 2 0).trans (by simp [e02, cycleGram])
  · exact e21
  · exact diag 2
  · exact e23
  · exact e30
  · exact (rev 3 1).trans (by simp [e13, cycleGram])
  · exact (rev 3 2).trans (by simp [e23, cycleGram])
  · exact diag 3

/-- The prescribed overlaps and oriented Bargmann product occur in dimension `n` exactly
when the normal Gram is feasible and its rank fits. Independent phases give the normal Gram. -/
theorem cycle_realization_iff {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ} :
    (∃ v : Fin 4 → EuclideanSpace ℂ (Fin n),
      let G := gram ℂ v
      (∀ i, ‖v i‖ = 1) ∧ G 0 1 = 0 ∧ G 2 3 = 0 ∧
      ‖G 0 2‖ = a ∧ ‖G 2 1‖ = b ∧ ‖G 1 3‖ = c ∧ ‖G 3 0‖ = d ∧
      cycleProduct G = (a : ℂ) * b * c * d * z) ↔
    (a ^ 2 + b ^ 2 ≤ 1 ∧ c ^ 2 + d ^ 2 ≤ 1 ∧ z.re ≤ phaseThreshold a b c d) ∧
      (cycleGram a b c d z).rank ≤ n := by
  rw [← phase_feasible_iff ha hb hc hd hz, ← normal_realization_iff]
  constructor
  · rintro ⟨v, hv, h01, h23, h02, h21, h13, _, hprod⟩
    obtain ⟨t, ht, hG⟩ := normalize ha hb hc hv h01 h23 h02 h21 h13 hprod
    exact ⟨fun i => star (t i) • v i, fun i => by simp [norm_smul, ht, hv], hG⟩
  · rintro ⟨v, hv, hG⟩
    refine ⟨v, hv, ?_⟩
    rw [hG]
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, cycle_entries _ _ _ _ _⟩
    · change ‖(a : ℂ)‖ = a
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    · change ‖(b : ℂ)‖ = b
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    · change ‖(c : ℂ)‖ = c
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    · change ‖(d : ℂ) * z‖ = d
      simp [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]

end D5.S3.Quantum.Information.GramGeometry.FourStateCycleGram
