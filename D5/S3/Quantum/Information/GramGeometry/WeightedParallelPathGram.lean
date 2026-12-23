/- GID: D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp Gram feasibility and dimension of weighted parallel paths. -/
import D5.S3.Geometry.Polygons.BalancedPlanarClosure
import D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram

/-! Omega original.

# Weighted parallel paths with orthogonal endpoints

The interior indices form a dependent sum, followed by the two shared endpoints.
Along each path the terminal overlap is oriented from the last interior vertex
to the right endpoint. All preceding edges have positive real overlaps.
-/

namespace D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram

open Matrix
open scoped ComplexOrder MatrixOrder

/-- Each path has `m j + 1` interior sites and `m j` interior edges. -/
structure Paths (n : ℕ) where
  m : Fin n → ℕ
  b : (j : Fin n) → Fin (m j) → ℝ
  a : Fin n → ℝ
  c : Fin n → ℝ
  b_pos : ∀ j i, 0 < b j i
  a_pos : ∀ j, 0 < a j
  c_pos : ∀ j, 0 < c j

variable {n : ℕ}

/-- The singleton path is the identity. Longer paths use the weighted cycle interior. -/
def interior : {m : ℕ} → (Fin m → ℝ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ
  | 0, _ => 1
  | _ + 1, b => WeightedCycleGram.interior b

/-- The left attachment is real. The right attachment carries the oriented phase. -/
def attachment {m : ℕ} (a c : ℝ) (z : ℂ) : Matrix (Fin (m + 1)) (Fin 2) ℂ :=
  fun i k => if k = 0 then (if i = 0 then a else 0)
    else (if i = Fin.last m then (c : ℂ) * z else 0)

namespace Paths

variable (P : Paths n)

abbrev InteriorIndex := Σ j : Fin n, Fin (P.m j + 1)

abbrev Vertex := P.InteriorIndex ⊕ Fin 2

private def stack (E : (j : Fin n) → Matrix (Fin (P.m j + 1)) (Fin 2) ℂ) :
    Matrix P.InteriorIndex (Fin 2) ℂ := fun i k => E i.1 i.2 k

/-- The shared-endpoint Gram matrix in interior-first order. -/
def gramMatrix (z : Fin n → ℂ) : Matrix P.Vertex P.Vertex ℂ :=
  let E := stack P (fun j => attachment (P.a j) (P.c j) (z j))
  fromBlocks (blockDiagonal' fun j => interior (P.b j)) E Eᴴ 1

private theorem blockDiagonal_inv (B : (j : Fin n) →
    Matrix (Fin (P.m j + 1)) (Fin (P.m j + 1)) ℂ) (hB : ∀ j, IsUnit (B j)) :
    (blockDiagonal' B)⁻¹ = blockDiagonal' fun j => (B j)⁻¹ := by
  apply inv_eq_right_inv
  rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
  congr 1
  funext j
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hB j))

private theorem blockDiagonal_mul_stack (B : (j : Fin n) →
    Matrix (Fin (P.m j + 1)) (Fin (P.m j + 1)) ℂ)
    (E : (j : Fin n) → Matrix (Fin (P.m j + 1)) (Fin 2) ℂ)
    (j : Fin n) (i : Fin (P.m j + 1)) (k : Fin 2) :
    (blockDiagonal' B * stack P E)
      ⟨j, i⟩ k = (B j * E j) i k := by
  classical
  rw [mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single j]
  · simp [mul_apply, blockDiagonal'_apply_eq, stack]
  · intro l _ hlj
    simp [blockDiagonal'_apply_ne B _ _ (Ne.symm hlj)]
  · simp

/-- The stacked attachments give a sum of the individual inverse-quadratic matrices. -/
theorem stacked_schur (z : Fin n → ℂ) (hB : ∀ j, IsUnit (interior (P.b j))) :
    let B := fun j => interior (P.b j)
    let E := fun j => attachment (P.a j) (P.c j) (z j)
    let A := stack P E
    Aᴴ * (blockDiagonal' B)⁻¹ * A = ∑ j, (E j)ᴴ * (B j)⁻¹ * E j := by
  dsimp only
  rw [blockDiagonal_inv P _ hB, Matrix.mul_assoc]
  ext i k
  rw [mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_assoc, mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [blockDiagonal_mul_stack P]
  rfl

private theorem blockDiagonal_posDef (B : (j : Fin n) →
    Matrix (Fin (P.m j + 1)) (Fin (P.m j + 1)) ℂ) (hB : ∀ j, (B j).PosDef) :
    (blockDiagonal' B).PosDef := by
  classical
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · change (blockDiagonal' B)ᴴ = blockDiagonal' B
    rw [blockDiagonal'_conjTranspose]
    congr 1
    funext j
    exact (hB j).isHermitian
  · intro x hx
    let y := fun j (i : Fin (P.m j + 1)) => x ⟨j, i⟩
    have hmul (j : Fin n) (i : Fin (P.m j + 1)) :
        (blockDiagonal' B *ᵥ x) ⟨j, i⟩ = (B j *ᵥ y j) i := by
      exact blockDiagonal_mul_stack P B (fun j i _ => y j i) j i 0
    simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma, Pi.star_apply, hmul]
    have hy : ∃ j, y j ≠ 0 := by
      by_contra! h
      apply hx
      funext ⟨j, i⟩
      exact congr_fun (h j) i
    obtain ⟨j, hj⟩ := hy
    exact Finset.sum_pos' (fun k _ => (hB k).posSemidef.dotProduct_mulVec_nonneg (y k))
      ⟨j, Finset.mem_univ _, (hB j).dotProduct_mulVec_pos hj⟩

private theorem branch_posDef {m : ℕ} (b : Fin m → ℝ) (a c : ℝ) {z : ℂ}
    (hb : ∀ i, b i ≠ 0) (ha : a ≠ 0) (hz : ‖z‖ = 1)
    (h : (fromBlocks (interior b) (attachment a c z) (attachment a c z)ᴴ 1).PosSemidef) :
    (interior b).PosDef := by
  cases m with
  | zero => exact PosDef.one
  | succ m =>
    let f : Fin (m + 2) ⊕ Fin 2 → ℂ := Sum.elim (fun _ => 1) ![1, star z]
    have hu : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hz]
      norm_num
    have h' := h.conjTranspose_mul_mul_same (diagonal f)
    have he :
        (diagonal f)ᴴ *
            fromBlocks (interior b) (attachment a c z) (attachment a c z)ᴴ 1 * diagonal f =
          WeightedCycleGram.cycleGram b a c 0 1 := by
      ext (i | i) (k | k)
      all_goals rw [mul_diagonal, diagonal_conjTranspose, diagonal_mul]
      · simp [f, interior, WeightedCycleGram.cycleGram]
      · fin_cases k
        · by_cases hi : i = 0 <;>
            simp [f, attachment, WeightedCycleGram.cycleGram, WeightedCycleGram.links, hi]
        · by_cases hi : i = Fin.last (m + 1) <;>
            simp [f, attachment, WeightedCycleGram.cycleGram, WeightedCycleGram.links, hi,
              mul_assoc, show z * (starRingEnd ℂ) z = 1 from hu]
      · fin_cases i
        · by_cases hk : k = 0 <;>
            simp [f, attachment, WeightedCycleGram.cycleGram, WeightedCycleGram.links, hk]
        · by_cases hk : k = Fin.last (m + 1) <;>
            simp [f, attachment, WeightedCycleGram.cycleGram, WeightedCycleGram.links, hk,
              ← mul_assoc, show z * (starRingEnd ℂ) z = 1 from hu, mul_comm (c : ℂ)]
      · fin_cases i <;> fin_cases k <;>
          simp [f, WeightedCycleGram.cycleGram, show z * (starRingEnd ℂ) z = 1 from hu]
    rw [he] at h'
    exact WeightedCycleGram.interior_posDef hb ha h'

private theorem branches_posDef {z : Fin n → ℂ} (hz : ∀ j, ‖z j‖ = 1)
    (h : (P.gramMatrix z).PosSemidef) (j : Fin n) : (interior (P.b j)).PosDef := by
  let incl : Fin (P.m j + 1) ⊕ Fin 2 → P.Vertex :=
    Sum.map (fun i => ⟨j, i⟩) id
  apply branch_posDef (P.b j) (P.a j) (P.c j) (fun i => (P.b_pos j i).ne')
    (P.a_pos j).ne' (hz j)
  convert h.submatrix incl using 1
  ext (i | i) (k | k) <;> simp [gramMatrix, incl, stack, fromBlocks, blockDiagonal'_apply_eq]

/-- Left endpoint diagonal contribution from the trailing principal cofactor. -/
noncomputable def leftContribution : {m : ℕ} → (Fin m → ℝ) → ℝ → ℝ
  | 0, _, a => a ^ 2
  | _ + 1, b, a => a ^ 2 * WeightedCycleGram.R b / WeightedCycleGram.D b

/-- Right endpoint diagonal contribution from the leading principal cofactor. -/
noncomputable def rightContribution : {m : ℕ} → (Fin m → ℝ) → ℝ → ℝ
  | 0, _, c => c ^ 2
  | _ + 1, b, c => c ^ 2 * WeightedCycleGram.L b / WeightedCycleGram.D b

/-- Unsigned endpoint coupling, with the empty interior edge product equal to one. -/
noncomputable def coupling : {m : ℕ} → (Fin m → ℝ) → ℝ → ℝ → ℝ
  | 0, _, a, c => a * c
  | _ + 1, b, a, c => WeightedCycleGram.coupling b a c

private theorem coupling_pos {m : ℕ} {b : Fin m → ℝ} {a c : ℝ}
    (hb : ∀ i, 0 < b i) (ha : 0 < a) (hc : 0 < c) (hB : (interior b).PosDef) :
    0 < coupling b a c := by
  cases m with
  | zero => exact mul_pos ha hc
  | succ m =>
    have hD := hB.det_pos
    change 0 < (WeightedCycleGram.interior b).det at hD
    have he : (WeightedCycleGram.interior b).det = (WeightedCycleGram.D b : ℂ) :=
      (Complex.ofRealHom.map_det (WeightedCycleGram.path b)).symm
    rw [he] at hD
    exact div_pos (mul_pos (mul_pos ha hc) (Finset.prod_pos fun i _ => hb i))
      (by exact_mod_cast hD)

/-- Left and right Schur diagonals. -/
noncomputable def leftGap : ℝ := 1 - ∑ j, leftContribution (P.b j) (P.a j)
noncomputable def rightGap : ℝ := 1 - ∑ j, rightContribution (P.b j) (P.c j)

/-- Resultant in the upper-right attachment product, before the Schur subtraction. -/
noncomputable def resultant (z : Fin n → ℂ) : ℂ :=
  ∑ j, (((-1 : ℝ) ^ P.m j * coupling (P.b j) (P.a j) (P.c j) : ℝ) : ℂ) * z j

/-- Total unsigned coupling. -/
noncomputable def total : ℝ := ∑ j, coupling (P.b j) (P.a j) (P.c j)

private theorem attachment_mul {m : ℕ} (a c : ℝ) (z : ℂ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (i j : Fin 2) :
    ((attachment (m := m) a c z)ᴴ * M * attachment (m := m) a c z :
      Matrix (Fin 2) (Fin 2) ℂ) i j =
      star (![↑a, (c : ℂ) * z] i) * M (![0, Fin.last m] i) (![0, Fin.last m] j) *
        (![↑a, (c : ℂ) * z] j) := by
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, attachment, apply_ite, ite_mul, mul_assoc]

private theorem branch_contributions {m : ℕ} {b : Fin m → ℝ} (a c : ℝ) {z : ℂ}
    (hz : ‖z‖ = 1) (hB : (interior b).PosDef) :
    (attachment (m := m) a c z)ᴴ * (interior b)⁻¹ * attachment (m := m) a c z =
      !![(leftContribution b a : ℂ), ((-1 : ℝ) ^ m * coupling b a c : ℝ) * z;
         star ((((-1 : ℝ) ^ m * coupling b a c : ℝ) : ℂ) * z), (rightContribution b c : ℂ)] := by
  have hu : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hz]
    norm_num
  change (starRingEnd ℂ) z * z = 1 at hu
  cases m with
  | zero =>
    ext i j
    rw [attachment_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [interior, leftContribution, rightContribution, coupling, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one, cons_val_zero, cons_val_one,
        RCLike.star_def, Complex.conj_ofReal, Fin.last_zero, pow_zero, one_mul, star_mul',
        of_apply, cons_val', cons_val_fin_one, inv_one, one_apply_eq,
        Complex.ofReal_pow, Complex.ofReal_mul] <;>
      (first | ring1 | linear_combination ((c : ℂ) ^ 2) * hu)
  | succ m =>
    have hB' : (WeightedCycleGram.interior b).PosDef := hB
    obtain ⟨h₀, h₁, h₂⟩ := WeightedCycleGram.inverse_entries b
    have h₃ := hB'.isHermitian.inv.apply (Fin.last (m + 1)) 0
    rw [h₂] at h₃
    have hsign : WeightedCycleGram.sign m = (-1 : ℝ) ^ (m + 1) := by
      simp [WeightedCycleGram.sign, show m + 3 = (m + 1) + 2 by omega, pow_add]
    rw [hsign] at h₂ h₃
    ext i j
    rw [attachment_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [interior, leftContribution, rightContribution, coupling,
        WeightedCycleGram.coupling, h₀, h₁, h₂, ← h₃, Complex.ofReal_inv, div_eq_mul_inv,
        Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        cons_val_zero, cons_val_one, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, star_mul', star_pow,
        star_neg, star_one, of_apply, cons_val', cons_val_fin_one] <;>
      (first | ring1 | linear_combination ((c : ℂ) ^ 2 *
        (↑(WeightedCycleGram.L b) * (↑(WeightedCycleGram.D b) : ℂ)⁻¹)) * hu)

private theorem residual_formula (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (hB : ∀ j, (interior (P.b j)).PosDef) :
    let B := fun j => interior (P.b j)
    let A := stack P (fun j => attachment (P.a j) (P.c j) (z j))
    1 - Aᴴ * (blockDiagonal' B)⁻¹ * A =
      FourStateCycleGram.residual P.leftGap P.rightGap (P.resultant z) := by
  dsimp only
  rw [P.stacked_schur z (fun j => (hB j).isUnit)]
  ext i j
  simp only [Matrix.sub_apply, Matrix.sum_apply]
  simp_rw [fun k => branch_contributions (P.a k) (P.c k) (hz k) (hB k)]
  fin_cases i <;> fin_cases j <;>
    simp [leftGap, rightGap, resultant, FourStateCycleGram.residual, ← Complex.ofReal_sum,
      star_sum]

/-- Fixed-phase feasibility is governed by the actual two-endpoint residual. -/
theorem feasible_iff (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    (P.gramMatrix z).PosSemidef ↔ (∀ j, (interior (P.b j)).PosDef) ∧
      0 ≤ P.leftGap ∧ 0 ≤ P.rightGap ∧ ‖P.resultant z‖ ^ 2 ≤ P.leftGap * P.rightGap := by
  have schur (hB : ∀ j, (interior (P.b j)).PosDef) :
      (P.gramMatrix z).PosSemidef ↔
        (FourStateCycleGram.residual P.leftGap P.rightGap (P.resultant z)).PosSemidef := by
    have h := blockDiagonal_posDef P (fun j => interior (P.b j)) hB
    let := invertibleOfIsUnitDet _ ((isUnit_iff_isUnit_det _).mp h.isUnit)
    rw [← residual_formula P z hz hB]
    exact PosDef.fromBlocks₁₁ _ _ h
  constructor
  · intro h
    have hB := P.branches_posDef hz h
    exact ⟨hB, (FourStateCycleGram.residual_psd _ _ _).mp ((schur hB).mp h)⟩
  · rintro ⟨hB, hS⟩
    exact (schur hB).mpr ((FourStateCycleGram.residual_psd _ _ _).mpr hS)

/-- Invertible block elimination adds the rank of the common two-endpoint residual. -/
theorem rank_eq_add_residual (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (hB : ∀ j, (interior (P.b j)).PosDef) :
    (P.gramMatrix z).rank = (∑ j, (P.m j + 1)) +
      (FourStateCycleGram.residual P.leftGap P.rightGap (P.resultant z)).rank := by
  unfold gramMatrix
  dsimp only
  rw [CycleGramSupport.rank_fromBlocks_schur _ _ _ _
    (blockDiagonal_posDef P _ hB).isUnit, residual_formula P z hz hB]
  simp [Fintype.card_sigma]

private theorem normal_realization_iff (z : Fin n → ℂ) (d : ℕ) :
    (∃ v : P.Vertex → EuclideanSpace ℂ (Fin d),
      (∀ i, ‖v i‖ = 1) ∧ gram ℂ v = P.gramMatrix z) ↔
    (P.gramMatrix z).PosSemidef ∧ (P.gramMatrix z).rank ≤ d := by
  have diag (i : P.Vertex) : P.gramMatrix z i i = 1 := by
    rcases i with ⟨j, i⟩ | i
    · change blockDiagonal' (fun j => interior (P.b j)) ⟨j, i⟩ ⟨j, i⟩ = 1
      rw [blockDiagonal'_apply_eq]
      have entry {m : ℕ} (b : Fin m → ℝ) (k : Fin (m + 1)) : interior b k k = 1 := by
        cases m <;> simp [interior, WeightedCycleGram.interior, WeightedCycleGram.path]
      exact entry _ _
    · simp [gramMatrix, fromBlocks]
  rw [← CycleGramSupport.gram_realization]
  constructor
  · rintro ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, fun i => ?_, hv⟩
    have he := congrArg Complex.re ((congr_fun (congr_fun hv i) i).trans (diag i))
    change RCLike.re (inner ℂ (v i) (v i)) = 1 at he
    rw [inner_self_eq_norm_sq_to_K] at he
    have hh : ‖v i‖ ^ 2 = (1 : ℝ) := by
      change (Complex.ofReal ‖v i‖ ^ 2).re = 1 at he
      rwa [← Complex.ofReal_pow, Complex.ofReal_re] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (zero_le_one' ℝ)).mp (by simpa using hh)

/-- The least fixed-phase realization dimension is the interior count plus the
residual rank. The bound is valid only in the positive semidefinite region. -/
theorem realization_iff (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1) (d : ℕ) :
    (∃ v : P.Vertex → EuclideanSpace ℂ (Fin d),
      (∀ i, ‖v i‖ = 1) ∧ gram ℂ v = P.gramMatrix z) ↔
    (∀ j, (interior (P.b j)).PosDef) ∧ 0 ≤ P.leftGap ∧ 0 ≤ P.rightGap ∧
      ‖P.resultant z‖ ^ 2 ≤ P.leftGap * P.rightGap ∧
      (∑ j, (P.m j + 1)) +
        (FourStateCycleGram.residual P.leftGap P.rightGap (P.resultant z)).rank ≤ d := by
  rw [P.normal_realization_iff z d, P.feasible_iff z hz]
  constructor
  · rintro ⟨⟨hB, hs, ht, hq⟩, hd⟩
    exact ⟨hB, hs, ht, hq, P.rank_eq_add_residual z hz hB ▸ hd⟩
  · rintro ⟨hB, hs, ht, hq, hd⟩
    exact ⟨⟨hB, hs, ht, hq⟩, (P.rank_eq_add_residual z hz hB).symm ▸ hd⟩

/-- In the feasible region the residual contributes exactly zero, one or two dimensions. -/
theorem rank_cases (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (hG : (P.gramMatrix z).PosSemidef) :
    let M := ∑ j, (P.m j + 1)
    let r := ‖P.resultant z‖
    let h := Real.sqrt (P.leftGap * P.rightGap)
    ((P.gramMatrix z).rank = M + 2 ↔ r < h) ∧
    ((P.gramMatrix z).rank = M + 1 ↔ r = h ∧ 0 < P.leftGap + P.rightGap) ∧
    ((P.gramMatrix z).rank = M ↔ P.leftGap = 0 ∧ P.rightGap = 0) := by
  dsimp only
  obtain ⟨hB, hs, ht, hq⟩ := (P.feasible_iff z hz).mp hG
  have hS := (FourStateCycleGram.residual_psd _ _ _).mpr ⟨hs, ht, hq⟩
  obtain ⟨h₂, h₁, h₀⟩ := FourStateCycleGram.rank_residual hS
  have hh := Real.sq_sqrt (mul_nonneg hs ht)
  rw [← hh, sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)] at h₂
  rw [← hh, sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)] at h₁
  have hpos : (0 < P.leftGap ∨ 0 < P.rightGap) ↔ 0 < P.leftGap + P.rightGap := by
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      by_contra! he
      linarith [he.1, he.2]
  rw [hpos] at h₁
  rw [P.rank_eq_add_residual z hz hB]
  simpa only [Nat.add_left_cancel_iff, Nat.add_eq_left] using And.intro h₂ (And.intro h₁ h₀)

private theorem term_norm (hB : ∀ j, (interior (P.b j)).PosDef) {j : Fin n}
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((((-1 : ℝ) ^ P.m j * coupling (P.b j) (P.a j) (P.c j) : ℝ) : ℂ) * z)‖ =
      coupling (P.b j) (P.a j) (P.c j) := by
  have hρ := coupling_pos (P.b_pos j) (P.a_pos j) (P.c_pos j) (hB j)
  simp [norm_pow, hz, abs_of_pos hρ]

/-- The resultant reaches exactly the radii satisfying the appended polygon inequalities. -/
theorem attainable_radius_iff (hB : ∀ j, (interior (P.b j)).PosDef) (r : ℝ) :
    (∃ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) ∧ ‖P.resultant z‖ = r) ↔
      0 ≤ r ∧ r ≤ P.total ∧
        ∀ j, 2 * coupling (P.b j) (P.a j) (P.c j) ≤ P.total + r := by
  let ρ := fun j => coupling (P.b j) (P.a j) (P.c j)
  have hρ (j : Fin n) : 0 < ρ j :=
    coupling_pos (P.b_pos j) (P.a_pos j) (P.c_pos j) (hB j)
  constructor
  · rintro ⟨z, hz, hsum⟩
    subst r
    let w : Fin n → ℂ := fun j => (((-1 : ℝ) ^ P.m j * ρ j : ℝ) : ℂ) * z j
    change 0 ≤ ‖∑ j, w j‖ ∧ ‖∑ j, w j‖ ≤ ∑ j, ρ j ∧
      ∀ j, 2 * ρ j ≤ (∑ k, ρ k) + ‖∑ k, w k‖
    have hw (j : Fin n) : ‖w j‖ = ρ j := P.term_norm hB (hz j)
    refine ⟨norm_nonneg _, ?_, fun j => ?_⟩
    · simpa only [hw] using norm_sum_le Finset.univ w
    · let U := (Finset.univ : Finset (Fin n)).erase j
      have he : (∑ k ∈ U, w k) + w j = ∑ k, w k :=
        Finset.sum_erase_add _ _ (Finset.mem_univ j)
      have hT : (∑ k ∈ U, ρ k) + ρ j = ∑ k, ρ k :=
        Finset.sum_erase_add _ _ (Finset.mem_univ j)
      have hi : w j = (∑ k, w k) - ∑ k ∈ U, w k := by rw [← he, add_sub_cancel_left]
      have hb := norm_sub_le (∑ k, w k) (∑ k ∈ U, w k)
      rw [← hi, hw] at hb
      have hc : ‖∑ k ∈ U, w k‖ ≤ ∑ k ∈ U, ρ k := by
        simpa only [hw] using norm_sum_le U w
      linarith
  · rintro ⟨hr, hrT, hbal⟩
    have hnonneg (j : Fin (n + 1)) : 0 ≤ Fin.cons (α := fun _ => ℝ) r ρ j :=
      Fin.cases (by simpa using hr) (fun j => by simpa using (hρ j).le) j
    let lengths : Fin (n + 1) → ℝ := Fin.cons r ρ
    have hclosure (j : Fin (n + 1)) : 2 * lengths j ≤ ∑ k, lengths k := by
      dsimp only [lengths]
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero, Fin.cons_succ]
        change r ≤ ∑ k, ρ k at hrT
        linarith
      · simp only [Fin.cons_succ]
        simpa [total, ρ, add_comm] using hbal j
    obtain ⟨w, hw, hsum⟩ :=
      D5.S3.Geometry.Polygons.BalancedPlanarClosure.result _ _ hnonneg hclosure
    let q (j : Fin n) : ℂ := (((-1 : ℝ) ^ P.m j * ρ j : ℝ) : ℂ)
    have hq (j : Fin n) : ‖q j‖ = ρ j := by
      simpa [q, ρ] using P.term_norm hB (j := j) (norm_one (α := ℂ))
    have hq₀ (j : Fin n) : q j ≠ 0 := norm_pos_iff.mp (by rw [hq]; exact hρ j)
    refine ⟨fun j => w j.succ / q j, fun j => ?_, ?_⟩
    · rw [norm_div, hq, hw, Fin.cons_succ, div_self (hρ j).ne']
    · have ho : P.resultant (fun j => w j.succ / q j) = ∑ j : Fin n, w j.succ := by
        unfold resultant
        apply Finset.sum_congr rfl
        intro j _
        change q j * (w j.succ / q j) = w j.succ
        field_simp [hq₀ j]
      rw [ho]
      rw [Fin.sum_univ_succ] at hsum
      rw [eq_neg_of_add_eq_zero_right hsum, norm_neg, hw, Fin.cons_zero]

private theorem rank_at_min (hB : ∀ j, (interior (P.b j)).PosDef)
    (hs : 0 ≤ P.leftGap) (ht : 0 ≤ P.rightGap)
    (hbal : ∀ j, 2 * coupling (P.b j) (P.a j) (P.c j) ≤
      P.total + Real.sqrt (P.leftGap * P.rightGap)) :
    let h := Real.sqrt (P.leftGap * P.rightGap)
    let d := (∑ j, (P.m j + 1)) +
      (if P.leftGap = 0 ∧ P.rightGap = 0 then 0 else if h ≤ P.total then 1 else 2)
    (∃ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) ∧ (P.gramMatrix z).PosSemidef ∧
      (P.gramMatrix z).rank = d) ∧
    (∀ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) → (P.gramMatrix z).PosSemidef →
      d ≤ (P.gramMatrix z).rank) := by
  dsimp only
  let M := ∑ j, (P.m j + 1)
  let h := Real.sqrt (P.leftGap * P.rightGap)
  have hh : h ^ 2 = P.leftGap * P.rightGap := Real.sq_sqrt (mul_nonneg hs ht)
  have hh₀ : 0 ≤ h := Real.sqrt_nonneg _
  have hn (j : Fin n) : 0 ≤ coupling (P.b j) (P.a j) (P.c j) :=
    (coupling_pos (P.b_pos j) (P.a_pos j) (P.c_pos j) (hB j)).le
  have hT : 0 ≤ P.total := Finset.sum_nonneg fun j _ => hn j
  let r := min h P.total
  have hr₀ : 0 ≤ r := le_min hh₀ hT
  have hb (j : Fin n) :
      2 * coupling (P.b j) (P.a j) (P.c j) ≤ P.total + r := by
    rcases le_total h P.total with he | he
    · simpa [r, min_eq_left he] using hbal j
    · have hle : coupling (P.b j) (P.a j) (P.c j) ≤ P.total :=
        Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ j)
      rw [show r = P.total from min_eq_right he]
      linarith
  obtain ⟨z, hz, hw⟩ := (P.attainable_radius_iff hB r).mpr ⟨hr₀, min_le_right _ _, hb⟩
  have hG := (P.feasible_iff z hz).mpr
    ⟨hB, hs, ht, hw ▸ ((sq_le_sq₀ hr₀ hh₀).mpr (min_le_left _ _)).trans_eq hh⟩
  obtain ⟨h₂, h₁, h₀⟩ := P.rank_cases z hz hG
  by_cases hzero : P.leftGap = 0 ∧ P.rightGap = 0
  · simp only [hzero]
    exact ⟨⟨z, hz, hG, h₀.mpr hzero⟩, fun w hwu hWG => by
      rw [P.rank_eq_add_residual w hwu hB]
      exact Nat.le_add_right _ _⟩
  · have hpos : 0 < P.leftGap + P.rightGap := by
      by_contra! hc
      exact hzero ⟨by linarith, by linarith⟩
    simp only [hzero, ite_false]
    by_cases hcap : h ≤ P.total
    · have he : r = h := min_eq_left hcap
      rw [ite_eq_left hcap]
      refine ⟨⟨z, hz, hG, h₁.mpr ⟨hw.trans he, hpos⟩⟩, fun w hwu hWG => ?_⟩
      have hrank := (P.rank_cases w hwu hWG).2.2
      have hne : (P.gramMatrix w).rank ≠ M := fun he' => hzero (hrank.mp he')
      have hge : M ≤ (P.gramMatrix w).rank := by
        rw [P.rank_eq_add_residual w hwu hB]
        exact Nat.le_add_right _ _
      omega
    · rw [ite_eq_right hcap]
      refine ⟨⟨z, hz, hG, h₂.mpr ?_⟩, fun w hwu hWG => ?_⟩
      · exact hw.trans_lt ((min_le_right h P.total).trans_lt (lt_of_not_ge hcap))
      · have hwT := ((P.attainable_radius_iff hB _).mp ⟨w, hwu, rfl⟩).2.1
        have he := (P.rank_cases w hwu hWG).1.mpr (hwT.trans_lt (lt_of_not_ge hcap))
        exact he.ge

/-- Free-phase feasibility, including an empty path family. -/
theorem free_feasible_iff :
    (∃ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) ∧ (P.gramMatrix z).PosSemidef) ↔
      (∀ j, (interior (P.b j)).PosDef) ∧ 0 ≤ P.leftGap ∧ 0 ≤ P.rightGap ∧
      ∀ j, 2 * coupling (P.b j) (P.a j) (P.c j) ≤
        P.total + Real.sqrt (P.leftGap * P.rightGap) := by
  let h := Real.sqrt (P.leftGap * P.rightGap)
  have hh₀ := Real.sqrt_nonneg (P.leftGap * P.rightGap)
  constructor
  · rintro ⟨z, hz, hG⟩
    obtain ⟨hB, hs, ht, hq⟩ := (P.feasible_iff z hz).mp hG
    have hw := ((P.attainable_radius_iff hB _).mp ⟨z, hz, rfl⟩).2.2
    have hh := Real.sq_sqrt (mul_nonneg hs ht)
    have hle := (sq_le_sq₀ (norm_nonneg _) hh₀).mp (hq.trans_eq hh.symm)
    exact ⟨hB, hs, ht, fun j => (hw j).trans (add_le_add_right hle _)⟩
  · rintro ⟨hB, hs, ht, hbal⟩
    obtain ⟨z, hz, hG, _⟩ := (P.rank_at_min hB hs ht hbal).1
    exact ⟨z, hz, hG⟩

/-- Free-phase realizability with the sharp lower bound on ambient dimension. -/
theorem free_realization_iff (d : ℕ) :
    (∃ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) ∧
      ∃ v : P.Vertex → EuclideanSpace ℂ (Fin d),
        (∀ i, ‖v i‖ = 1) ∧ gram ℂ v = P.gramMatrix z) ↔
    (∀ j, (interior (P.b j)).PosDef) ∧ 0 ≤ P.leftGap ∧ 0 ≤ P.rightGap ∧
    (∀ j, 2 * coupling (P.b j) (P.a j) (P.c j) ≤
      P.total + Real.sqrt (P.leftGap * P.rightGap)) ∧
    (∑ j, (P.m j + 1)) +
      (if P.leftGap = 0 ∧ P.rightGap = 0 then 0
       else if Real.sqrt (P.leftGap * P.rightGap) ≤ P.total then 1 else 2) ≤ d := by
  constructor
  · rintro ⟨z, hz, hv⟩
    obtain ⟨hG, hd⟩ := (P.normal_realization_iff z d).mp hv
    obtain ⟨hB, hs, ht, hb⟩ := P.free_feasible_iff.mp ⟨z, hz, hG⟩
    exact ⟨hB, hs, ht, hb, ((P.rank_at_min hB hs ht hb).2 z hz hG).trans hd⟩
  · rintro ⟨hB, hs, ht, hb, hd⟩
    obtain ⟨z, hz, hG, he⟩ := (P.rank_at_min hB hs ht hb).1
    exact ⟨z, hz, (P.normal_realization_iff z d).mpr ⟨hG, he ▸ hd⟩⟩

end Paths

open Paths

private def twoEdge (a c : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hc : ∀ j, 0 < c j) :
    Paths n where
  m := fun _ => 0
  b := fun _ => Fin.elim0
  a := a
  c := c
  b_pos := fun _ i => Fin.elim0 i
  a_pos := ha
  c_pos := hc

private theorem twoEdge_left (a c : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hc : ∀ j, 0 < c j) :
    (twoEdge a c ha hc).leftGap = 1 - ∑ j, a j ^ 2 := rfl

private theorem twoEdge_right (a c : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hc : ∀ j, 0 < c j) :
    (twoEdge a c ha hc).rightGap = 1 - ∑ j, c j ^ 2 := rfl

private theorem twoEdge_resultant (a c : Fin n → ℝ)
    (ha : ∀ j, 0 < a j) (hc : ∀ j, 0 < c j) (z : Fin n → ℂ) :
    (twoEdge a c ha hc).resultant z = ∑ j, ((a j * c j : ℝ) : ℂ) * z j := by
  simp [twoEdge, Paths.resultant, coupling]

private theorem twoEdge_total (a c : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hc : ∀ j, 0 < c j) :
    (twoEdge a c ha hc).total = ∑ j, a j * c j := rfl

private theorem twoEdge_posDef (a c : Fin n → ℝ) (ha : ∀ j, 0 < a j) (hc : ∀ j, 0 < c j)
    (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (hs : 0 ≤ (twoEdge a c ha hc).leftGap) (ht : 0 ≤ (twoEdge a c ha hc).rightGap)
    (hq : ‖(twoEdge a c ha hc).resultant z‖ ^ 2 <
      (twoEdge a c ha hc).leftGap * (twoEdge a c ha hc).rightGap) :
    ((twoEdge a c ha hc).gramMatrix z).PosDef := by
  let P := twoEdge a c ha hc
  have hB (j : Fin n) : (interior (P.b j)).PosDef := PosDef.one
  have hG := (P.feasible_iff z hz).mpr ⟨hB, hs, ht, hq.le⟩
  apply hG.posDef_iff_det_ne_zero.mpr
  have hdiag : (blockDiagonal' fun j => interior (P.b j)) = (1 :
      Matrix P.InteriorIndex P.InteriorIndex ℂ) := blockDiagonal'_one
  unfold Paths.gramMatrix
  rw [hdiag, det_fromBlocks_one₁₁]
  have hres := Paths.residual_formula P z hz hB
  dsimp only at hres
  rw [hdiag, inv_one, Matrix.mul_one] at hres
  rw [hres]
  have hd : (FourStateCycleGram.residual P.leftGap P.rightGap (P.resultant z)).det =
      ((P.leftGap * P.rightGap - ‖P.resultant z‖ ^ 2 : ℝ) : ℂ) := by
    simp [FourStateCycleGram.residual, det_fin_two, Complex.mul_conj', pow_two]
  rw [hd]
  exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq).ne'

private noncomputable def weight : ℝ := 1 / Real.sqrt 3

private theorem weight_pos : 0 < weight := by
  unfold weight
  positivity

private theorem weight_sq : weight ^ 2 = 1 / 3 := by
  rw [weight, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_pow]

private noncomputable def adverse : Paths 3 :=
  twoEdge ![weight, 3/4, 1/8] ![weight, 1/8, 3/4]
    (fun j => by fin_cases j <;> norm_num [weight_pos])
    (fun j => by fin_cases j <;> norm_num [weight_pos])

private noncomputable def adversePair (i j : Fin 3) : Paths 2 :=
  twoEdge ![adverse.a i, adverse.a j] ![adverse.c i, adverse.c j]
    (fun k => by fin_cases k <;> exact adverse.a_pos _)
    (fun k => by fin_cases k <;> exact adverse.c_pos _)

private def adversePhase : Fin 3 → ℂ := ![1, -1, -1]

private theorem adversePhase_unit (j : Fin 3) : ‖adversePhase j‖ = 1 := by
  fin_cases j <;> simp [adversePhase]

private theorem adverse_pair_pd (i j : Fin 3) (hij : i < j) :
    ((adversePair i j).gramMatrix ![adversePhase i, adversePhase j]).PosDef := by
  have hw : weight * weight = 1 / 3 := by simpa [pow_two] using weight_sq
  apply twoEdge_posDef
  · intro k
    fin_cases k <;> exact adversePhase_unit _
  · fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals
      simp only [twoEdge_left]
      norm_num [adverse, twoEdge, Fin.sum_univ_two, weight_sq]
  · fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals
      simp only [twoEdge_right]
      norm_num [adverse, twoEdge, Fin.sum_univ_two, weight_sq]
  · fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals
      simp only [twoEdge_left, twoEdge_right, twoEdge_resultant]
      rw [Complex.sq_norm]
      norm_num [adverse, adversePhase, twoEdge, Fin.sum_univ_two, weight_sq, hw,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

private def pairInclusion (i j : Fin 3) : (adversePair i j).Vertex → adverse.Vertex :=
  Sum.map (fun k => ⟨(![i, j] : Fin 2 → Fin 3) k.1, k.2⟩) id

private theorem adverse_pair_matrix (i j : Fin 3) (hij : i < j) :
    (adverse.gramMatrix adversePhase).submatrix (pairInclusion i j) (pairInclusion i j) =
      (adversePair i j).gramMatrix ![adversePhase i, adversePhase j] := by
  have hne := ne_of_lt hij
  ext (⟨k, x⟩ | k) (⟨l, y⟩ | l)
  · let B : (j : Fin 3) → Matrix (Fin (adverse.m j + 1)) (Fin (adverse.m j + 1)) ℂ :=
      fun j => interior (adverse.b j)
    fin_cases k <;> fin_cases l
    · exact blockDiagonal'_apply_eq B i x y
    · change blockDiagonal' B ⟨i, x⟩ ⟨j, y⟩ = 0
      exact blockDiagonal'_apply_ne B x y hne
    · change blockDiagonal' B ⟨j, x⟩ ⟨i, y⟩ = 0
      exact blockDiagonal'_apply_ne B x y hne.symm
    · exact blockDiagonal'_apply_eq B j x y
  · fin_cases k <;> rfl
  · fin_cases l <;> rfl
  · rfl

/-- Every two-path principal restriction is positive definite at the stated phases,
but the full three-path matrix fails for every unit-phase assignment. -/
theorem pairwise_positive_global_impossible :
    let P := adverse
    (∀ i j, i < j → ((P.gramMatrix adversePhase).submatrix
      (pairInclusion i j) (pairInclusion i j)).PosDef) ∧
    P.leftGap = 17/192 ∧ P.rightGap = 17/192 ∧
    ‖P.resultant adversePhase‖ = 7/48 ∧
    ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) →
      7/48 ≤ ‖P.resultant z‖ ∧ ¬ (P.gramMatrix z).PosSemidef := by
  dsimp only
  have hB (j : Fin 3) : (interior (adverse.b j)).PosDef := PosDef.one
  have hw : weight * weight = 1 / 3 := by simpa [pow_two] using weight_sq
  have hs : adverse.leftGap = 17/192 := by
    norm_num [adverse, twoEdge_left, Fin.sum_univ_three, weight_sq]
  have ht : adverse.rightGap = 17/192 := by
    norm_num [adverse, twoEdge_right, Fin.sum_univ_three, weight_sq]
  have hT : adverse.total = 25/48 := by
    norm_num [adverse, twoEdge_total, Fin.sum_univ_three, hw]
  have hρ : coupling (adverse.b 0) (adverse.a 0) (adverse.c 0) = 1/3 := hw
  refine ⟨fun i j hij => ?_, hs, ht, ?_, fun z hz => ?_⟩
  · rw [adverse_pair_matrix i j hij]
    exact adverse_pair_pd i j hij
  · have he : adverse.resultant adversePhase = ((7/48 : ℝ) : ℂ) := by
      norm_num [adverse, adversePhase, twoEdge_resultant, Fin.sum_univ_three, hw]
      rw [← Complex.ofReal_mul, hw]
      norm_num
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  · have h := ((adverse.attainable_radius_iff hB _).mp ⟨z, hz, rfl⟩).2.2 0
    rw [hT, hρ] at h
    have hlo : 7/48 ≤ ‖adverse.resultant z‖ := by linarith
    refine ⟨hlo, fun hG => ?_⟩
    have hq := (adverse.feasible_iff z hz).mp hG |>.2.2.2
    rw [hs, ht] at hq
    nlinarith

private noncomputable def uniform : Paths 3 :=
  twoEdge (fun _ => weight) (fun _ => weight) (fun _ => weight_pos) (fun _ => weight_pos)

private noncomputable def omegaPhase : ℂ := (-1 + (Real.sqrt 3 : ℝ) * Complex.I) / 2

private theorem omegaPhase_unit : ‖omegaPhase‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  norm_num [omegaPhase, div_eq_mul_inv, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  nlinarith

private theorem omegaPhase_sum : 1 + omegaPhase + star omegaPhase = 0 := by
  apply Complex.ext <;>
    norm_num [omegaPhase, div_eq_mul_inv, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

/-- Equal edge moduli admit a complex realization of rank three, and every real
sign assignment on the same three paths fails positive semidefiniteness. -/
theorem uniform_complex_rank_three_no_real_signs :
    let z : Fin 3 → ℂ := ![1, omegaPhase, star omegaPhase]
    (∀ j, ‖z j‖ = 1) ∧ (uniform.gramMatrix z).PosSemidef ∧
    (uniform.gramMatrix z).rank = 3 ∧
    ∀ w : Fin 3 → ℂ, (∀ j, w j = 1 ∨ w j = -1) → ¬ (uniform.gramMatrix w).PosSemidef := by
  dsimp only
  let z : Fin 3 → ℂ := ![1, omegaPhase, star omegaPhase]
  change (∀ j, ‖z j‖ = 1) ∧ (uniform.gramMatrix z).PosSemidef ∧
    (uniform.gramMatrix z).rank = 3 ∧ _
  have hz (j : Fin 3) : ‖z j‖ = 1 := by fin_cases j <;> simp [z, omegaPhase_unit]
  have hB (j : Fin 3) : (interior (uniform.b j)).PosDef := PosDef.one
  have hs : uniform.leftGap = 0 := by
    norm_num [uniform, twoEdge_left, Fin.sum_univ_three, weight_sq]
  have ht : uniform.rightGap = 0 := by
    norm_num [uniform, twoEdge_right, Fin.sum_univ_three, weight_sq]
  have hw : weight * weight = 1/3 := by simpa [pow_two] using weight_sq
  have hres (w : Fin 3 → ℂ) : uniform.resultant w = ((1/3 : ℝ) : ℂ) * (w 0 + w 1 + w 2) := by
    simp [uniform, twoEdge_resultant, Fin.sum_univ_three, hw]
    ring
  have hzero : uniform.resultant z = 0 := by
    rw [hres, show z 0 + z 1 + z 2 = 0 from omegaPhase_sum, mul_zero]
  have hG := (uniform.feasible_iff z hz).mpr ⟨hB, by simp [hs], by simp [ht],
    by simp [hs, ht, hzero]⟩
  have hdim := (uniform.rank_cases z hz hG).2.2.mpr ⟨hs, ht⟩
  refine ⟨hz, hG, ?_, fun w hw' hW => ?_⟩
  · simpa [uniform, twoEdge, Fin.sum_univ_three] using hdim
  · have hu (j : Fin 3) : ‖w j‖ = 1 := by rcases hw' j with h | h <;> simp [h]
    have hq := (uniform.feasible_iff w hu).mp hW |>.2.2.2
    rw [hs, ht, mul_zero] at hq
    have he : uniform.resultant w = 0 := norm_eq_zero.mp (by
      nlinarith [norm_nonneg (uniform.resultant w)])
    rw [hres] at he
    have hsum := (mul_eq_zero.mp he).resolve_left (by norm_num)
    rcases hw' 0 with h₀ | h₀ <;> rcases hw' 1 with h₁ | h₁ <;> rcases hw' 2 with h₂ | h₂ <;>
      norm_num [h₀, h₁, h₂] at hsum

end D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
