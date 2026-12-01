/- GID: D5/S3/QuadraticForms/H3Core
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/H3Core
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Copositive three-branch matrices are SPN. -/

import D5.S3.QuadraticForms.H3ContactBridge
import D5.S3.LinearAlgebra.Copositive
import D5.S3.LinearAlgebra.CopositiveContact
import D5.S3.LinearAlgebra.SpnReductions
import D5.S3.LinearAlgebra.SparsePositiveSpn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn

/-!
# Copositive matrices on three signed branches

The normalized H3 core of the finite T5 subdivision proof. Vanishing matching
entries are handled by the two-positive-pair criterion. All five-vertex
selection blocks become positive definite under a normalized diagonal
regularization, so the ordered-contact bridge supplies an SPN decomposition.
-/

open Matrix Filter Set
open scoped BigOperators Topology

namespace D5.S3.QuadraticForms.H3Core

open D5.S3.QuadraticForms.OrderedContactPsdCompletion
open D5.S3.QuadraticForms.H3ContactBridge
open D5.S3.LinearAlgebra.Copositive
open BranchVertex

noncomputable section

variable {r : ℝ} {c d t : Fin 3 → ℝ}

private theorem branchMatrix_diag (a : BranchVertex) :
    branchMatrix r c d t a a = 1 := by
  cases a <;> simp [branchMatrix]

/-- Every positive off-diagonal entry is a matching branch pair. -/
private theorem positive_offdiag_matching
    (hr : 0 ≤ r) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    {a b : BranchVertex} (hab : a ≠ b) (hp : 0 < branchMatrix r c d t a b) :
    ∃ j : Fin 3, 0 < t j ∧
      ((a = x j ∧ b = y j) ∨ (a = y j ∧ b = x j)) := by
  cases a with
  | u =>
    cases b with
    | u => exact (hab rfl).elim
    | v => exact ((not_lt_of_ge (neg_nonpos.mpr hr)) hp).elim
    | x i => exact ((not_lt_of_ge (neg_nonpos.mpr (hc i))) hp).elim
    | y i => simp [branchMatrix] at hp
  | v =>
    cases b with
    | u => exact ((not_lt_of_ge (neg_nonpos.mpr hr)) hp).elim
    | v => exact (hab rfl).elim
    | x i => simp [branchMatrix] at hp
    | y i => exact ((not_lt_of_ge (neg_nonpos.mpr (hd i))) hp).elim
  | x i =>
    cases b with
    | u => exact ((not_lt_of_ge (neg_nonpos.mpr (hc i))) hp).elim
    | v => simp [branchMatrix] at hp
    | x j =>
      have hij : i ≠ j := fun h => hab (congrArg x h)
      simp [branchMatrix, hij] at hp
    | y j =>
      by_cases hij : i = j
      · subst j
        exact ⟨i, by simpa [branchMatrix] using hp, Or.inl ⟨rfl, rfl⟩⟩
      · simp [branchMatrix, hij] at hp
  | y i =>
    cases b with
    | u => simp [branchMatrix] at hp
    | v => exact ((not_lt_of_ge (neg_nonpos.mpr (hd i))) hp).elim
    | x j =>
      by_cases hij : j = i
      · subst j
        exact ⟨i, by simpa [branchMatrix] using hp, Or.inr ⟨rfl, rfl⟩⟩
      · simp [branchMatrix, hij] at hp
    | y j =>
      have hij : i ≠ j := fun h => hab (congrArg y h)
      simp [branchMatrix, hij] at hp

private theorem spn_of_zero_branch
    (hA : COP (branchMatrix r c d t))
    (hr : 0 ≤ r) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hzero : ∃ k, t k = 0) :
    SPN (branchMatrix r c d t) := by
  classical
  obtain ⟨k, hk⟩ := hzero
  have hcover (i j : Fin 3) (hij : ∀ l : Fin 3, l ≠ k → l = i ∨ l = j) :
      SPN (branchMatrix r c d t) := by
    let E : Finset (Sym2 BranchVertex) := {s(x i, y i), s(x j, y j)}
    have hE : E.card ≤ 2 := by
      dsimp [E]
      by_cases h : s(x i, y i) = s(x j, y j) <;> simp [h]
    refine hA.spn_of_two_positive_pairs E hE ?_
    intro a b hab hp
    obtain ⟨l, hl, habl⟩ := positive_offdiag_matching hr hc hd hab hp
    have hlk : l ≠ k := by
      intro heq
      rw [heq, hk] at hl
      exact (lt_irrefl 0) hl
    have hmem : s(x l, y l) ∈ E := by
      rcases hij l hlk with h | h
      · subst l; simp [E]
      · subst l; simp [E]
    rcases habl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmem
    · rw [Sym2.eq_swap]
      exact hmem
  fin_cases k
  · exact hcover 1 2 (by intro l hl; fin_cases l <;> simp_all)
  · exact hcover 0 2 (by intro l hl; fin_cases l <;> simp_all)
  · exact hcover 0 1 (by intro l hl; fin_cases l <;> simp_all)

private def choiceIndex : BranchVertex → Fin 5
  | u => 0
  | v => 1
  | x i | y i => i.succ.succ

private theorem choiceIndex_leftInverse {pick : Fin 3 → BranchVertex}
    (hpick : ∀ i, pick i = x i ∨ pick i = y i) :
    Function.LeftInverse choiceIndex (selectionWith pick) := by
  intro j
  fin_cases j
  · rfl
  · rfl
  · change choiceIndex (pick 0) = _
    rcases hpick 0 with h | h <;> rw [h] <;> rfl
  · change choiceIndex (pick 1) = _
    rcases hpick 1 with h | h <;> rw [h] <;> rfl
  · change choiceIndex (pick 2) = _
    rcases hpick 2 with h | h <;> rw [h] <;> rfl

private theorem selection_psd
    (hA : COP (branchMatrix r c d t))
    (hr : 0 ≤ r) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (pick : Fin 3 → BranchVertex)
    (hpick : ∀ i, pick i = x i ∨ pick i = y i) :
    ((branchMatrix r c d t).submatrix (selectionWith pick) (selectionWith pick)).PosSemidef := by
  have hleft := choiceIndex_leftInverse hpick
  let e : Fin 5 ↪ BranchVertex := ⟨selectionWith pick, hleft.injective⟩
  have hC := hA.submatrix e
  apply hC.posSemidef_of_offDiag_nonpos
  intro a b hab
  change branchMatrix r c d t (selectionWith pick a) (selectionWith pick b) ≤ 0
  by_contra! hp
  obtain ⟨j, _, hm⟩ := positive_offdiag_matching hr hc hd
    (fun h => hab (hleft.injective h)) hp
  apply hab
  calc
    a = choiceIndex (selectionWith pick a) := (hleft a).symm
    _ = choiceIndex (selectionWith pick b) := by
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> rfl
    _ = b := hleft b

private theorem normalized_regularize_eq {ε : ℝ} (hε : 0 < ε) :
    (1 + ε)⁻¹ • regularize (branchMatrix r c d t) ε =
      branchMatrix (r / (1 + ε))
        (fun i => c i / (1 + ε)) (fun i => d i / (1 + ε))
        (fun i => t i / (1 + ε)) := by
  have hden : (1 + ε) ≠ 0 := (by positivity : 0 < 1 + ε).ne'
  ext a b
  by_cases hab : a = b
  · subst b
    rw [Matrix.smul_apply, regularize_apply_diag, branchMatrix_diag, branchMatrix_diag]
    exact inv_mul_cancel₀ hden
  · rw [Matrix.smul_apply, regularize_apply_offdiag _ _ hab]
    change (1 + ε)⁻¹ * branchMatrix r c d t a b = _
    cases a <;> cases b <;>
      simp_all [branchMatrix, div_eq_mul_inv] <;>
      (try split_ifs) <;> simp_all <;> ring

private theorem normalized_regularize_selectionPD
    (hA : COP (branchMatrix r c d t))
    (hr : 0 ≤ r) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    {ε : ℝ} (hε : 0 < ε) :
    SelectionPositiveDefinite
      ((1 + ε)⁻¹ • regularize (branchMatrix r c d t) ε) := by
  intro pick hpick
  have hP := selection_psd hA hr hc hd pick hpick
  have hI : (ε • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hε
  have hpos := Matrix.PosDef.posSemidef_add hP hI
  have hscale : 0 < (1 + ε)⁻¹ := inv_pos.mpr (by positivity)
  have h := hpos.smul hscale
  rw [Matrix.submatrix_smul, regularize, Matrix.submatrix_add, Matrix.submatrix_smul,
    Matrix.submatrix_one _ (choiceIndex_leftInverse hpick).injective]
  exact h

private theorem normalized_regularize_spn
    (hA : COP (branchMatrix r c d t))
    (hr : 0 < r) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ht : ∀ i, 0 < t i) {ε : ℝ} (hε : 0 < ε) :
    SPN ((1 + ε)⁻¹ • regularize (branchMatrix r c d t) ε) := by
  have hden : 0 < 1 + ε := by positivity
  have hI : (ε • (1 : Matrix BranchVertex BranchVertex ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hε.le
  have hreg : COP (regularize (branchMatrix r c d t) ε) :=
    hA.add (spn_of_posSemidef hI).cop
  have hC := hreg.smul (inv_nonneg.mpr hden.le)
  have hPD := normalized_regularize_selectionPD hA hr.le
    (fun i => (hc i).le) (fun i => (hd i).le) hε
  rw [normalized_regularize_eq hε] at hC hPD ⊢
  apply spn_of_selection_blocks_and_zero_branch_spn hC
    (div_pos hr hden) (fun i => div_pos (hc i) hden)
    (fun i => div_pos (hd i) hden) (fun i => div_pos (ht i) hden) hPD
  intro t' _ hcop hzero
  exact spn_of_zero_branch hcop (div_nonneg hr.le hden.le)
    (fun i => div_nonneg (hc i).le hden.le)
    (fun i => div_nonneg (hd i).le hden.le) hzero

/-- A normalized H3 matrix with positive negative-edge magnitudes and
nonnegative matching branch entries is SPN whenever it is copositive. -/
theorem spn_of_cop_branchMatrix
    (hA : COP (branchMatrix r c d t))
    (hr : 0 < r) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ht : ∀ i, 0 ≤ t i) :
    SPN (branchMatrix r c d t) := by
  classical
  by_cases hzero : ∃ i, t i = 0
  · exact spn_of_zero_branch hA hr.le (fun i => (hc i).le) (fun i => (hd i).le) hzero
  · have htp : ∀ i, 0 < t i := fun i =>
      lt_of_le_of_ne (ht i) (fun h => hzero ⟨i, h.symm⟩)
    let B := branchMatrix r c d t
    let C (ε : ℝ) : Matrix BranchVertex BranchVertex ℝ :=
      (1 + ε)⁻¹ • regularize B ε
    have hbase : Continuous (regularize B) := by
      apply continuous_matrix
      intro i j
      change Continuous (fun ε : ℝ => B i j + ε * (1 : Matrix BranchVertex BranchVertex ℝ) i j)
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hden : ContinuousAt (fun ε : ℝ => 1 + ε) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hcont : ContinuousAt C 0 :=
      (hden.inv₀ (by norm_num)).smul hbase.continuousAt
    have hC0 : C 0 = B := by simp [C, regularize]
    have hclosure : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact le_rfl
    letI : NeBot (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp hclosure
    have hlim : Tendsto C (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 B) := by
      rw [← hC0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hevent : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), SPN (C ε) := by
      have hmem : Ioi (0 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] (0 : ℝ) :=
        self_mem_nhdsWithin
      filter_upwards [hmem] with ε hε
      exact normalized_regularize_spn hA hr hc hd htp hε
    exact isClosed_SPN.mem_of_tendsto hlim hevent

/-- The same signed three-branch matrix with an arbitrary diagonal.
The matrix retains the off-diagonal entries and vertex type of branchMatrix. -/
def branchMatrixWithDiagonal (a : BranchVertex → ℝ) (r : ℝ)
    (c d t : Fin 3 → ℝ) : Matrix BranchVertex BranchVertex ℝ :=
  fun i j => if i = j then a i else branchMatrix r c d t i j

private theorem diagonal_congruence_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (s : ι → ℝ) (i j : ι) :
    ((Matrix.diagonal s)ᴴ * A * Matrix.diagonal s) i j =
      s i * A i j * s j := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem diagonal_nonneg {ι : Type*} [DecidableEq ι] {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (i j : ι) : 0 ≤ Matrix.diagonal s i j := by
  by_cases hij : i = j
  · subst j
    simpa using hs i
  · simp [Matrix.diagonal_apply, hij]

private theorem spn_of_pos_diagonal
    {a : BranchVertex → ℝ}
    (hA : COP (branchMatrixWithDiagonal a r c d t))
    (ha : ∀ j, 0 < a j)
    (hr : 0 < r) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ht : ∀ i, 0 ≤ t i) :
    SPN (branchMatrixWithDiagonal a r c d t) := by
  classical
  let S : BranchVertex → ℝ := fun j => Real.sqrt (a j)
  let L : BranchVertex → ℝ := fun j => (S j)⁻¹
  have hS (j : BranchVertex) : 0 < S j := Real.sqrt_pos.2 (ha j)
  have hL (j : BranchVertex) : 0 < L j := inv_pos.2 (hS j)
  have hLS (j : BranchVertex) : L j * S j = 1 := inv_mul_cancel₀ (hS j).ne'
  have hSL (j : BranchVertex) : S j * L j = 1 := by
    rw [mul_comm, hLS]
  have hdiag (j : BranchVertex) : L j * a j * L j = 1 := by
    have hsq : S j ^ 2 = a j := Real.sq_sqrt (ha j).le
    calc
      L j * a j * L j = (L j * S j) * (S j * L j) := by
        rw [← hsq]
        ring
      _ = 1 := by rw [hLS, hSL, one_mul]
  let r' : ℝ := L u * r * L v
  let c' (i : Fin 3) := L u * c i * L (x i)
  let d' (i : Fin 3) := L v * d i * L (y i)
  let t' (i : Fin 3) := L (x i) * t i * L (y i)
  let A := branchMatrixWithDiagonal a r c d t
  let B := branchMatrix r' c' d' t'
  have hnormal : (Matrix.diagonal L)ᴴ * A * Matrix.diagonal L = B := by
    ext i j
    rw [diagonal_congruence_entry]
    by_cases hij : i = j
    · subst j
      change L i * branchMatrixWithDiagonal a r c d t i i * L i =
        branchMatrix r' c' d' t' i i
      rw [branchMatrix_diag]
      simpa [branchMatrixWithDiagonal] using hdiag i
    · change L i * branchMatrixWithDiagonal a r c d t i j * L j =
        branchMatrix r' c' d' t' i j
      simp only [branchMatrixWithDiagonal, if_neg hij]
      cases i <;> cases j <;>
        simp_all [branchMatrix, r', c', d', t'] <;>
        (try split_ifs) <;> simp_all <;> ring
  have hB : COP B := by
    rw [← hnormal]
    exact hA.cop_congr_nonneg (Matrix.diagonal L)
      (diagonal_nonneg (fun j => (hL j).le))
  have hspn : SPN B :=
    spn_of_cop_branchMatrix hB
      (mul_pos (mul_pos (hL u) hr) (hL v))
      (fun i => mul_pos (mul_pos (hL u) (hc i)) (hL (x i)))
      (fun i => mul_pos (mul_pos (hL v) (hd i)) (hL (y i)))
      (fun i => mul_nonneg (mul_nonneg (hL (x i)).le (ht i)) (hL (y i)).le)
  have hback : (Matrix.diagonal S)ᴴ * B * Matrix.diagonal S = A := by
    rw [← hnormal]
    ext i j
    rw [diagonal_congruence_entry, diagonal_congruence_entry]
    calc
      S i * (L i * A i j * L j) * S j =
        (S i * L i) * A i j * (L j * S j) := by ring
      _ = A i j := by rw [hSL, hLS, one_mul, mul_one]
  have hpull := hspn.spn_congr_nonneg (Matrix.diagonal S)
    (diagonal_nonneg (fun j => (hS j).le))
  rw [hback] at hpull
  exact hpull

private theorem regularize_branchMatrixWithDiagonal (a : BranchVertex → ℝ) (ε : ℝ) :
    regularize (branchMatrixWithDiagonal a r c d t) ε =
      branchMatrixWithDiagonal (fun j => a j + ε) r c d t := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [regularize_apply_diag]
    simp [branchMatrixWithDiagonal]
  · rw [regularize_apply_offdiag _ _ hij]
    simp [branchMatrixWithDiagonal, hij]

/-- In the same signed H3 pattern, arbitrary real diagonal entries allowed by
copositivity are covered, including singular boundary matrices. -/
theorem spn_of_cop_branchMatrixWithDiagonal
    {a : BranchVertex → ℝ}
    (hA : COP (branchMatrixWithDiagonal a r c d t))
    (hr : 0 < r) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ht : ∀ i, 0 ≤ t i) :
    SPN (branchMatrixWithDiagonal a r c d t) := by
  have ha (j : BranchVertex) : 0 ≤ a j := by
    simpa [branchMatrixWithDiagonal] using hA.diag_nonneg j
  apply spn_of_regularize
  intro ε hε
  have hI : (ε • (1 : Matrix BranchVertex BranchVertex ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hε.le
  have hreg : COP (regularize (branchMatrixWithDiagonal a r c d t) ε) :=
    hA.add (spn_of_posSemidef hI).cop
  rw [regularize_branchMatrixWithDiagonal a ε] at hreg ⊢
  exact spn_of_pos_diagonal hreg
    (fun j => add_pos_of_nonneg_of_pos (ha j) hε) hr hc hd ht

end

end D5.S3.QuadraticForms.H3Core
