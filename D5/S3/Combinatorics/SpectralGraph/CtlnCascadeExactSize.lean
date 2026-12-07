/- GID: D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize
   mirror-E: none(waiver:noncomputational-theorem)
   anchors: []
   utility: none
   digest: Exact-size CTLN witnesses at the cascade ratio with a logarithmic lower bound. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.SpectralGraph.CtlnCascade
import D5.S3.Combinatorics.SpectralGraph.CtlnCascadeBounds
import D5.S3.Combinatorics.SpectralGraph.CtlnCascadePaddedQuotient
import D5.S3.Combinatorics.SpectralGraph.CtlnCliqueBlowup
import D5.S3.Combinatorics.SpectralGraph.CtlnNondegeneracy
import D5.S3.LinearAlgebra.Matrix.RankOnePadding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact-size CTLN witnesses at the cascade ratio

For each `k ≥ 3` and each `n ≥ 2 ^ (640 * k)`, the cascade yields a size-`n`
witness at the exact ratio `q = k - 1`. For each `n ≥ 2 ^ 1920`, choosing
`k = Nat.log 2 n / 640` gives `Real.log (n : ℝ) / 1280 ≤ q`, as in
[Liu's logarithmic lower-bound question](https://arxiv.org/html/2612.00072v2#S5).
Rows of the nonedge matrix are targets and columns are sources.
-/

open Matrix
open scoped BigOperators Matrix

namespace D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize

open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (CoreIndex hub nodeTwo nodeA nodeP nonedge weight M R W₀ U)
open CtlnCascadeExponentialSize (L S)
open CtlnCascadePaddingSize (K₀ exact_padding_size)
open CtlnCascadeRowWeightBounds (nonedge_zero_or_one)
open D5.S3.Combinatorics.SpectralGraph.CtlnCascadePaddedQuotient
  (PaddedIndex paddedNonedge paddedQuotient paddedQuotient_eq_quotientMatrix
    positiveStable_paddedQuotient exists_positive_paddedQuotient_solution)
open CtlnCascadeCliqueBlowup
  (Vertex card_vertex blowupNonedge ctlnMatrixWithParameters ctlnMatrixWithParameters_submatrix
    blowupMatrix quotientMatrix blowupMatrix_ofReal quotientMatrix_ofReal
    exists_positive_solution_iff positiveStable_blowupMatrix_iff)
open CtlnCascadeNondegeneracy (ctlnMatrix exists_nondegenerate_in_Ioo)
open CtlnCascadeSmallParameter (PositiveStable)

/-- An exact-size, non-clique CTLN with legal parameters, a linearly stable full-support
fixed point at uniform input one, and global nondegeneracy. -/
def HasWitness (n : ℕ) (q : ℝ) : Prop :=
  1 < q ∧
  ∃ N : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, N i j = 0 ∨ N i j = 1) ∧
    (∀ i, N i i = 0) ∧
    (∃ target source, target ≠ source ∧ N target source = 1) ∧
    ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ ε < δ / (1 + δ) ∧
      δ * (1 - ε) / ε = q ∧
      let A := ctlnMatrixWithParameters N ε δ
      (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = 1) ∧
      PositiveStable (A.map Complex.ofReal) ∧ CtlnCascadeNondegeneracy.Nondegenerate A

private theorem U_pos (k ℓ : ℕ) : 0 < U k ℓ :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide : 0 < R))
    (Nat.mul_pos (by decide : 0 < R) (Nat.lcmUpto_pos (k - 1))))
    (Nat.pow_pos (by decide : 0 < R))

section WeightPositivity

open private level_dvd_U from D5.S3.Combinatorics.SpectralGraph.CtlnCascade

private theorem weight_pos (k : ℕ) (hk : 3 ≤ k) (i : CoreIndex k) : 0 < weight k i := by
  have hM : 0 < M k := Nat.pow_pos (by decide : 0 < R)
  have hW : 0 < W₀ k := Nat.mul_pos (by decide : 0 < R) (Nat.lcmUpto_pos (k - 1))
  rcases i with u | (i | ⟨i, j⟩)
  · exact Nat.zero_lt_one
  · simp only [weight]
    split
    · exact hM
    · split
      · have hmass : k ≤ k * M k := by
          simpa only [mul_one] using Nat.mul_le_mul_left k (show 1 ≤ M k from hM)
        exact Nat.mul_pos (by omega) hW
      · split
        · exact hW
        · exact Nat.zero_lt_one
  · have hi := i.isLt
    have hℓ : i.val + 2 < k := by omega
    simp only [weight]
    split
    · have hdvd := level_dvd_U k (i.val + 2) (by omega) hℓ
      exact Nat.mul_pos (by omega)
        (Nat.div_pos (Nat.le_of_dvd (U_pos k _) hdvd) (by omega))
    · split
      · exact Nat.zero_lt_one
      · exact U_pos k _

end WeightPositivity

private theorem paddedNonedge_binary (k : ℕ) (i j : PaddedIndex k) :
    paddedNonedge k i j = 0 ∨ paddedNonedge k i j = 1 := by
  rcases i with u | i <;> rcases j with v | j
  · exact Or.inl rfl
  · by_cases h : j = hub k <;> simp [paddedNonedge, h]
  · exact Or.inl rfl
  · exact nonedge_zero_or_one k i j

section NonedgeEntries

open private hit nonedge_lower from D5.S3.Combinatorics.SpectralGraph.CtlnCascade

private theorem paddedNonedge_diag (k : ℕ) (i : PaddedIndex k) : paddedNonedge k i i = 0 := by
  rcases i with u | (u | i)
  · rfl
  · cases u
    change nonedge k (.inl ()) (.inl ()) = 0
    have hA : (Sum.inl () : CoreIndex k) ≠ nodeA k (k - 1) := by
      unfold nodeA
      split <;> exact Sum.inl_ne_inr
    have hP : (Sum.inl () : CoreIndex k) ≠ nodeP k (k - 1) := by
      unfold nodeP
      split <;> exact Sum.inl_ne_inr
    simp [nonedge, hit, hA, hP]
  · exact nonedge_lower k (i := i) (j := i) le_rfl

private theorem nonedge_two_hub (k : ℕ) : nonedge k (nodeTwo k) (hub k) = 1 := by
  change hit (hub k) (hub k) = 1
  simp [hit]

end NonedgeEntries

/-- Every size at or above the exponential threshold admits a witness at the exact ratio. -/
private theorem exists_exact_size_witness (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ^ (640 * k) ≤ n) :
    HasWitness n ((k : ℝ) - 1) := by
  classical
  obtain ⟨K, _, hK₀, hcard⟩ := exact_padding_size k n hk hn
  have hL : 0 < L k := by
    unfold L
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (U_pos k _)
  have hK : 0 < K := by
    apply lt_of_lt_of_le _ hK₀
    unfold K₀
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos hL)
  have hsize :
      10 * (32 : ℝ) ^ k * (16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) ^ 14 ≤ (K : ℝ) := by
    unfold K₀ L at hK₀
    exact_mod_cast hK₀
  let p : PaddedIndex k → ℕ := Sum.elim (fun _ : Unit => K) (weight k)
  have hp (i : PaddedIndex k) : 0 < p i := by
    rcases i with u | i
    · exact hK
    · exact weight_pos k hk i
  have hvertex : Fintype.card (Vertex p) = n := by
    rw [card_vertex, Fintype.sum_sum_type]
    change (∑ _ : Unit, K) + S k = n
    rw [Fintype.sum_unique]
    exact (Nat.add_comm K (S k)).trans hcard
  let e : Fin n ≃ Vertex p := (Fintype.equivFinOfCardEq hvertex).symm
  let B : Matrix (PaddedIndex k) (PaddedIndex k) ℝ := (paddedNonedge k).map Complex.re
  let N : Matrix (Fin n) (Fin n) ℝ := (blowupNonedge p B).submatrix e e
  have hBmap : B.map Complex.ofReal = paddedNonedge k := by
    apply Matrix.ext
    intro i j
    change Complex.ofReal (paddedNonedge k i j).re = paddedNonedge k i j
    rcases paddedNonedge_binary k i j with h | h <;> simp [h]

  obtain ⟨rStable, hrStable, hrStable₁, hstable⟩ := positiveStable_paddedQuotient k hk hsize
  obtain ⟨rSolve, hrSolve, _, hsolve⟩ :=
    exists_positive_paddedQuotient_solution k hk (K := (K : ℝ)) (Nat.cast_nonneg K)
  let r := min rStable rSolve
  have hr : 0 < r := lt_min hrStable hrSolve
  have hr₁ : r ≤ 1 := (min_le_left rStable rSolve).trans hrStable₁
  let q : ℝ := (k : ℝ) - 1
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq : 1 < q := by
    dsimp only [q]
    linarith
  obtain ⟨ε, hε, hnondegenerate⟩ :=
    exists_nondegenerate_in_Ioo N hq hr (fun _ he => ⟨he.1, he.2.trans_le hr₁⟩)
  have hε₁ : ε < 1 := hε.2.trans_le hr₁
  have hden : 0 < 1 - ε := sub_pos.mpr hε₁
  let δ := q * ε / (1 - ε)
  have hδpos : 0 < δ := div_pos (mul_pos (zero_lt_one.trans hq) hε.1) hden
  have hδ : δ * (1 - ε) = q * ε := div_mul_cancel₀ _ hden.ne'
  have hratio : δ * (1 - ε) / ε = q := by
    rw [hδ, mul_div_cancel_right₀ _ hε.1.ne']
  have hlegal : ε < δ / (1 + δ) := by
    apply (lt_div_iff₀ (add_pos zero_lt_one hδpos)).2
    have h := mul_lt_mul_of_pos_right hq hε.1
    rw [one_mul, ← hδ] at h
    linarith only [h]

  have hquot : paddedQuotient k (K : ℝ) ε δ = (quotientMatrix p B ε δ).map Complex.ofReal := by
    rw [quotientMatrix_ofReal, hBmap]
    exact paddedQuotient_eq_quotientMatrix k K ε δ
  obtain ⟨y, hypos, hy⟩ := hsolve ε hε.1 (hε.2.trans_le (min_le_right rStable rSolve))
  have hyReal : quotientMatrix p B ε δ *ᵥ y = 1 := by
    funext i
    apply Complex.ofReal_injective
    change Complex.ofRealHom ((quotientMatrix p B ε δ *ᵥ y) i) = (1 : ℂ)
    rw [RingHom.map_mulVec]
    change ((quotientMatrix p B ε δ).map Complex.ofReal *ᵥ
      (fun j => Complex.ofReal (y j))) i = (1 : ℂ)
    rw [← hquot]
    exact congrFun hy i
  obtain ⟨x, hxpos, hx⟩ :=
    (exists_positive_solution_iff p B ε δ hp hε.1).mpr ⟨y, hypos, hyReal⟩
  have hsQuot : PositiveStable (paddedQuotient k (K : ℝ) ε δ) :=
    hstable ε hε.1 (hε.2.trans_le (min_le_left rStable rSolve))
  have hsBlowup : PositiveStable ((blowupMatrix p B ε δ).map Complex.ofReal) := by
    rw [hquot, quotientMatrix_ofReal, hBmap] at hsQuot
    rw [blowupMatrix_ofReal, hBmap]
    exact (positiveStable_blowupMatrix_iff p (paddedNonedge k) ε δ hp hε.1).mpr hsQuot

  let A := ctlnMatrix N q ε
  have hA : A = (blowupMatrix p B ε δ).submatrix e e := by
    exact (ctlnMatrixWithParameters_submatrix (blowupNonedge p B) ε δ e e.injective).symm
  have hxFin : A *ᵥ (x ∘ e) = 1 := by
    rw [hA, Matrix.submatrix_mulVec_equiv]
    have hcomp : (x ∘ e) ∘ e.symm = x := by
      funext a
      simp
    rw [hcomp, hx] <;> rfl
  have hsFin : PositiveStable (A.map Complex.ofReal) := by
    intro z hz
    rw [hA, ← Matrix.submatrix_map]
    have hshift :
        (z • (1 : Matrix (Vertex p) (Vertex p) ℂ) -
          (blowupMatrix p B ε δ).map Complex.ofReal).submatrix e e =
        z • (1 : Matrix (Fin n) (Fin n) ℂ) -
          ((blowupMatrix p B ε δ).map Complex.ofReal).submatrix e e := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, e.injective.eq_iff]
    rw [← hshift, Matrix.det_submatrix_equiv_self]
    exact hsBlowup z hz

  refine ⟨hq, N, ?_, ?_, ?_, ε, δ, hε.1, hε₁, hδpos, hlegal, hratio, ?_⟩
  · intro i j
    change (paddedNonedge k (e i).1 (e j).1).re = 0 ∨
      (paddedNonedge k (e i).1 (e j).1).re = 1
    rcases paddedNonedge_binary k (e i).1 (e j).1 with h | h <;> simp [h]
  · intro i
    change (paddedNonedge k (e i).1 (e i).1).re = 0
    rw [paddedNonedge_diag, Complex.zero_re]
  · let two : Vertex p := ⟨.inr (nodeTwo k), ⟨0, hp _⟩⟩
    let hubVertex : Vertex p := ⟨.inr (hub k), ⟨0, hp _⟩⟩
    refine ⟨e.symm two, e.symm hubVertex, ?_, ?_⟩
    · intro h
      have hc := congrArg (fun a : Vertex p => a.1) (e.symm.injective h)
      have hcore : nodeTwo k = hub k := Sum.inr.inj hc
      exact Sum.inr_ne_inl hcore
    · change B (e (e.symm two)).1 (e (e.symm hubVertex)).1 = 1
      simp only [Equiv.apply_symm_apply]
      change (nonedge k (nodeTwo k) (hub k)).re = 1
      simp [nonedge_two_hub]
  · change (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = 1) ∧
      PositiveStable (A.map Complex.ofReal) ∧ CtlnCascadeNondegeneracy.Nondegenerate A
    exact ⟨⟨x ∘ e, fun i => hxpos (e i), hxFin⟩, hsFin, hnondegenerate⟩

/-- The floor logarithm selects a witness for every size above the fixed threshold. -/
private theorem exists_exact_size_witness_of_log (n : ℕ) (hn : 2 ^ (1920 : ℕ) ≤ n) :
    HasWitness n (((Nat.log 2 n / 640 : ℕ) : ℝ) - 1) := by
  let k := Nat.log 2 n / 640
  have hlog : 1920 ≤ Nat.log 2 n := by
    set_option exponentiation.threshold 1920 in
    exact Nat.le_log_of_pow_le (b := 2) (x := 1920) (y := n) (by decide) hn
  have hk : 3 ≤ k := (Nat.le_div_iff_mul_le (by decide : 0 < (640 : ℕ))).2 hlog
  have hmul : 640 * k ≤ Nat.log 2 n := by
    rw [Nat.mul_comm 640]
    exact Nat.div_mul_le_self (Nat.log 2 n) 640
  have hnpos : 0 < n := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hn
  exact exists_exact_size_witness k n hk (Nat.pow_le_of_le_log hnpos.ne' hmul)

/-- The witnessed ratio is bounded below by a positive constant times the natural logarithm. -/
theorem exists_logarithmic_witnesses :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ q : ℝ, a * Real.log (n : ℝ) ≤ q ∧
      HasWitness n q := by
  refine ⟨1 / 1280, by norm_num, 2 ^ 1920, fun n hn => ?_⟩
  let k := Nat.log 2 n / 640
  refine ⟨(k : ℝ) - 1, ?_, exists_exact_size_witness_of_log n hn⟩
  have hlog : 1920 ≤ Nat.log 2 n := by
    set_option exponentiation.threshold 1920 in
    exact Nat.le_log_of_pow_le (b := 2) (x := 1920) (y := n) (by decide) hn
  have hk : 3 ≤ k := (Nat.le_div_iff_mul_le (by decide : 0 < (640 : ℕ))).2 hlog
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnpos : 0 < n := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hn
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n).succ := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n).le
  have hln := Real.log_le_log (show 0 < (n : ℝ) by exact_mod_cast hnpos) hpow
  rw [Real.log_pow] at hln
  have hlog₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)))
  have hlnBound : Real.log (n : ℝ) ≤ ((Nat.log 2 n).succ : ℝ) :=
    hln.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog₂)
  have hdiv : Nat.log 2 n < (k + 1) * 640 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < (640 : ℕ))).1 (Nat.lt_succ_self k)
  have hlogBound : ((Nat.log 2 n).succ : ℝ) ≤ 640 * ((k : ℝ) + 1) := by
    exact_mod_cast (show (Nat.log 2 n).succ ≤ 640 * (k + 1) by omega)
  linarith only [hlnBound, hlogBound, hkR]

end D5.S3.Combinatorics.SpectralGraph.CtlnCascadeExactSize
