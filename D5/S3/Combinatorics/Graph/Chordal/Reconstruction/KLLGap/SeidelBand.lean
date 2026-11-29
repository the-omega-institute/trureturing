/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SeidelBand
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Correlated unit vectors force many small shifts of the signed Gram eigenvalues. -/
import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SpectralSelection

/-! # Seidel matrices of correlation cliques -/

compile_only_with_mathlib

namespace KLLChordalGap

open Matrix Finset
open scoped BigOperators RealInnerProductSpace

private noncomputable def seidel {n d : ℕ} (u : Fin n → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => if i = j then 0 else if 0 ≤ dot (u i) (u j) then 1 else -1

private theorem seidel_diag {n d : ℕ} (u : Fin n → Fin d → ℝ) (i : Fin n) :
    seidel u i i = 0 := by simp [seidel]

private theorem seidel_off {n d : ℕ} (u : Fin n → Fin d → ℝ)
    (i j : Fin n) (h : i ≠ j) : seidel u i j = 1 ∨ seidel u i j = -1 := by
  simp only [seidel, of_apply, ite_eq_right h]
  split <;> simp

private theorem seidel_hermitian {n d : ℕ} (u : Fin n → Fin d → ℝ) :
    ((seidel u).map (Int.castRingHom ℝ)).IsHermitian := by
  ext i j
  have hdot : dot (u j) (u i) = dot (u i) (u j) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  simp [seidel, conjTranspose_apply, hdot, eq_comm]

private theorem sum_off_diagonal {n : ℕ} (i : Fin n) (a : ℝ) :
    (∑ j : Fin n, if j = i then 0 else a) = ((n : ℝ) - 1) * a := by
  classical
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ _
  have he := sum_erase_add univ (fun j : Fin n => if j = i then (0 : ℝ) else a) hi
  rw [ite_eq_left rfl, add_zero] at he
  rw [← he]
  have hs : (∑ j ∈ univ.erase i, if j = i then (0 : ℝ) else a) =
      ∑ _j ∈ univ.erase i, a := by
    exact sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)
  rw [hs, sum_const, nsmul_eq_mul, card_erase_of_mem hi, card_univ, Fintype.card_fin,
    Nat.cast_sub (show 1 ≤ n from i.isLt.pos), Nat.cast_one]

/-- A clique of n unit directions with absolute inner products in a band
about 1/q gives a Seidel matrix with at least n−d eigenvalues near −q in
squared error. The total error is bounded directly from the Gram entries. -/
theorem seidel_near_of_vectors {n d : ℕ} (u : Fin n → Fin d → ℝ)
    (q h : ℝ) (hq : 0 < q)
    (hu : ∀ i, dot (u i) (u i) = 1)
    (hb : ∀ i j, i ≠ j → abs (|dot (u i) (u j)| - q⁻¹) ≤ h) :
    ∃ (S : Matrix (Fin n) (Fin n) ℤ)
      (hS : (S.map (Int.castRingHom ℝ)).IsHermitian)
      (t : Finset (Fin n)),
      (∀ i, S i i = 0) ∧ (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) ∧
      t.card = n - d ∧
      (∀ i, |hS.eigenvalues i| ≤ (n : ℝ) - 1) ∧
      (∑ i ∈ t, (hS.eigenvalues i + q)^2) ≤
        (n : ℝ) * ((n : ℝ) - 1) * (q * h)^2 := by
  classical
  let S := seidel u
  let A := S.map (Int.castRingHom ℝ)
  have hA : A.IsHermitian := seidel_hermitian u
  let U : Matrix (Fin n) (Fin d) ℝ := of u
  let G := U * Uᵀ
  let C := A + q • (1 : Matrix (Fin n) (Fin n) ℝ)
  let B := q • G
  have hG : G.IsHermitian := by
    simpa [G, conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self U
  have hB : B.IsHermitian := hG.smul (show IsSelfAdjoint q from rfl)
  have hC : C.IsHermitian := hA.add (isHermitian_one.smul (show IsSelfAdjoint q from rfl))
  have hg (i j : Fin n) : G i j = dot (u i) (u j) := by
    simp [G, U, dot, Matrix.mul_apply]
  have hBrank : B.rank ≤ d := by
    have he : B = (q • U) * Uᵀ := by simp [B, G, Matrix.smul_mul]
    rw [he]
    exact (rank_mul_le_left _ _).trans (by simpa using (q • U).rank_le_card_width)
  have heigen (i : Fin n) :
      C.toEuclideanLin (hA.eigenvectorBasis i) =
        (hA.eigenvalues i + q) • hA.eigenvectorBasis i := by
    have h := hA.mulVec_eigenvectorBasis i
    apply PiLp.ext
    intro j
    change (C *ᵥ ⇑(hA.eigenvectorBasis i)) j =
      ((hA.eigenvalues i + q) • hA.eigenvectorBasis i) j
    rw [show C = A + q • (1 : Matrix (Fin n) (Fin n) ℝ) by rfl,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h]
    simp [add_mul]
  obtain ⟨t, ht, henergy⟩ := low_eigenvalue_energy hC hB hA.eigenvectorBasis
    (fun i => hA.eigenvalues i + q) heigen
  have hts : n - d ≤ t.card := by simpa [ht] using Nat.sub_le_sub_left hBrank n
  obtain ⟨t', hsub, ht'⟩ := Finset.exists_subset_card_eq hts
  have hdiag (i : Fin n) : C i i - B i i = 0 := by
    simp [C, A, B, S, seidel_diag, hg, hu]
  have herr (i j : Fin n) (hij : i ≠ j) : |C i j - B i j| ≤ q * h := by
    have hdiff := hb i j hij
    rw [show C i j - B i j = A i j - q * dot (u i) (u j) by
      simp [C, B, hg, one_apply_ne hij]]
    by_cases hd : 0 ≤ dot (u i) (u j)
    · have hident : A i j - q * dot (u i) (u j) =
          -(q * (|dot (u i) (u j)| - q⁻¹)) := by
        simp [A, S, seidel, hij, hd, abs_of_nonneg hd]
        field_simp
        ring
      rw [hident, abs_neg, abs_mul, abs_of_pos hq]
      gcongr
    · have hd' := le_of_lt (lt_of_not_ge hd)
      have hident : A i j - q * dot (u i) (u j) =
          q * (|dot (u i) (u j)| - q⁻¹) := by
        simp [A, S, seidel, hij, hd, abs_of_nonpos hd']
        field_simp
        ring
      rw [hident, abs_mul, abs_of_pos hq]
      gcongr
  have hsum : (∑ i, ∑ j, (C i j - B i j)^2) ≤
      (n : ℝ) * ((n : ℝ) - 1) * (q * h)^2 := by
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else (q*h)^2 := by
        apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        split_ifs with hij
        · subst j
          simp [hdiag]
        · rw [← sq_abs (C i j - B i j)]
          gcongr
          exact herr i j (Ne.symm hij)
      _ = _ := by
        by_cases hn : n = 0
        · subst n
          simp
        · simp_rw [sum_off_diagonal]
          simp [nsmul_eq_mul]
          ring
  have hmax (i : Fin n) : |hA.eigenvalues i| ≤ (n : ℝ) - 1 := by
    let v := hA.eigenvectorBasis i
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
    obtain ⟨j, hj, hjmax⟩ := exists_max_image univ (fun j => |v j|) hne
    have hvj : 0 < |v j| := by
      by_contra! h
      have hvzero (k : Fin n) : v k = 0 :=
        abs_eq_zero.mp (le_antisymm ((hjmax k (mem_univ k)).trans h) (abs_nonneg _))
      have hz : v = 0 := PiLp.ext hvzero
      have hunit := hA.eigenvectorBasis.orthonormal.norm_eq_one i
      change ‖v‖ = 1 at hunit
      simp [hz] at hunit
    have hev := congrFun (hA.mulVec_eigenvectorBasis i) j
    change (∑ k, A j k * v k) = hA.eigenvalues i * v j at hev
    apply (le_of_mul_le_mul_right · hvj)
    rw [← abs_mul, ← hev]
    calc
      _ ≤ ∑ k, |A j k * v k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, if k = j then 0 else |v j| := by
        apply sum_le_sum fun k _ => ?_
        split_ifs with hk
        · subst k
          simp [A, S, seidel_diag]
        · have ha : |A j k| = 1 := by
            rcases seidel_off u j k (Ne.symm hk) with hk' | hk' <;> simp [A, S, hk']
          rw [abs_mul, ha, one_mul]
          exact hjmax k (mem_univ k)
      _ = _ := by
        exact sum_off_diagonal j _
  refine ⟨S, hA, t', seidel_diag u, seidel_off u, ht', hmax, ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    (henergy.trans hsum)

end KLLChordalGap
