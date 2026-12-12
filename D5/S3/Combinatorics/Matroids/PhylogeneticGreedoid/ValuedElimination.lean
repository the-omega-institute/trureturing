/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ValuedElimination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral echelon normalization and prefix-minor residue comparison. -/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Valuation.ValuationSubring

section

open scoped BigOperators

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Valuation

variable {K F Γ : Type*} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- A lower-triangular left factor acts on each prefix through its leading block. -/
theorem prefix_mul {R C : Type*} [Semiring R] {k n : ℕ} (hk : k ≤ n)
    (L : Matrix (Fin n) (Fin n) R) (M : Matrix (Fin n) C R)
    (hL : L.IsLowerTriangular) (s : Fin k → C) :
    (L * M).submatrix (Fin.castLE hk) s =
      L.submatrix (Fin.castLE hk) (Fin.castLE hk) * M.submatrix (Fin.castLE hk) s := by
  classical
  let e : Fin k ↪ Fin n := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  ext i j
  let f (b : Fin n) := L (Fin.castLE hk i) b * M b (s j)
  change (∑ b : Fin n, f b) = ∑ b : Fin k, f (e b)
  calc
    _ = ∑ b ∈ Finset.univ.map e, f b := by
      apply (Finset.sum_subset (Finset.subset_univ _) _).symm
      intro b _ hb
      have hib : Fin.castLE hk i < b := by
        change i.val < b.val
        have hbk : k ≤ b.val := by
          by_contra! h
          exact hb (Finset.mem_map.mpr ⟨⟨b.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        exact i.isLt.trans_le hbk
      have hz : L (Fin.castLE hk i) b = 0 := hL hib
      exact mul_eq_zero_of_left hz _
    _ = _ := Finset.sum_map Finset.univ e f

/-- The residue of an integral determinant survives exactly at valuation one. -/
theorem reduced_det_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Valuation K Γ) (ρ : v.valuationSubring →+* F)
    (hρ : ∀ x : v.valuationSubring, ρ x = 0 ↔ v (x : K) < 1)
    (B : Matrix ι ι v.valuationSubring) :
    (ρ.mapMatrix B).det ≠ 0 ↔ v (B.det : K) = 1 := by
  rw [← ρ.map_det, ne_eq, hρ]
  exact ⟨fun h => le_antisymm B.det.property (le_of_not_gt h), fun h => by simp [h]⟩

/-- Integral echelon normalization gives a single residue matrix for all row prefixes. -/
theorem reduced_prefix_minor_iff_of_echelon {n : ℕ} {C : Type*}
    (v : Valuation K Γ) (ρ : v.valuationSubring →+* F)
    (hρ : ∀ x : v.valuationSubring, ρ x = 0 ↔ v (x : K) < 1)
    (M : Matrix (Fin n) C K) (L : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) C v.valuationSubring)
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0)
    (hB : B.map v.valuationSubring.toSubring.subtype = L * M)
    (p : Fin n ↪ C) (hp_one : ∀ i, B i (p i) = 1)
    (hp_zero : ∀ i j, j < i → B i (p j) = 0)
    {k : ℕ} (hk : k ≤ n) (s : Fin k ↪ C) :
    ((B.map ρ).submatrix (Fin.castLE hk) s).det ≠ 0 ↔
      ∀ t : Fin k ↪ C,
        v ((M.submatrix (Fin.castLE hk) t).det) ≤
          v ((M.submatrix (Fin.castLE hk) s).det) := by
  let e : Fin k ↪ Fin n := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  let Lk := L.submatrix e e
  let ι := v.valuationSubring.toSubring.subtype
  have hLk : Lk.IsLowerTriangular := by
    intro i j hij
    exact hL hij
  have hc : v Lk.det ≠ 0 := by
    intro hz
    exact (hLk.det_ne_zero_iff.mpr (fun i => hdiag (e i))) (v.zero_iff.mp hz)
  have hdet (t : Fin k ↪ C) :
      ι (B.submatrix e t).det = Lk.det * (M.submatrix e t).det := by
    rw [ι.map_det]
    change ((B.map ι).submatrix e t).det = _
    rw [hB, ← Matrix.det_mul]
    exact congrArg Matrix.det (prefix_mul hk L M hL t)
  have hval (t : Fin k ↪ C) :
      v (ι (B.submatrix e t).det) = v Lk.det * v (M.submatrix e t).det := by
    rw [hdet, map_mul]
  have hint (t : Fin k ↪ C) : v Lk.det * v (M.submatrix e t).det ≤ 1 := by
    rw [← hval t]
    exact (B.submatrix e t).det.property
  let pivot := e.trans p
  have hpivot : (B.submatrix e pivot).det = 1 := by
    have hu : (B.submatrix e pivot).IsUpperTriangular := by
      intro i j hij
      exact hp_zero _ _ hij
    rw [Matrix.det_of_isUpperTriangular hu]
    exact Finset.prod_eq_one fun i _ => hp_one (e i)
  have hunit : v Lk.det * v (M.submatrix e pivot).det = 1 := by
    rw [← hval pivot, hpivot, map_one, map_one]
  change (ρ.mapMatrix (B.submatrix e s)).det ≠ 0 ↔ _
  rw [reduced_det_ne_zero_iff v ρ hρ]
  change v (ι (B.submatrix e s).det) = 1 ↔ _
  rw [hval s]
  constructor
  · intro hs t
    have h := hint t
    rw [← hs] at h
    exact le_of_mul_le_mul_left h (pos_of_ne_zero hc)
  · intro hs
    apply le_antisymm (hint s)
    rw [← hunit]
    exact mul_le_mul_of_nonneg_left (hs pivot) zero_le


end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Valuation

end

section

set_option autoImplicit false

open Finset

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Valuation

variable {K V : Type*} [Field K] [LinearOrderedCommGroupWithZero V]

private theorem normalize_prefix {n : ℕ} (v : Valuation K V)
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (k : ℕ) (hk : k ≤ n) :
    ∃ (L : Matrix (Fin n) (Fin n) K) (p : Fin n → Fin n),
      L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧
      (∀ i : Fin n, i.val < k → ∀ j, v ((L * M) i j) ≤ 1) ∧
      (∀ i : Fin n, i.val < k → (L * M) i (p i) = 1) ∧
      (∀ j : Fin n, j.val < k → ∀ i, j < i → (L * M) i (p j) = 0) := by
  classical
  induction k with
  | zero =>
    refine ⟨1, id, Matrix.blockTriangular_one, fun i => ?_, ?_, ?_, ?_⟩
    · simp
    · intro i hi
      omega
    · intro i hi
      omega
    · intro j hj
      omega
  | succ k ih =>
    obtain ⟨L, p, hL, hd, hint, hone, hzero⟩ := ih (by omega)
    let i : Fin n := ⟨k, by omega⟩
    let A := L * M
    have hA : A.det ≠ 0 := by
      rw [show A = L * M from rfl, Matrix.det_mul]
      exact mul_ne_zero (hL.det_ne_zero_iff.mpr hd) hM
    obtain ⟨c, _, hc⟩ := Finset.exists_max_image univ (fun j => v (A i j))
      ⟨i, mem_univ _⟩
    have hc' (j : Fin n) : v (A i j) ≤ v (A i c) := hc j (mem_univ _)
    have hu : A i c ≠ 0 := by
      intro hz
      apply hA (Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_)
      apply v.zero_iff.mp
      specialize hc' j
      rwa [hz, map_zero, nonpos_iff_eq_zero] at hc'
    let f (r : Fin n) : K := if r = i then (A i c)⁻¹ else 1
    let g (r : Fin n) : K := if i < r then -(A r c / A i c) else 0
    let E : Matrix (Fin n) (Fin n) K :=
      Matrix.diagonal f + Matrix.of fun r j => if j = i then g r else 0
    have hE : E.IsLowerTriangular := by
      intro r j (hrj : r < j)
      dsimp only [E]
      rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hrj.ne, zero_add]
      change (if j = i then g r else 0) = 0
      by_cases hji : j = i
      · subst j
        simp [g, not_lt_of_gt hrj]
      · simp [hji]
    have hEd (r : Fin n) : E r r = f r := by
      dsimp only [E]
      rw [Matrix.add_apply, Matrix.diagonal_apply_eq]
      change f r + (if r = i then g r else 0) = f r
      by_cases hr : r = i
      · subst r
        simp [g]
      · simp [hr]
    have hEL : (E * L).IsLowerTriangular := hE.mul hL
    have hdiag : ∀ r, (E * L) r r ≠ 0 := by
      apply hEL.det_ne_zero_iff.mp
      rw [Matrix.det_mul]
      refine mul_ne_zero (hE.det_ne_zero_iff.mpr ?_) (hL.det_ne_zero_iff.mpr hd)
      intro r
      change E r r ≠ 0
      rw [hEd]
      by_cases hr : r = i <;> simp [f, hr, hu]
    have hmul (r j : Fin n) :
        ((E * L) * M) r j = f r * A r j + g r * A i j := by
      rw [Matrix.mul_assoc]
      change (E * A) r j = _
      dsimp only [E]
      rw [add_mul, Matrix.add_apply, Matrix.diagonal_mul]
      congr 1
      simp [Matrix.mul_apply, ite_mul]
    have hbefore (r : Fin n) (hr : r < i) (j : Fin n) : ((E * L) * M) r j = A r j := by
      simp [hmul, f, g, hr.ne, not_lt_of_gt hr]
    have hat (j : Fin n) : ((E * L) * M) i j = A i j / A i c := by
      simp [hmul, f, g, div_eq_mul_inv, mul_comm]
    have hclear (r : Fin n) (hr : i < r) : ((E * L) * M) r c = 0 := by
      simp [hmul, f, g, hr.ne', hr, div_mul_cancel₀ _ hu]
    let p' (j : Fin n) := if j = i then c else p j
    refine ⟨E * L, p', hE.mul hL, hdiag, ?_, ?_, ?_⟩
    · intro r hr j
      by_cases hri : r = i
      · subst r
        rw [hat, v.map_div]
        exact (div_le_one₀ (pos_of_ne_zero (v.zero_iff.not.mpr hu))).mpr (hc' j)
      · have hr' : r < i := by
          have hval : r.val ≠ k := fun h => hri (Fin.ext h)
          exact show r.val < k by omega
        rw [hbefore r hr']
        exact hint r hr' j
    · intro r hr
      by_cases hri : r = i
      · subst r
        simp [p', hat, hu]
      · have hr' : r < i := by
          have hval : r.val ≠ k := fun h => hri (Fin.ext h)
          exact show r.val < k by omega
        rw [hbefore r hr']
        simpa [p', hri] using hone r hr'
    · intro j hj r hjr
      by_cases hji : j = i
      · subst j
        simpa [p'] using hclear r hjr
      · have hj' : j < i := by
          have hval : j.val ≠ k := fun h => hji (Fin.ext h)
          exact show j.val < k by omega
        have h₁ := hzero j hj' r hjr
        have h₂ := hzero j hj' i hj'
        simp [p', hji, hmul, A, h₁, h₂]

theorem exists_echelon {n : ℕ} (v : Valuation K V)
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    ∃ (L : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin n) v.valuationSubring)
      (p : Fin n ↪ Fin n),
      L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧
      B.map v.valuationSubring.toSubring.subtype = L * M ∧
      (∀ i, B i (p i) = 1) ∧ (∀ i j, j < i → B i (p j) = 0) := by
  obtain ⟨L, p, hL, hd, hi, hp, hz⟩ := normalize_prefix v M hM n le_rfl
  have hp' (i : Fin n) : (L * M) i (p i) = 1 := hp i i.isLt
  have hz' (i j : Fin n) (hji : j < i) : (L * M) i (p j) = 0 := hz j j.isLt i hji
  have hpinj : Function.Injective p := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (one_ne_zero (α := K) (by simpa [he, hp' j] using hz' j i h)).elim
    · exact h
    · exact (one_ne_zero (α := K) (by simpa [← he, hp' i] using hz' i j h)).elim
  let B : Matrix (Fin n) (Fin n) v.valuationSubring :=
    Matrix.of fun i j => ⟨(L * M) i j, hi i i.isLt j⟩
  exact ⟨L, B, ⟨p, hpinj⟩, hL, hd, rfl, fun i => Subtype.ext (hp' i),
    fun i j h => Subtype.ext (hz' i j h)⟩

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Valuation

end
