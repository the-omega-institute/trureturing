/- GID: D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence
   generality: G
   mirror-B: none
   mirror-E: none
   anchors: [anzis2016jacobitrudi, barry2012hurwitz, garciaarmas2011hankel]
   digest: Finite joint vanishing counts for the two staircase parity families. -/

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

namespace StaircaseSchurIndependence

open Matrix
open scoped BigOperators

variable {F : Type*} [Field F]

/-- Complete homogeneous coordinates specialized from a single finite sample. -/
def coefficient {N : ℕ} (h : Fin (2 * N - 1) → F) (j : ℤ) : F :=
  if j = 0 then 1
  else if hj : 0 < j ∧ j.toNat ≤ 2 * N - 1 then
    h ⟨j.toNat - 1, by omega⟩
  else 0

/-- The Jacobi–Trudi determinant for the staircase of size `k`. -/
def staircaseDet (h : ℤ → F) (k : ℕ) : F :=
  (Matrix.of fun i j : Fin k => h ((k : ℤ) - 2 * (i.val : ℤ) + j.val)).det

private theorem coefficient_support {N k : ℕ} (h : Fin (2 * N - 1) → F)
    (hk : k ≤ N) (i j : Fin k) :
    coefficient h ((k : ℤ) - 2 * (i.val : ℤ) + j.val) =
      if k + j.val = 2 * i.val then 1
      else if hp : 2 * i.val < k + j.val then
        h ⟨k + j.val - 2 * i.val - 1, by omega⟩
      else 0 := by
  unfold coefficient
  split_ifs
  all_goals first | omega | congr 1
  apply Fin.ext
  simp
  omega

/-- The leading Hankel matrix on a sequence of moments. -/
def hankel (x : ℕ → F) (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => x (i.val + j.val)

omit [Field F] in
private theorem hankel_congr {x y : ℕ → F} {n : ℕ}
    (h : ∀ j, j + 2 ≤ 2 * n → x j = y j) : hankel x n = hankel y n := by
  ext i j
  exact h _ (by omega)

private theorem det_submatrix_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι F) (e f : κ ≃ ι) :
    (A.submatrix e f).det = 0 ↔ A.det = 0 := by
  have he : (A.submatrix e f) =
      (A.submatrix e e).submatrix id (f.trans e.symm) := by
    ext i j
    simp
  rw [he, Matrix.det_permute', Matrix.det_submatrix_equiv_self, mul_eq_zero]
  let unit := Units.map (Int.castRingHom F).toMonoidHom (Equiv.Perm.sign (f.trans e.symm))
  change ((unit : F) = 0 ∨ _) ↔ _
  simp [Units.ne_zero unit]

private def residual {r : ℕ} (x : ℕ → F) (c : Fin r → F) (j : ℕ) : F :=
  x (r + j) - ∑ l : Fin r, c l * x (j + l.val)

private noncomputable def recurrence (x : ℕ → F) (r : ℕ) : Fin r → F :=
  (hankel x r)⁻¹ *ᵥ fun j => x (r + j.val)

private theorem residual_initial (x : ℕ → F) {r : ℕ} (hr : (hankel x r).det ≠ 0)
    {j : ℕ} (hj : j < r) : residual x (recurrence x r) j = 0 := by
  have hv := congrFun
    (show hankel x r *ᵥ recurrence x r = fun k => x (r + k.val) by
      rw [recurrence, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr)]
      simp) ⟨j, hj⟩
  apply sub_eq_zero.mpr
  simpa [Matrix.mulVec, dotProduct, hankel, mul_comm] using hv.symm

private theorem recurrence_congr {x y : ℕ → F} {r : ℕ}
    (h : ∀ j, j < 2 * r → x j = y j) : recurrence x r = recurrence y r := by
  unfold recurrence
  rw [hankel_congr (fun j hj => h j (by omega))]
  congr 1
  funext j
  exact h _ (by omega)

private def elimination {r : ℕ} (c : Fin r → F) (s : ℕ) :
    Matrix (Fin (r + s)) (Fin (r + s)) F :=
  1 - Matrix.of fun i j =>
    if r ≤ i.val then ∑ l : Fin r, if j.val = i.val - r + l.val then c l else 0 else 0

private theorem elimination_det {r : ℕ} (c : Fin r → F) (s : ℕ) :
    (elimination c s).det = 1 := by
  have hz (i j : Fin (r + s)) (hij : i ≤ j) :
      (elimination c s) i j = (1 : Matrix (Fin (r + s)) (Fin (r + s)) F) i j := by
    have hlt : i.val ≤ j.val := hij
    simp only [elimination, Matrix.sub_apply, Matrix.of_apply]
    split
    · rw [Finset.sum_eq_zero]
      · exact sub_zero _
      · intro l _
        rw [ite_eq_right (by omega)]
    · exact sub_zero _
  rw [Matrix.det_of_isLowerTriangular _ (fun i j hij => by
    have hij' : i < j := hij
    rw [hz i j hij'.le, Matrix.one_apply, ite_eq_right hij'.ne])]
  simp [hz]

private theorem elimination_mul_apply (x : ℕ → F) {r s : ℕ} (c : Fin r → F)
    (i j : Fin (r + s)) :
    (elimination c s * hankel x (r + s)) i j =
      if r ≤ i.val then residual x c (i.val - r + j.val) else x (i.val + j.val) := by
  rw [elimination, sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply]
  simp only [hankel, Matrix.of_apply]
  split_ifs with hi
  · unfold residual
    rw [show r + (i.val - r + j.val) = i.val + j.val by omega]
    congr 1
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    let k : Fin (r + s) := ⟨i.val - r + l.val, by omega⟩
    calc
      (∑ a : Fin (r + s), if a.val = i.val - r + l.val then c l * x (a.val + j.val) else 0)
          = c l * x (k.val + j.val) := by
              rw [Finset.sum_eq_single k]
              · simp [k]
              · intro a _ ha
                exact ite_eq_right (fun he => ha (Fin.ext he))
              · simp
      _ = c l * x (i.val - r + j.val + l.val) := by
        change c l * x (i.val - r + l.val + j.val) = _
        rw [Nat.add_right_comm]
  · simp

-- García-Armas, Ghorpade and Ram, Lemmas 5.2–5.3.
private theorem hankel_next_zero_iff (x : ℕ → F) {r s : ℕ} (hs : 0 < s)
    (hr : (hankel x r).det ≠ 0) (c : Fin r → F)
    (hz : ∀ j < r + s - 1, residual x c j = 0) :
    (hankel x (r + s)).det = 0 ↔ residual x c (r + s - 1) = 0 := by
  let A := elimination c s * hankel x (r + s)
  have hdet : A.det = (hankel x (r + s)).det := by
    simp only [A, Matrix.det_mul, elimination_det, one_mul]
  let e : Fin r ⊕ Fin s ≃ Fin (r + s) := finSumFinEquiv
  let B : Matrix (Fin r) (Fin s) F := Matrix.of fun i j => x (i.val + (r + j.val))
  let D : Matrix (Fin s) (Fin s) F :=
    Matrix.of fun i j => residual x c (i.val + (r + j.val))
  have hblock : A.submatrix e e = Matrix.fromBlocks (hankel x r) B 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    all_goals
      simp only [A, Matrix.submatrix_apply, elimination_mul_apply, e, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
    · simp [B, hankel, show ¬r ≤ i.val by omega]
    · simp [B, show ¬r ≤ i.val by omega]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [ite_eq_left (by omega), show r + i.val - r + j.val = i.val + j.val by omega]
      exact hz _ (by omega)
    · simp [D]
  have hD : D.det = 0 ↔ residual x c (r + s - 1) = 0 := by
    let R := D.submatrix (Equiv.refl _) Fin.revPerm
    have ht : R.IsLowerTriangular := by
      intro i j hij
      change residual x c (i.val + (r + j.rev.val)) = 0
      exact hz _ (by rw [Fin.val_rev]; have : i.val < j.val := hij; omega)
    have hdiag (i : Fin s) : R i i = residual x c (r + s - 1) := by
      change residual x c (i.val + (r + i.rev.val)) = _
      congr 1
      rw [Fin.val_rev]
      omega
    rw [← det_submatrix_zero_iff D (Equiv.refl _) Fin.revPerm]
    change R.det = 0 ↔ _
    rw [Matrix.det_of_isLowerTriangular _ ht]
    simp [hdiag, hs.ne']
  rw [← hdet, ← Matrix.det_submatrix_equiv_self e A, hblock,
    Matrix.det_fromBlocks_zero₂₁, mul_eq_zero]
  simp [hr, hD]

private theorem zero_run_iff (x : ℕ → F) {r : ℕ} (hr : (hankel x r).det ≠ 0)
    (s : ℕ) :
    (∀ j, r < j → j ≤ r + s → (hankel x j).det = 0) ↔
      ∀ j < r + s, residual x (recurrence x r) j = 0 := by
  induction s with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨fun _ _ hj => residual_initial x hr hj, fun _ _ h₁ h₂ => by omega⟩
  | succ s ih =>
    constructor
    · intro h j hj
      have hz := ih.mp (fun k h₁ h₂ => h k h₁ (by omega))
      by_cases h' : j < r + s
      · exact hz j h'
      · have hej : j = r + s := by omega
        subst j
        exact (hankel_next_zero_iff x (Nat.succ_pos s) hr (recurrence x r)
          (fun k hk => hz k (by omega))).mp (h _ (by omega) le_rfl)
    · intro h j hj₁ hj₂
      have hz : ∀ k < r + s, residual x (recurrence x r) k = 0 :=
        fun k hk => h k (by omega)
      by_cases hj : j ≤ r + s
      · exact ih.mpr hz j hj₁ hj
      · have hej : j = r + (s + 1) := by omega
        subst j
        exact (hankel_next_zero_iff x (Nat.succ_pos s) hr (recurrence x r)
          (fun k hk => hz k (by omega))).mpr (h _ (by omega))

private def previousPattern (x : ℕ → F) (b : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ n → ((hankel x j).det = 0 ↔ b j = true)

private def previousNonzero (b : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun j => j = 0 ∨ b j = false

private theorem zero_mem_previousNonzero (b : ℕ → Bool) (n : ℕ) :
    0 ∈ previousNonzero b n := by simp [previousNonzero]

private def lastNonzero (b : ℕ → Bool) (n : ℕ) : ℕ :=
  (previousNonzero b n).max' ⟨0, zero_mem_previousNonzero b n⟩

private theorem lastNonzero_mem (b : ℕ → Bool) (n : ℕ) :
    lastNonzero b n ∈ previousNonzero b n := Finset.max'_mem _ _

private theorem lastNonzero_le (b : ℕ → Bool) (n : ℕ) : lastNonzero b n ≤ n := by
  have h := lastNonzero_mem b n
  simp only [previousNonzero, Finset.mem_filter, Finset.mem_range] at h
  omega

private theorem lastNonzero_after {b : ℕ → Bool} {n j : ℕ}
    (h₁ : lastNonzero b n < j) (h₂ : j ≤ n) : b j = true := by
  cases h : b j with
  | false =>
    have hj : j ∈ previousNonzero b n := by simp [previousNonzero, h, show j < n + 1 by omega]
    exact (Nat.not_lt_of_ge (Finset.le_max' _ _ hj) h₁).elim
  | true => rfl

private theorem lastNonzero_nonsingular {x : ℕ → F} {b : ℕ → Bool} {n : ℕ}
    (h : previousPattern x b n) : (hankel x (lastNonzero b n)).det ≠ 0 := by
  rcases (Finset.mem_filter.mp (lastNonzero_mem b n)).2 with hz | hn
  · simp [hz, Matrix.det_isEmpty]
  · by_cases hr : lastNonzero b n = 0
    · simp [hr, Matrix.det_isEmpty]
    · exact fun hd => Bool.false_ne_true
        (hn.symm.trans ((h _ (Nat.pos_of_ne_zero hr) (lastNonzero_le b n)).mp hd))

private theorem residual_congr {x y : ℕ → F} {r j : ℕ}
    (hrec : recurrence x r = recurrence y r)
    (h : ∀ k ≤ r + j, x k = y k) :
    residual x (recurrence x r) j = residual y (recurrence y r) j := by
  rw [residual, residual, hrec, h _ le_rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [h _ (by omega)]

-- The pivot can occur in a matrix from the earlier pattern. The residual
-- equations show that every earlier zero status is fixed below that pivot.
private theorem previousPattern_congr {x y : ℕ → F} {b : ℕ → Bool} {n : ℕ}
    (hxy : ∀ j < lastNonzero b n + n, x j = y j) :
    previousPattern x b n ↔ previousPattern y b n := by
  let r := lastNonzero b n
  have hrn : r ≤ n := lastNonzero_le b n
  have transfer {x y : ℕ → F} (hxy : ∀ j < r + n, x j = y j)
      (hx : previousPattern x b n) : previousPattern y b n := by
    have same (k : ℕ) (hk : k ≤ r) : hankel x k = hankel y k :=
      hankel_congr (fun j hj => hxy j (by omega))
    have hr : (hankel x r).det ≠ 0 := lastNonzero_nonsingular hx
    have hry : (hankel y r).det ≠ 0 := by rwa [← same r le_rfl]
    have hrec : recurrence x r = recurrence y r :=
      recurrence_congr (fun j hj => hxy j (by omega))
    have hradd : r + (n - r) = n := by omega
    have hz := (zero_run_iff x hr (n - r)).mp (fun j hj₁ hj₂ =>
      (hx j (by omega) (by omega)).mpr (lastNonzero_after hj₁ (by omega)))
    have hzy : ∀ j < r + (n - r), residual y (recurrence y r) j = 0 := by
      intro j hj
      rw [← residual_congr hrec (fun k hk => hxy k (by omega))]
      exact hz j hj
    intro k hk₁ hk₂
    by_cases hk : k ≤ r
    · rw [← same k hk]
      exact hx k hk₁ hk₂
    · simp only [lastNonzero_after (Nat.lt_of_not_ge hk) hk₂, iff_true]
      exact (zero_run_iff y hry (n - r)).mpr hzy k (by omega) (by omega)
  exact ⟨transfer hxy, transfer (fun j hj => (hxy j hj).symm)⟩

private theorem next_zero_iff {x : ℕ → F} {b : ℕ → Bool} {n : ℕ}
    (hx : previousPattern x b n) :
    (hankel x (n + 1)).det = 0 ↔
      x (lastNonzero b n + n) = ∑ l : Fin (lastNonzero b n),
        recurrence x (lastNonzero b n) l * x (n + l.val) := by
  let r := lastNonzero b n
  have hrn : r ≤ n := lastNonzero_le b n
  have hr : (hankel x r).det ≠ 0 := lastNonzero_nonsingular hx
  have he : r + (n - r + 1) = n + 1 := by omega
  have hz := (zero_run_iff x hr (n - r)).mp (fun j hj₁ hj₂ =>
    (hx j (by omega) (by omega)).mpr (lastNonzero_after hj₁ (by omega)))
  have hn := hankel_next_zero_iff x (Nat.succ_pos (n - r)) hr (recurrence x r)
    (fun j hj => hz j (by omega))
  rw [he] at hn
  simpa [residual, sub_eq_zero, r] using hn

end StaircaseSchurIndependence
