/- GID: D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hankel/StaircaseSchurIndependence
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.NonsingularInverse]
   utility: none
   digest: Finite joint vanishing counts for the two staircase parity families. -/

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/- admission_basis: open-problem-resolution (#37295; Proved)
   joint_pattern_card: proof_shape: content. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Hankel.StaircaseSchurIndependence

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
private def hankel (x : ℕ → F) (n : ℕ) : Matrix (Fin n) (Fin n) F :=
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

/-- Read a finite sample as a sequence, using zero outside its support. -/
private def moment {L : ℕ} (x : Fin L → F) (j : ℕ) : F :=
  if hj : j < L then x ⟨j, hj⟩ else 0

open scoped Classical in
private theorem pivot_card {L n : ℕ} [Fintype F] (b : ℕ → Bool)
    (hn : 2 * n < L) :
    Fintype.card F * Fintype.card {x : Fin L → F // previousPattern (moment x) b (n + 1)} =
      Fintype.card {x : Fin L → F // previousPattern (moment x) b n} *
        (if b (n + 1) then 1 else Fintype.card F - 1) := by
  classical
  let r := lastNonzero b n
  have hr : r ≤ n := lastNonzero_le b n
  let t : Fin L := ⟨r + n, by omega⟩
  let A := {i : Fin L // i ≠ t} → F
  let e : (Fin L → F) ≃ F × A := Equiv.funSplitAt t F
  let x (a : F) (y : A) := moment (e.symm (a, y))
  let P (y : A) := previousPattern (x 0 y) b n
  let root (y : A) : F := ∑ l : Fin r, recurrence (x 0 y) r l * x 0 y (n + l.val)
  have hprefix (a : F) (y : A) (j : ℕ) (hj : j < r + n) : x a y j = x 0 y j := by
    have hL : j < L := by omega
    have hne : (⟨j, hL⟩ : Fin L) ≠ t := fun h => by
      have hval := congrArg Fin.val h
      change j = r + n at hval
      omega
    have eval (p : F × A) : e.symm p ⟨j, hL⟩ = p.2 ⟨⟨j, hL⟩, hne⟩ :=
      congrFun (congrArg Prod.snd (e.apply_symm_apply p)) ⟨⟨j, hL⟩, hne⟩
    simp only [x, moment, dite_eq_left hL, eval]
  have hprior (a : F) (y : A) : previousPattern (x a y) b n ↔ P y :=
    previousPattern_congr (hprefix a y)
  have hroot (a : F) (y : A) (hy : P y) :
      (hankel (x a y) (n + 1)).det = 0 ↔ a = root y := by
    have hrec : recurrence (x a y) r = recurrence (x 0 y) r :=
      recurrence_congr (fun j hj => hprefix a y j (by omega))
    rw [next_zero_iff ((hprior a y).mpr hy)]
    change x a y (r + n) = _ ↔ a = root y
    have ht : x a y (r + n) = a := by
      simp only [x, moment, dite_eq_left (show r + n < L by omega)]
      exact congrArg Prod.fst (e.apply_symm_apply (a, y))
    rw [ht, hrec]
    unfold root
    have he : (∑ l : Fin r, recurrence (x 0 y) r l * x a y (n + l.val)) =
        ∑ l : Fin r, recurrence (x 0 y) r l * x 0 y (n + l.val) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hprefix a y (n + l.val) (by omega)]
    rw [he]
  have hstep (a : F) (y : A) :
      previousPattern (x a y) b (n + 1) ↔
        (a = root y ↔ b (n + 1) = true) ∧ P y := by
    constructor
    · intro hp
      have hy := (hprior a y).mp (fun j hj₁ hj₂ => hp j hj₁ (by omega))
      exact ⟨(hroot a y hy).symm.trans (hp (n + 1) (by omega) le_rfl), hy⟩
    · rintro ⟨ha, hy⟩ j hj₁ hj₂
      by_cases hj : j ≤ n
      · exact (hprior a y).mpr hy j hj₁ hj
      · have he : j = n + 1 := by omega
        subst j
        exact (hroot a y hy).trans ha
  let translate : F × A ≃ F × A :=
    { toFun := fun p => (p.1 - root p.2, p.2)
      invFun := fun p => (p.1 + root p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hc : Fintype.card {x : Fin L → F // previousPattern (moment x) b n} =
      Fintype.card F * Fintype.card {y : A // P y} := by
    let equiv := Equiv.subtypeEquiv e (q := fun p : F × A => True ∧ P p.2)
      (fun u => by
        have h := hprior (e u).1 (e u).2
        simpa [x] using h)
    rw [Fintype.card_congr (equiv.trans (Equiv.subtypeProdEquivProd (p := fun _ : F => True) (q := P))), Fintype.card_prod]
    simp
  have hs : Fintype.card {x : Fin L → F // previousPattern (moment x) b (n + 1)} =
      Fintype.card {a : F // a = 0 ↔ b (n + 1) = true} * Fintype.card {y : A // P y} := by
    let equiv := Equiv.subtypeEquiv (e.trans translate)
      (q := fun p : F × A => (p.1 = 0 ↔ b (n + 1) = true) ∧ P p.2)
      (fun u => by
        have h := hstep (e u).1 (e u).2
        simpa [x, translate, sub_eq_zero] using h)
    rw [Fintype.card_congr (equiv.trans (Equiv.subtypeProdEquivProd
      (p := fun a : F => a = 0 ↔ b (n + 1) = true) (q := P))), Fintype.card_prod]
  have hnum : Fintype.card {a : F // a = 0 ↔ b (n + 1) = true} =
      (if b (n + 1) then 1 else Fintype.card F - 1) := by
    cases b (n + 1)
    · simpa only [Bool.false_eq_true, iff_false, ite_false, Fintype.card_subtype_eq] using (Fintype.card_subtype_compl (fun a : F => a = 0))
    · simpa only [iff_true, ite_true] using (Fintype.card_subtype_eq (0 : F))
  rw [hs, hc, hnum]
  ac_rfl

private def nonzeros (b : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun j => b j = false

open scoped Classical in
private theorem full_pattern_card {L : ℕ} [Fintype F] (b : ℕ → Bool)
    (n : ℕ) (hn : 2 * n ≤ L + 1) :
    Fintype.card {x : Fin L → F // previousPattern (moment x) b n} =
      Fintype.card F ^ (L - n) * (Fintype.card F - 1) ^ (nonzeros b n).card := by
  classical
  induction n with
  | zero =>
    have h (x : Fin L → F) : previousPattern (moment x) b 0 := fun _ _ _ => by omega
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv h)]
    simp [nonzeros]
  | succ n ih =>
    let q := Fintype.card F
    have hq : 0 < q := Fintype.card_pos
    have hstep := pivot_card (F := F) (L := L) b (n := n) (by omega)
    rw [ih (by omega)] at hstep
    have hpow : L - n = (L - (n + 1)) + 1 := by omega
    have hset : nonzeros b (n + 1) =
        if b (n + 1) then nonzeros b n else insert (n + 1) (nonzeros b n) := by
      ext j
      cases h : b (n + 1) <;>
        simp [nonzeros, Finset.mem_Icc] <;> grind
    have hnot : n + 1 ∉ nonzeros b n := by simp [nonzeros]
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [hstep, hpow, pow_succ, hset]
    cases b (n + 1) <;>
      simp [q, Finset.card_insert_of_notMem hnot, pow_succ, mul_assoc, mul_comm, mul_left_comm]

private def selectedPattern (x : ℕ → F) (S Z : Finset ℕ) : Prop :=
  ∀ j ∈ S, (hankel x j).det = 0 ↔ j ∈ Z

open scoped Classical in
private theorem selected_pattern_card {L : ℕ} [Fintype F] (n : ℕ) (hn : 2 * n ≤ L + 1)
    (S Z : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n) (hZ : Z ⊆ S) :
    Fintype.card {x : Fin L → F // selectedPattern (moment x) S Z} =
      Fintype.card F ^ (L - S.card) * (Fintype.card F - 1) ^ (S.card - Z.card) := by
  classical
  induction hdS : n - S.card using Nat.strong_induction_on generalizing S Z with
  | h d ih =>
    have hc : S.card ≤ n := by simpa [Nat.card_Icc] using Finset.card_le_card hS
    have hz : Z.card ≤ S.card := Finset.card_le_card hZ
    by_cases hfull : S = Finset.Icc 1 n
    · subst S
      let b (j : ℕ) : Bool := decide (j ∈ Z)
      have hp (x : Fin L → F) :
          selectedPattern (moment x) (Finset.Icc 1 n) Z ↔ previousPattern (moment x) b n := by
        simp [selectedPattern, previousPattern, b, Finset.mem_Icc, Nat.one_le_iff_ne_zero,
          Nat.pos_iff_ne_zero, and_imp]
      have hnzs : nonzeros b n = Finset.Icc 1 n \ Z := by
        ext j
        simp [nonzeros, b]
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hp), full_pattern_card b n hn, hnzs,
        Finset.card_sdiff_of_subset hZ, Nat.card_Icc]
      simp
    · have hmiss : ¬ Finset.Icc 1 n ⊆ S := fun h => hfull (Finset.Subset.antisymm hS h)
      obtain ⟨j, hj, hnj⟩ : ∃ j ∈ Finset.Icc 1 n, j ∉ S := by
        by_contra! h
        exact hmiss h
      have hjZ : j ∉ Z := fun h => hnj (hZ h)
      have hi : insert j S ⊆ Finset.Icc 1 n := Finset.insert_subset hj hS
      have hcard : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hnj
      have hc' : (insert j S).card ≤ n := by simpa [Nat.card_Icc] using Finset.card_le_card hi
      have hd : n - (insert j S).card < d := by omega
      let P (x : Fin L → F) := selectedPattern (moment x) (insert j S) (insert j Z)
      let Q (x : Fin L → F) := selectedPattern (moment x) (insert j S) Z
      have hp (x : Fin L → F) :
          P x ↔ selectedPattern (moment x) S Z ∧ (hankel (moment x) j).det = 0 := by
        have he (k : ℕ) (hk : k ∈ S) : k ≠ j := fun h => hnj (h ▸ hk)
        simp only [P, selectedPattern, Finset.forall_mem_insert, Finset.mem_insert_self, iff_true]
        have hins (k : ℕ) (hk : k ∈ S) : k ∈ insert j Z ↔ k ∈ Z := by
          simp [he k hk]
        exact and_comm.trans (and_congr (forall₂_congr fun k hk => iff_congr Iff.rfl (hins k hk)) Iff.rfl)
      have hq (x : Fin L → F) :
          Q x ↔ selectedPattern (moment x) S Z ∧ (hankel (moment x) j).det ≠ 0 := by
        simp only [Q, selectedPattern, Finset.forall_mem_insert, hjZ, iff_false]
        exact and_comm
      have hdis : Disjoint P Q := by
        intro R hRP hRQ x hRx
        exact ((hq x).mp (hRQ x hRx)).2 ((hp x).mp (hRP x hRx)).2
      have he (x : Fin L → F) : selectedPattern (moment x) S Z ↔ P x ∨ Q x := by
        rw [hp, hq, ← and_or_left]
        exact (and_iff_left (em _)).symm
      rw [Fintype.card_congr (Equiv.subtypeEquivRight he), Fintype.card_subtype_or_disjoint P Q hdis]
      have hpcount := ih _ hd (insert j S) (insert j Z) hi
        (Finset.insert_subset (Finset.mem_insert_self _ _) (hZ.trans (Finset.subset_insert _ _))) rfl
      have hqcount := ih _ hd (insert j S) Z hi (hZ.trans (Finset.subset_insert _ _)) rfl
      change Fintype.card {x : Fin L → F // selectedPattern (moment x) (insert j S) (insert j Z)} +
        Fintype.card {x : Fin L → F // selectedPattern (moment x) (insert j S) Z} = _
      rw [hpcount, hqcount, hcard, Finset.card_insert_of_notMem hjZ]
      have heL : L - S.card = (L - (S.card + 1)) + 1 := by omega
      have heZ : S.card + 1 - Z.card = (S.card - Z.card) + 1 := by omega
      have hqpos : 0 < Fintype.card F := Fintype.card_pos
      rw [heL, heZ, show S.card + 1 - (Z.card + 1) = S.card - Z.card by omega]
      let a := Fintype.card F ^ (L - (S.card + 1))
      let b := (Fintype.card F - 1) ^ (S.card - Z.card)
      rw [pow_succ, pow_succ]
      change a * b + a * (b * (Fintype.card F - 1)) = a * Fintype.card F * b
      calc
        _ = a * b * (1 + (Fintype.card F - 1)) := by ring
        _ = _ := by rw [show 1 + (Fintype.card F - 1) = Fintype.card F by omega]; ac_rfl

-- The left coordinates are the odd zero-based positions.
private def parityIndex (p m : ℕ) (hpm : p ≤ m) (hmp : m ≤ p + 1) :
    Fin p ⊕ Fin m → Fin (p + m)
  | .inl i => ⟨2 * i.val + 1, by omega⟩
  | .inr i => ⟨2 * i.val, by omega⟩

private noncomputable def parityEquiv (p m : ℕ) (hpm : p ≤ m) (hmp : m ≤ p + 1) :
    Fin p ⊕ Fin m ≃ Fin (p + m) :=
  Equiv.ofBijective (parityIndex p m hpm hmp) ⟨by
    intro x y h
    have hv := congrArg Fin.val h
    rcases x with x | x <;> rcases y with y | y
    all_goals simp only [parityIndex] at hv
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega)), by
    intro i
    by_cases h : i.val % 2 = 1
    · exact ⟨.inl ⟨i.val / 2, by omega⟩, Fin.ext (by change 2 * (i.val / 2) + 1 = i.val; omega)⟩
    · exact ⟨.inr ⟨i.val / 2, by omega⟩, Fin.ext (by change 2 * (i.val / 2) = i.val; omega)⟩⟩

private def evenSeries {N : ℕ} (a : Fin (N - 1) → F) (j : ℕ) : F :=
  if j = 0 then 1 else moment a (j - 1)

private def convolve (a ρ : ℕ → F) (j : ℕ) : F :=
  ∑ l ∈ Finset.range (j + 1), ρ l * a (j - l)

private def numerator (N : ℕ) (a : Fin (N - 1) → F) (ρ : Fin N → F) (j : Fin N) : F :=
  convolve (evenSeries a) (moment ρ) j.val

private theorem numerator_injective (N : ℕ) (a : Fin (N - 1) → F) :
    Function.Injective (numerator N a) := by
  intro x y h
  suffices hh : ∀ j : ℕ, ∀ hj : j < N, x ⟨j, hj⟩ = y ⟨j, hj⟩ by
    funext j
    exact hh j.val j.isLt
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he := congrFun h (⟨j, hj⟩ : Fin N)
    change convolve (evenSeries a) (moment x) j = convolve (evenSeries a) (moment y) j at he
    have hs :
        (∑ l ∈ Finset.range j, moment x l * evenSeries a (j - l)) =
          ∑ l ∈ Finset.range j, moment y l * evenSeries a (j - l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hlt := Finset.mem_range.mp hl
      simp only [moment, dite_eq_left (show l < N by omega)]
      rw [ih l hlt (by omega)]
    simp only [convolve, Finset.sum_range_succ, Nat.sub_self,
      show evenSeries a 0 = 1 from rfl, mul_one] at he
    rw [hs, add_right_inj] at he
    simpa [moment, hj] using he

private noncomputable def sampleEquiv (N : ℕ) (hN : 1 ≤ N) :
    (Fin (2 * N - 1) → F) ≃ (Fin (N - 1) → F) × (Fin N → F) :=
  let e := (parityEquiv (N - 1) N (by omega) (by omega)).trans
    (finCongr (show N - 1 + N = 2 * N - 1 by omega))
  (Equiv.arrowCongr e.symm (Equiv.refl F)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem sample_even {N : ℕ} (hN : 1 ≤ N) (a : Fin (N - 1) → F) (b : Fin N → F)
    {j : ℕ} (hj : j < N) :
    coefficient ((sampleEquiv N hN).symm (a, b)) ((2 * j : ℕ) : ℤ) = evenSeries a j := by
  by_cases hz : j = 0
  · simp [hz, coefficient, evenSeries]
  · have ht : 0 < (↑(2 * j) : ℤ) ∧ 2 * j ≤ 2 * N - 1 := by omega
    simp only [coefficient, ite_eq_right (show (↑(2 * j) : ℤ) ≠ 0 by omega),
      dite_eq_left ht, Int.toNat_natCast, evenSeries, ite_eq_right hz, moment,
      dite_eq_left (show j - 1 < N - 1 by omega)]
    let i : Fin (N - 1) := ⟨j - 1, by omega⟩
    have he : (⟨2 * j - 1, by omega⟩ : Fin (2 * N - 1)) =
        (finCongr (show N - 1 + N = 2 * N - 1 by omega))
          (parityEquiv (N - 1) N (by omega) (by omega) (.inl i)) := by
      apply Fin.ext
      change 2 * j - 1 = 2 * (j - 1) + 1
      omega
    rw [he]
    change _ = a i
    simp [sampleEquiv]

private theorem sample_odd {N : ℕ} (hN : 1 ≤ N) (a : Fin (N - 1) → F) (b : Fin N → F)
    {j : ℕ} (hj : j < N) :
    coefficient ((sampleEquiv N hN).symm (a, b)) ((2 * j + 1 : ℕ) : ℤ) = b ⟨j, hj⟩ := by
  have ht : 0 < (↑(2 * j + 1) : ℤ) ∧ 2 * j + 1 ≤ 2 * N - 1 := by omega
  simp only [coefficient, ite_eq_right (show (↑(2 * j + 1) : ℤ) ≠ 0 by omega),
    dite_eq_left ht, Int.toNat_natCast, Nat.add_sub_cancel]
  let i : Fin N := ⟨j, hj⟩
  have he : (⟨2 * j, by omega⟩ : Fin (2 * N - 1)) =
      (finCongr (show N - 1 + N = 2 * N - 1 by omega))
        (parityEquiv (N - 1) N (by omega) (by omega) (.inr i)) := rfl
  rw [he]
  change _ = b i
  simp [sampleEquiv]

private theorem staircase_to_hurwitz (h : ℤ → F) (k : ℕ) :
    staircaseDet h k = (Matrix.of fun i j : Fin k => h (2 * (j.val : ℤ) + 1 - i.val)).det := by
  rw [staircaseDet, ← Matrix.det_submatrix_equiv_self Fin.revPerm, ← Matrix.det_transpose]
  congr 1
  ext i j
  change h ((k : ℤ) - 2 * (j.rev.val : ℤ) + i.rev.val) = _
  congr 1
  simp only [Fin.val_rev]
  omega

private def toeplitz (a : ℕ → F) (k : ℕ) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j => if i.val ≤ j.val then a (j.val - i.val) else 0

private theorem toeplitz_det (a : ℕ → F) (ha : a 0 = 1) (k : ℕ) :
    (toeplitz a k).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := toeplitz a k) (fun i j hij => by
    have hij' : j.val < i.val := hij
    change (if i.val ≤ j.val then a (j.val - i.val) else 0) = 0
    exact ite_eq_right (Nat.not_le.mpr hij'))]
  simp [toeplitz, ha]

private def normalizedHurwitz (ρ : ℕ → F) (k : ℕ) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j => if i.val % 2 = 1 then
    (if j.val = i.val / 2 then 1 else 0)
    else if i.val / 2 ≤ j.val then ρ (j.val - i.val / 2) else 0

private theorem sum_shifted_convolve (a ρ : ℕ → F) (k j d : ℕ) (hj : j < k) :
    (∑ l : Fin k, if d ≤ l.val ∧ l.val ≤ j then ρ (l.val - d) * a (j - l.val) else 0) =
      if d ≤ j then convolve a ρ (j - d) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun l =>
    if d ≤ l ∧ l ≤ j then ρ (l - d) * a (j - l) else 0)]
  have hfilter : ((Finset.range k).filter fun l => d ≤ l ∧ l ≤ j) = Finset.Ico d (j + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hfilter, Finset.sum_Ico_eq_sum_range]
  split_ifs with hd
  · unfold convolve
    rw [show j + 1 - d = j - d + 1 by omega]
    apply Finset.sum_congr rfl
    intro l hl
    rw [show d + l - d = l by omega, show j - (d + l) = j - d - l by omega]
  · rw [show j + 1 - d = 0 by omega]
    simp

-- Barry's Hurwitz–Hankel quotient identity, Proposition 1.
private theorem hurwitz_factor {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N)
    (a : Fin (N - 1) → F) (ρ : Fin N → F) :
    normalizedHurwitz (moment ρ) k * toeplitz (evenSeries a) k =
      Matrix.of fun i j : Fin k =>
        coefficient ((sampleEquiv N hN).symm (a, numerator N a ρ)) (2 * (j.val : ℤ) + 1 - i.val) := by
  ext i j
  let d := i.val / 2
  rw [Matrix.mul_apply]
  by_cases hi : i.val % 2 = 1
  · simp only [normalizedHurwitz, Matrix.of_apply, ite_eq_left hi, ite_mul, one_mul, zero_mul]
    let t : Fin k := ⟨d, by dsimp [d]; omega⟩
    rw [Finset.sum_eq_single t]
    · change (if t.val = i.val / 2 then toeplitz (evenSeries a) k t j else 0) = _
      rw [ite_eq_left rfl]
      change (if d ≤ j.val then evenSeries a (j.val - d) else 0) = _
      by_cases hd : d ≤ j.val
      · have he : 2 * (j.val : ℤ) + 1 - i.val = (↑(2 * (j.val - d)) : ℤ) := by
          dsimp [d] at *
          omega
        rw [ite_eq_left hd, he, sample_even hN a (numerator N a ρ) (by omega)]
      · rw [ite_eq_right hd]
        symm
        apply show ∀ h : Fin (2 * N - 1) → F, ∀ z : ℤ, z < 0 → coefficient h z = 0 from
          fun h z hz => by simp [coefficient, show z ≠ 0 by omega, show ¬0 < z by omega]
        dsimp [d] at hd
        omega
    · intro l _ hne
      exact ite_eq_right (fun he => hne (Fin.ext he))
    · simp
  · simp only [normalizedHurwitz, Matrix.of_apply, ite_eq_right hi, toeplitz]
    have he :
        (∑ l : Fin k, (if d ≤ l.val then moment ρ (l.val - d) else 0) *
            (if l.val ≤ j.val then evenSeries a (j.val - l.val) else 0)) =
        ∑ l : Fin k, if d ≤ l.val ∧ l.val ≤ j.val then
          moment ρ (l.val - d) * evenSeries a (j.val - l.val) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases h₁ : d ≤ l.val <;> by_cases h₂ : l.val ≤ j.val <;> simp [h₁, h₂]
    change (∑ l : Fin k, (if d ≤ l.val then moment ρ (l.val - d) else 0) *
        (if l.val ≤ j.val then evenSeries a (j.val - l.val) else 0)) = _
    rw [he, sum_shifted_convolve _ _ _ _ _ j.isLt]
    by_cases hd : d ≤ j.val
    · have harg : 2 * (j.val : ℤ) + 1 - i.val = (↑(2 * (j.val - d) + 1) : ℤ) := by
        dsimp [d] at *
        omega
      rw [ite_eq_left hd, harg, sample_odd hN a (numerator N a ρ) (by omega)]
      rfl
    · rw [ite_eq_right hd]
      have harg : 2 * (j.val : ℤ) + 1 - i.val < 0 := by dsimp [d] at hd; omega
      simp only [coefficient, ite_eq_right (show 2 * (j.val : ℤ) + 1 - i.val ≠ 0 by omega),
        dite_eq_right (show ¬(0 < 2 * (j.val : ℤ) + 1 - i.val ∧ _) from
          fun h => (not_lt_of_ge harg.le) h.1)]

private theorem normalized_zero_iff (ρ : ℕ → F) (p m : ℕ) (hpm : p ≤ m)
    (hmp : m ≤ p + 1) :
    (normalizedHurwitz ρ (p + m)).det = 0 ↔
      (hankel (fun j => ρ (p + 1 - m + j)) m).det = 0 := by
  let e : Fin p ⊕ Fin m ≃ Fin (p + m) :=
    (Equiv.sumCongr (Equiv.refl (Fin p)) Fin.revPerm).trans (parityEquiv p m hpm hmp)
  let f : Fin p ⊕ Fin m ≃ Fin (p + m) := finSumFinEquiv
  let K := normalizedHurwitz ρ (p + m)
  let C : Matrix (Fin m) (Fin p) F := Matrix.of fun i j => K (e (.inr i)) (f (.inl j))
  have hblock : K.submatrix e f =
      Matrix.fromBlocks 1 0 C (hankel (fun j => ρ (p + 1 - m + j)) m) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change (if (2 * i.val + 1) % 2 = 1 then
        (if j.val = (2 * i.val + 1) / 2 then 1 else 0)
        else if (2 * i.val + 1) / 2 ≤ j.val then ρ (j.val - (2 * i.val + 1) / 2) else 0) =
          (1 : Matrix (Fin p) (Fin p) F) i j
      rw [ite_eq_left (by omega), show (2 * i.val + 1) / 2 = i.val by omega, Matrix.one_apply]
      by_cases h : i = j
      · simp [h]
      · simp [h, show j.val ≠ i.val from fun he => h (Fin.ext he.symm)]
    · change (if (2 * i.val + 1) % 2 = 1 then
        (if p + j.val = (2 * i.val + 1) / 2 then 1 else 0)
        else if (2 * i.val + 1) / 2 ≤ p + j.val then
          ρ (p + j.val - (2 * i.val + 1) / 2) else 0) = 0
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · rfl
    · change (if (2 * i.rev.val) % 2 = 1 then
        (if p + j.val = (2 * i.rev.val) / 2 then 1 else 0)
        else if (2 * i.rev.val) / 2 ≤ p + j.val then
          ρ (p + j.val - (2 * i.rev.val) / 2) else 0) =
        ρ (p + 1 - m + (i.val + j.val))
      rw [ite_eq_right (by omega), show (2 * i.rev.val) / 2 = i.rev.val by omega,
        ite_eq_left (by omega)]
      congr 1
      rw [Fin.val_rev]
      omega
  rw [← det_submatrix_zero_iff K e f, hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private theorem staircase_zero_iff {N : ℕ} (hN : 1 ≤ N) (p m : ℕ) (hpm : p ≤ m)
    (hmp : m ≤ p + 1) (hk : p + m ≤ N) (a : Fin (N - 1) → F) (ρ : Fin N → F) :
    staircaseDet (coefficient ((sampleEquiv N hN).symm (a, numerator N a ρ))) (p + m) = 0 ↔
      (hankel (fun j => moment ρ (p + 1 - m + j)) m).det = 0 := by
  rw [staircase_to_hurwitz, ← hurwitz_factor hN hk, Matrix.det_mul,
    toeplitz_det _ rfl, mul_one, normalized_zero_iff _ _ _ hpm hmp]

private noncomputable def quotientEquiv [Fintype F] (N : ℕ) (a : Fin (N - 1) → F) :
    (Fin N → F) ≃ (Fin N → F) :=
  Equiv.ofBijective (numerator N a)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨numerator_injective N a, rfl⟩)

open scoped Classical in
/-- The exact joint zero and nonzero count for any finite selection of one
parity in Conjecture 8.7 of Anzis, Chen, Gao, Kim, Li and Patrias. -/
theorem joint_pattern_card [Fintype F] (N : ℕ) (S Z : Finset ℕ) (parity : Fin 2)
    (hN : 1 ≤ N) (hZ : Z ⊆ S)
    (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ N ∧ k % 2 = parity.val) :
    Fintype.card {h : Fin (2 * N - 1) → F //
      ∀ k ∈ S, staircaseDet (coefficient h) k = 0 ↔ k ∈ Z} =
    Fintype.card F ^ (2 * N - 1 - S.card) * (Fintype.card F - 1) ^ (S.card - Z.card) := by
  classical
  let α := 1 - parity.val
  have hα : α ≤ 1 := by dsimp [α]; omega
  let L := N - α
  let M := (L + 1) / 2
  let order (k : ℕ) := (k + 1) / 2
  have hindices (k : ℕ) (hk : k ∈ S) :
      k / 2 + order k = k ∧ k / 2 ≤ order k ∧ order k ≤ k / 2 + 1 ∧
        k / 2 + 1 - order k = α ∧ 1 ≤ order k ∧ order k ≤ M := by
    have ⟨hk₁, hk₂, hk₃⟩ := hS k hk
    dsimp [order, α, M, L]
    have hpar := parity.isLt
    omega
  have hinj : Set.InjOn order (↑S : Set ℕ) := by
    intro k hk l hl he
    have hk' := (hS k hk).2.2
    have hl' := (hS l hl).2.2
    dsimp [order] at he
    omega
  let T := S.image order
  let W := Z.image order
  have hTW : W ⊆ T := Finset.image_subset_image hZ
  have hT : T ⊆ Finset.Icc 1 M := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Icc.mpr (hindices k hk).2.2.2.2
  have hcardT : T.card = S.card := Finset.card_image_of_injOn hinj
  have hcardW : W.card = Z.card := Finset.card_image_of_injOn (hinj.mono hZ)
  have hmem (k : ℕ) (hk : k ∈ S) : order k ∈ W ↔ k ∈ Z := by
    constructor
    · intro h
      obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
      simpa [hinj (hZ hl) hk he] using hl
    · exact Finset.mem_image_of_mem order
  let split : Fin α ⊕ Fin L ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (show α + L = N by omega))
  let tail : (Fin N → F) ≃ (Fin α → F) × (Fin L → F) :=
    (Equiv.arrowCongr split.symm (Equiv.refl F)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have htail (ρ : Fin N → F) (k : ℕ) (hk : k < L) :
      moment (tail ρ).2 k = moment ρ (α + k) := by
    simp only [moment, dite_eq_left hk, dite_eq_left (show α + k < N by omega)]
    rfl
  let E : ((Fin (N - 1) → F) × (Fin α → F)) × (Fin L → F) ≃ (Fin (2 * N - 1) → F) :=
    (Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongrRight (fun a => tail.symm.trans (quotientEquiv N a))).trans
        (sampleEquiv N hN).symm)
  have hbridge (d : ((Fin (N - 1) → F) × (Fin α → F)) × (Fin L → F)) :
      selectedPattern (moment d.2) T W ↔ (∀ k ∈ S, staircaseDet (coefficient (E d)) k = 0 ↔ k ∈ Z) := by
    let ρ := tail.symm (d.1.2, d.2)
    have htail_eq : (tail ρ).2 = d.2 :=
      congrArg Prod.snd (tail.apply_symm_apply (d.1.2, d.2))
    have hone (k : ℕ) (hk : k ∈ S) :
        staircaseDet (coefficient (E d)) k = 0 ↔ (hankel (moment d.2) (order k)).det = 0 := by
      obtain ⟨hadd, hpm, hmp, hshift, _, hm⟩ := hindices k hk
      have he : (hankel (fun j => moment ρ (α + j)) (order k)) =
          hankel (moment d.2) (order k) := by
        apply hankel_congr
        intro j hj
        rw [← htail ρ j (by dsimp [M] at hm; omega), htail_eq]
      change staircaseDet (coefficient ((sampleEquiv N hN).symm (d.1.1, numerator N d.1.1 ρ)))
        k = 0 ↔ _
      nth_rw 1 [← hadd]
      rw [staircase_zero_iff hN _ _ hpm hmp (hadd.symm ▸ (hS k hk).2.1), hshift, he]
    constructor
    · intro h k hk
      exact (hone k hk).trans ((h _ (Finset.mem_image_of_mem order hk)).trans (hmem k hk))
    · intro h j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      exact (hone k hk).symm.trans ((h k hk).trans (hmem k hk).symm)
  let e := Equiv.subtypeEquiv E
    (p := fun d => selectedPattern (moment d.2) T W) (q := fun h => ∀ k ∈ S, staircaseDet (coefficient h) k = 0 ↔ k ∈ Z) hbridge
  let prod := Equiv.subtypeProdEquivProd
    (p := fun _ : (Fin (N - 1) → F) × (Fin α → F) => True)
    (q := fun x : Fin L → F => selectedPattern (moment x) T W)
  let ev := Equiv.subtypeEquivRight (fun d : ((Fin (N - 1) → F) × (Fin α → F)) ×
    (Fin L → F) => (show selectedPattern (moment d.2) T W ↔ True ∧ selectedPattern (moment d.2) T W from
      ⟨fun h => ⟨trivial, h⟩, And.right⟩))
  rw [← Fintype.card_congr e, Fintype.card_congr (ev.trans prod), Fintype.card_prod,
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Fintype.card_prod,
    Fintype.card_pi_const, Fintype.card_pi_const, selected_pattern_card M (by dsimp [M]; omega)
      T W hT hTW, hcardT, hcardW]
  have hs : S.card ≤ M := by simpa [hcardT, Nat.card_Icc] using Finset.card_le_card hT
  have hex : N - 1 + α + (L - S.card) = 2 * N - 1 - S.card := by dsimp [M, L] at *; omega
  rw [← mul_assoc, ← pow_add, ← pow_add, hex]

end StaircaseSchurIndependence
