/- GID: D5/S3/Combinatorics/Veronese/PrincipalMinors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Veronese/PrincipalMinors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every principal minor of a nonsingular totally nonnegative matrix is positive. -/

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.Linarith

namespace D5.S3.Combinatorics.Veronese.PrincipalMinors
open Matrix

variable {ι : Type*} [LinearOrder ι]

private def pair (a b : ι) : Fin 2 → ι := Fin.cons a (fun _ => b)

private theorem pair_mono {a b : ι} (hab : a < b) : StrictMono (pair a b) :=
  Fin.strictMono_cons.mpr ⟨fun _ => hab, fun i j h => False.elim (by omega)⟩

private theorem cross_le {A : Matrix ι ι ℝ} (hA : A.IsTotallyNonneg)
    {a b c d : ι} (hab : a < b) (hcd : c < d) :
    A a d * A b c ≤ A a c * A b d := by
  simpa [Matrix.det_fin_two, pair, sub_nonneg] using hA (pair_mono hab) (pair_mono hcd)

private theorem det_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) : 0 ≤ A.det := by
  simpa using hA (rows := id) (cols := id) strictMono_id strictMono_id

private theorem first_pivot_pos {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) : 0 < A 0 0 := by
  by_contra h
  have hp : A 0 0 = 0 := le_antisymm (le_of_not_gt h) (hA.nonneg 0 0)
  have rowExists : ∃ j, A 0 j ≠ 0 := by
    by_contra! hz
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero 0 hz)
  have colExists : ∃ i, A i 0 ≠ 0 := by
    by_contra! hz
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero 0 hz)
  obtain ⟨j, hj⟩ := rowExists
  obtain ⟨i, hi⟩ := colExists
  have h0i : (0 : Fin (n+1)) < i := pos_iff_ne_zero.mpr (by rintro rfl; exact hi hp)
  have h0j : (0 : Fin (n+1)) < j := pos_iff_ne_zero.mpr (by rintro rfl; exact hj hp)
  exact (not_lt_of_ge (by simpa [hp] using cross_le hA h0i h0j))
    (mul_pos (lt_of_le_of_ne (hA.nonneg 0 j) (Ne.symm hj))
      (lt_of_le_of_ne (hA.nonneg i 0) (Ne.symm hi)))

private def splitFirst (n : ℕ) : PUnit.{1} ⊕ Fin n ≃ Fin (n+1) :=
  (Equiv.sumComm _ _).trans ((Equiv.optionEquivSumPUnit _).symm.trans (finSuccEquiv' 0).symm)

@[simp] private theorem splitFirst_inl {n : ℕ} (u : PUnit.{1}) :
    splitFirst n (Sum.inl u) = 0 := by
  simp [splitFirst]

@[simp] private theorem splitFirst_inr {n : ℕ} (i : Fin n) :
    splitFirst n (Sum.inr i) = i.succ := by
  simp [splitFirst]

private noncomputable def firstSchur {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

private theorem det_firstSchur {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (ha : A 0 0 ≠ 0) : A.det = A 0 0 * (firstSchur A).det := by
  classical
  let a : Matrix PUnit.{1} PUnit.{1} ℝ := Matrix.diagonal (fun _ => A 0 0)
  let b : Matrix PUnit.{1} (Fin n) ℝ := fun _ j => A 0 j.succ
  let c : Matrix (Fin n) PUnit.{1} ℝ := fun i _ => A i.succ 0
  let d : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.succ Fin.succ
  have had : a.det = A 0 0 := by simp [a]
  let : Invertible a := Matrix.invertibleOfIsUnitDet a (isUnit_iff_ne_zero.mpr (had ▸ ha))
  have hi : ⅟a = Matrix.diagonal (fun _ : PUnit.{1} => (A 0 0)⁻¹) := by
    apply invOf_eq_right_inv
    change Matrix.diagonal (fun _ : PUnit.{1} => A 0 0) *
      Matrix.diagonal (fun _ : PUnit.{1} => (A 0 0)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal]
    simp [ha, Matrix.diagonal_one]
  have hc : d - c * ⅟a * b = firstSchur A := by
    ext i j
    rw [hi]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.diagonal_apply_eq]
    change A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ =
      A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
    rw [div_eq_mul_inv, mul_right_comm (A i.succ 0)]
  have hblocks : A.submatrix (splitFirst n) (splitFirst n) = fromBlocks a b c d := by
    ext (i | i) (j | j)
    · simp [a, Matrix.fromBlocks_apply₁₁]
    · rw [Matrix.fromBlocks_apply₁₂]
      simp [b]
    · rw [Matrix.fromBlocks_apply₂₁]
      simp [c]
    · simp [d]
  simpa only [had, hc, ← hblocks, Matrix.det_submatrix_equiv_self] using
    Matrix.det_fromBlocks₁₁ a b c d

private noncomputable def schurAbove (A : Matrix ι ι ℝ) (p : ι) :
    Matrix {i : ι // p < i} {i : ι // p < i} ℝ :=
  fun i j => A i j - A i p * A p j / A p p

private theorem det_border {k : ℕ} (A : Matrix ι ι ℝ) (p : ι) (hp : A p p ≠ 0)
    (r c : Fin k → {i : ι // p < i}) :
    (A.submatrix (Fin.cons p (Subtype.val ∘ r)) (Fin.cons p (Subtype.val ∘ c))).det =
      A p p * ((schurAbove A p).submatrix r c).det := by
  have h := det_firstSchur
    (A.submatrix (Fin.cons p (Subtype.val ∘ r)) (Fin.cons p (Subtype.val ∘ c))) (by simpa)
  have he : firstSchur
    (A.submatrix (Fin.cons p (Subtype.val ∘ r)) (Fin.cons p (Subtype.val ∘ c))) =
      (schurAbove A p).submatrix r c := by
    ext i j
    simp [firstSchur, schurAbove]
  simpa only [he, Matrix.submatrix_apply, Fin.cons_zero] using h

private theorem schurAbove_nonneg {A : Matrix ι ι ℝ} (hA : A.IsTotallyNonneg)
    {p : ι} (hp : 0 < A p p) : (schurAbove A p).IsTotallyNonneg := by
  intro k r c hr hc
  have h : 0 ≤ (A.submatrix (Fin.cons p (Subtype.val ∘ r))
      (Fin.cons p (Subtype.val ∘ c))).det :=
    hA (Fin.strictMono_cons.mpr ⟨fun i => (r i).property, fun _ _ hij => hr hij⟩)
      (Fin.strictMono_cons.mpr ⟨fun i => (c i).property, fun _ _ hij => hc hij⟩)
  rw [det_border A p hp.ne'] at h
  exact nonneg_of_mul_nonneg_right h hp

private theorem firstSchur_nonneg {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hA : A.IsTotallyNonneg) (hp : 0 < A 0 0) : (firstSchur A).IsTotallyNonneg := by
  exact (schurAbove_nonneg hA hp).submatrix
    (f := fun i => ⟨i.succ, Fin.succ_pos i⟩)
    (g := fun i => ⟨i.succ, Fin.succ_pos i⟩)
    (fun _ _ h => Fin.succ_lt_succ_iff.mpr h) (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)


private theorem reverse_det {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin k → Fin n) :
    ((A.submatrix Fin.rev Fin.rev).submatrix (Fin.rev ∘ r ∘ Fin.rev)
      (Fin.rev ∘ c ∘ Fin.rev)).det = (A.submatrix r c).det := by
  have he : (A.submatrix Fin.rev Fin.rev).submatrix (Fin.rev ∘ r ∘ Fin.rev)
      (Fin.rev ∘ c ∘ Fin.rev) = (A.submatrix r c).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp [Fin.revPerm, Function.comp_def]
  rw [he, Matrix.det_submatrix_equiv_self]

private theorem reverse_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) : (A.submatrix Fin.rev Fin.rev).IsTotallyNonneg := by
  intro k r c hr hc
  have h := reverse_det A (Fin.rev ∘ r ∘ Fin.rev) (Fin.rev ∘ c ∘ Fin.rev)
  have he (f : Fin k → Fin n) :
      Fin.rev ∘ (Fin.rev ∘ f ∘ Fin.rev) ∘ Fin.rev = f := by
    funext i
    simp [Function.comp_def]
  rw [he, he] at h
  rw [h]
  exact hA (Fin.rev_strictAnti.comp (hr.comp_strictAnti Fin.rev_strictAnti))
    (Fin.rev_strictAnti.comp (hc.comp_strictAnti Fin.rev_strictAnti))

private theorem det_delete_succ_pos {n : ℕ} {A : Matrix (Fin (n+2)) (Fin (n+2)) ℝ}
    (hp : 0 < A 0 0)
    (hSchur : ∀ {k : ℕ} (r : Fin k → Fin (n+1)), StrictMono r →
      0 < ((firstSchur A).submatrix r r).det) (j : Fin (n+1)) :
    0 < (A.submatrix j.succ.succAbove j.succ.succAbove).det := by
  have h := det_firstSchur (A.submatrix j.succ.succAbove j.succ.succAbove)
    (by simpa using hp.ne')
  have he : firstSchur (A.submatrix j.succ.succAbove j.succ.succAbove) =
      (firstSchur A).submatrix j.succAbove j.succAbove := by
    ext i l
    have hs (t : Fin n) : j.succ.succAbove t.succ = (j.succAbove t).succ := by
      simp
    simp [firstSchur, hs]
  rw [he] at h
  simpa only [Matrix.submatrix_apply, Fin.succAbove_succ_of_le _ _ (Fin.zero_le j), Fin.castSucc_zero]
    using h.symm ▸ mul_pos hp (hSchur j.succAbove (Fin.strictMono_succAbove _))

/-- Every principal minor of a nonsingular totally nonnegative matrix is positive. -/
theorem principal_minor_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0)
    {k : ℕ} (r : Fin k → Fin n) (hr : StrictMono r) :
    0 < (A.submatrix r r).det := by
  classical
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero (by simpa using Fintype.card_le_of_injective r hr.injective)
    subst k
    simp
  | succ n ih =>
    by_cases hsur : Function.Surjective r
    · let e := Equiv.ofBijective r ⟨hr.injective, hsur⟩
      change 0 < (A.submatrix e e).det
      rw [Matrix.det_submatrix_equiv_self]
      exact lt_of_le_of_ne (det_nonneg hA) (Ne.symm hdet)
    · cases n with
      | zero =>
        have hk : k = 0 := by
          by_contra h
          obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
          exact hsur (fun j => ⟨0, Fin.ext (by omega)⟩)
        subst k
        simp
      | succ n =>
        unfold Function.Surjective at hsur
        push Not at hsur
        obtain ⟨j, hj⟩ := hsur
        have delete_succ (B : Matrix (Fin (n+2)) (Fin (n+2)) ℝ)
            (hB : B.IsTotallyNonneg) (hBd : B.det ≠ 0) (t : Fin (n+1)) :
            0 < (B.submatrix t.succ.succAbove t.succ.succAbove).det := by
          have hp := first_pivot_pos hB hBd
          apply det_delete_succ_pos hp _ t
          exact ih (firstSchur B) (firstSchur_nonneg hB hp)
            (fun hz => hBd (by rw [det_firstSchur B hp.ne', hz, mul_zero]))
        have hdelete : 0 < (A.submatrix j.succAbove j.succAbove).det := by
          rcases Fin.eq_zero_or_eq_succ j with h | ⟨t, h⟩
          · subst j
            let last : Fin (n+2) := (0 : Fin (n+2)).rev
            obtain ⟨t, ht⟩ := Fin.eq_succ_of_ne_zero
              (i := last) (by simp [last, Fin.rev_zero, Fin.last])
            have h := delete_succ (A.submatrix Fin.rev Fin.rev) (reverse_nonneg hA)
              (by change (A.submatrix Fin.revPerm Fin.revPerm).det ≠ 0
                  rwa [Matrix.det_submatrix_equiv_self]) t
            rw [← ht] at h
            have he : (A.submatrix Fin.rev Fin.rev).submatrix last.succAbove last.succAbove =
                (A.submatrix (0 : Fin (n+2)).succAbove (0 : Fin (n+2)).succAbove).submatrix
                  Fin.revPerm Fin.revPerm := by
              ext i l
              simp [last, Fin.revPerm, Fin.rev_castSucc]
            rwa [he, Matrix.det_submatrix_equiv_self] at h
          · subst j
            exact delete_succ A hA hdet t
        have hex (i : Fin k) : ∃ t, j.succAbove t = r i :=
          Fin.exists_succAbove_eq (hj i)
        let f (i : Fin k) : Fin (n+1) := (hex i).choose
        have hf (i : Fin k) : j.succAbove (f i) = r i := (hex i).choose_spec
        have hfm : StrictMono f := fun i l hil =>
          (Fin.strictMono_succAbove j).lt_iff_lt.mp (by simpa only [hf] using hr hil)
        have h := ih (A.submatrix j.succAbove j.succAbove)
          (hA.submatrix (Fin.strictMono_succAbove _) (Fin.strictMono_succAbove _))
          hdelete.ne' f hfm
        simpa only [Matrix.submatrix_submatrix, Function.comp_def, hf] using h


private def PrincipalMinorsPos (A : Matrix ι ι ℝ) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃r : Fin k → ι⦄, StrictMono r → 0 < (A.submatrix r r).det

private theorem principal_pair_pos {A : Matrix ι ι ℝ} (hA : PrincipalMinorsPos A)
    {p x : ι} (hpx : p < x) : A x p * A p x < A p p * A x x := by
  have h := hA (pair_mono hpx)
  simpa [Matrix.det_fin_two, pair, sub_pos, mul_comm (A p x)] using h

private theorem principal_diag_pos {A : Matrix ι ι ℝ} (hA : PrincipalMinorsPos A) (p : ι) :
    0 < A p p := by
  simpa [Matrix.det_fin_one] using hA (r := fun _ : Fin 1 => p)
    (fun i j hij => False.elim (by omega))

private theorem schurAbove_principal {A : Matrix ι ι ℝ} (hA : PrincipalMinorsPos A)
    (p : ι) : PrincipalMinorsPos (schurAbove A p) := by
  intro k r hr
  have hp := principal_diag_pos hA p
  have h := hA (Fin.strictMono_cons.mpr ⟨fun i => (r i).property, fun _ _ hij => hr hij⟩)
  change 0 < (A.submatrix (Fin.cons p (Subtype.val ∘ r))
    (Fin.cons p (Subtype.val ∘ r))).det at h
  rw [det_border A p hp.ne' r r] at h
  exact pos_of_mul_pos_right h hp.le

private theorem schurAbove_entry_pos_of_lt {A : Matrix ι ι ℝ}
    (hA : A.IsTotallyNonneg) (hP : PrincipalMinorsPos A)
    {p x y : ι} (hpx : p < x) (hxy : x < y) (h : 0 < A x y) :
    0 < schurAbove A p ⟨x, hpx⟩ ⟨y, hpx.trans hxy⟩ := by
  have hp := principal_diag_pos hP p
  have hx := principal_diag_pos hP x
  change 0 < A x y - A x p * A p y / A p p
  rw [sub_pos, div_lt_iff₀ hp]
  by_cases hpy : A p y = 0
  · simpa [hpy] using mul_pos h hp
  · have hy : 0 < A p y := lt_of_le_of_ne (hA.nonneg p y) (Ne.symm hpy)
    have hc := cross_le hA hpx hxy
    have hprod := calc
      A x x * (A x p * A p y) = A x p * (A p y * A x x) := by ring
      _ ≤ A x p * (A p x * A x y) := mul_le_mul_of_nonneg_left hc (hA.nonneg x p)
      _ = (A x p * A p x) * A x y := by ring
      _ < (A p p * A x x) * A x y := mul_lt_mul_of_pos_right (principal_pair_pos hP hpx) h
      _ = A x x * (A x y * A p p) := by ring
    exact lt_of_mul_lt_mul_left hprod hx.le

private theorem schurAbove_entry_pos {A : Matrix ι ι ℝ}
    (hA : A.IsTotallyNonneg) (hP : PrincipalMinorsPos A)
    (p : ι) (x y : {i : ι // p < i}) (h : 0 < A x y) : 0 < schurAbove A p x y := by
  rcases lt_trichotomy x.val y.val with hxy | hxy | hyx
  · exact schurAbove_entry_pos_of_lt hA hP x.property hxy h
  · obtain rfl : x = y := Subtype.ext hxy
    exact principal_diag_pos (schurAbove_principal hP p) x
  · have ht : PrincipalMinorsPos Aᵀ := by
      intro k r hr
      simpa [← Matrix.transpose_submatrix] using hP hr
    have hs := schurAbove_entry_pos_of_lt hA.transpose ht y.property hyx h
    simpa [schurAbove, mul_comm] using hs

omit [LinearOrder ι] in
private theorem det_rev_minor {k : ℕ} (A : Matrix ι ι ℝ) (r c : Fin k → ι) :
    (A.submatrix (r ∘ Fin.rev) (c ∘ Fin.rev)).det = (A.submatrix r c).det := by
  change ((A.submatrix r c).submatrix Fin.revPerm Fin.revPerm).det = _
  exact Matrix.det_submatrix_equiv_self _ _

private theorem dual_nonneg {A : Matrix ι ι ℝ} (hA : A.IsTotallyNonneg) :
    (@Matrix.IsTotallyNonneg ιᵒᵈ ℝ _ _ _ A) := by
  intro k r c hr hc
  have h := hA (hr.comp_strictAnti Fin.rev_strictAnti) (hc.comp_strictAnti Fin.rev_strictAnti)
  exact (det_rev_minor A r c) ▸ h

private theorem dual_principal {A : Matrix ι ι ℝ} (hA : PrincipalMinorsPos A) :
    (@PrincipalMinorsPos ιᵒᵈ _ A) := by
  intro k r hr
  have h := hA (hr.comp_strictAnti Fin.rev_strictAnti)
  exact (det_rev_minor A r r) ▸ h

private theorem det_pos_peel
    {k : ℕ} {A : Matrix ι ι ℝ} (hA : A.IsTotallyNonneg) (hP : PrincipalMinorsPos A)
    {r c : Fin (k+1) → ι} (hr : StrictMono r) (hc : StrictMono c)
    {i : Fin k} (he : ∀ j, j ≠ i.succ → r j = c j) (hp : 0 < A (r i.succ) (c i.succ))
    (ih : ∀ (B : Matrix {t : ι // r 0 < t} {t : ι // r 0 < t} ℝ),
      B.IsTotallyNonneg → PrincipalMinorsPos B →
      ∀ (f g : Fin k → {t : ι // r 0 < t}), StrictMono f → StrictMono g →
        ∀ j, (∀ l, l ≠ j → f l = g l) → 0 < B (f j) (g j) →
        0 < (B.submatrix f g).det) :
    0 < (A.submatrix r c).det := by
  have hp0 : r 0 = c 0 := he 0 (Ne.symm (Fin.succ_ne_zero i))
  let f (j : Fin k) : {t : ι // r 0 < t} := ⟨r j.succ, hr (Fin.succ_pos j)⟩
  let g (j : Fin k) : {t : ι // r 0 < t} := ⟨c j.succ, hp0 ▸ hc (Fin.succ_pos j)⟩
  have hf : StrictMono f := fun _ _ h => hr (Fin.succ_lt_succ_iff.mpr h)
  have hg : StrictMono g := fun _ _ h => hc (Fin.succ_lt_succ_iff.mpr h)
  have hfg : ∀ j, j ≠ i → f j = g j := fun j hj =>
    Subtype.ext (he j.succ (fun h => hj (Fin.succ_inj.mp h)))
  have h0 := principal_diag_pos hP (r 0)
  have hs := ih (schurAbove A (r 0)) (schurAbove_nonneg hA h0) (schurAbove_principal hP (r 0))
    f g hf hg i hfg (schurAbove_entry_pos hA hP _ _ _ hp)
  have er : Fin.cons (r 0) (Subtype.val ∘ f) = r := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have ec : Fin.cons (r 0) (Subtype.val ∘ g) = c := by
    funext j
    exact Fin.cases hp0 (fun _ => rfl) j
  have hb := det_border A (r 0) h0.ne' f g
  rw [er, ec] at hb
  rw [hb]
  exact mul_pos h0 hs

private theorem single_slot_minor_pos {k : ℕ} :
    ∀ (ι : Type u) [LinearOrder ι] (A : Matrix ι ι ℝ),
      A.IsTotallyNonneg → PrincipalMinorsPos A →
      ∀ (r c : Fin k → ι), StrictMono r → StrictMono c →
        ∀ i, (∀ j, j ≠ i → r j = c j) → 0 < A (r i) (c i) →
        0 < (A.submatrix r c).det := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ _ _ i => Fin.elim0 i
  | succ k ih =>
    intro ι _ A hA hP r c hr hc i he hp
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, h⟩
    · subst i
      cases k with
      | zero => simpa [Matrix.det_fin_one] using hp
      | succ k =>
        let r' : Fin (k+2) → ιᵒᵈ := r ∘ Fin.rev
        let c' : Fin (k+2) → ιᵒᵈ := c ∘ Fin.rev
        have hr' : StrictMono r' := hr.comp_strictAnti Fin.rev_strictAnti
        have hc' : StrictMono c' := hc.comp_strictAnti Fin.rev_strictAnti
        have hlast : (Fin.last (k+1)) = (Fin.last k).succ := by rfl
        have he' (j : Fin (k+2)) (hj : j ≠ (Fin.last k).succ) : r' j = c' j := by
          apply he
          intro h
          apply hj
          rw [← hlast, ← Fin.rev_zero, ← h, Fin.rev_rev]
        have hp' : 0 < A (r' (Fin.last k).succ) (c' (Fin.last k).succ) := by
          change 0 < A (r ((Fin.last k).succ.rev)) (c ((Fin.last k).succ.rev))
          rwa [← hlast, Fin.rev_last]
        have h := det_pos_peel (ι := ιᵒᵈ) (A := A) (r := r') (c := c')
          (dual_nonneg hA) (dual_principal hP) hr' hc' he' hp' (ih _)
        exact (det_rev_minor A r c) ▸ h
    · subst i
      exact det_pos_peel hA hP hr hc he hp (ih _)

/-- Positive entries in a single changed slot give positive almost-principal minors. -/
theorem almost_principal_minor_pos {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0)
    {r c : Fin k → Fin n} (hr : StrictMono r) (hc : StrictMono c) (i : Fin k)
    (he : ∀ j, j ≠ i → r j = c j) (hp : 0 < A (r i) (c i)) :
    0 < (A.submatrix r c).det :=
  single_slot_minor_pos _ A hA (fun _ r hr => principal_minor_pos A hA hdet r hr)
    r c hr hc i he hp


/-- Increasing tuples of length `k` enumerate the `k`-element subsets. -/
def MinorIndex (n k : ℕ) := { r : Fin k → Fin n // StrictMono r }
  deriving DecidableEq

noncomputable instance {n k : ℕ} : Fintype (MinorIndex n k) := by
  classical
  unfold MinorIndex
  infer_instance

/-- The real compound matrix in increasing tuple coordinates. -/
noncomputable def compound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (MinorIndex n k) (MinorIndex n k) ℝ :=
  fun r c => (A.submatrix r.val c.val).det

/-- Strict positivity in both directions between consecutive indices. -/
def PositiveNeighbors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → 0 < A i j ∧ 0 < A j i

private theorem compound_step_pos {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (hd : A.det ≠ 0) (hneighbors : PositiveNeighbors A)
    (r c : MinorIndex n k) (i : Fin k) (he : ∀ j, j ≠ i → r.val j = c.val j)
    (hs : (c.val i).val + 1 = (r.val i).val) :
    0 < compound A k r c ∧ 0 < compound A k c r := by
  obtain ⟨hf, hb⟩ := hneighbors (c.val i) (r.val i) hs
  exact ⟨almost_principal_minor_pos hA hd r.property c.property i he hb,
    almost_principal_minor_pos hA hd c.property r.property i
      (fun j hj => (he j hj).symm) hf⟩

private def firstTuple {n k : ℕ} (hk : k ≤ n) : MinorIndex n k :=
  ⟨Fin.castLE hk, Fin.strictMono_castLE hk⟩

private theorem index_le_rank {n k : ℕ} (r : MinorIndex n k) (i : Fin k) :
    i.val ≤ (r.val i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := r.property (show i.castSucc < i.succ by simp)
      change (r.val i.castSucc).val < (r.val i.succ).val at h
      simpa only [Fin.val_succ, Fin.val_castSucc, Nat.succ_eq_add_one] using
        Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

private theorem exists_lower_tuple {n k : ℕ} {hk : k ≤ n} (r : MinorIndex n k)
    (hr : r ≠ firstTuple hk) :
    ∃ (c : MinorIndex n k) (i : Fin k), (∀ j, j ≠ i → r.val j = c.val j) ∧
      (c.val i).val + 1 = (r.val i).val := by
  classical
  have hex : ∃ m : ℕ, ∃ i : Fin k, i.val = m ∧ i.val < (r.val i).val := by
    by_contra! h
    apply hr
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact le_antisymm (h i.val i rfl) (index_le_rank r i)
  obtain ⟨i, hi, hir⟩ := Nat.find_spec hex
  let a : Fin n := ⟨(r.val i).val - 1, by have := (r.val i).isLt; omega⟩
  let f := Function.update r.val i a
  have ha : a.val + 1 = (r.val i).val := by dsimp [a]; omega
  have hmin (j : Fin k) (hj : j < i) : (r.val j).val = j.val := by
    apply le_antisymm _ (index_le_rank r j)
    by_contra! h
    exact (Nat.find_min hex (by exact hi ▸ hj)) ⟨j, rfl, h⟩
  have hf : StrictMono f := by
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      have hstep : j.castSucc < j.succ := by simp
      by_cases hl : j.castSucc = i
      · have hright : j.succ ≠ i := by rw [← hl]; exact hstep.ne'
        simp only [f, Function.update_self, Function.update_of_ne hright, hl]
        have h := r.property hstep
        change (r.val j.castSucc).val < (r.val j.succ).val at h
        change a.val < (r.val j.succ).val
        rw [hl] at h
        omega
      · by_cases hh : j.succ = i
        · have hleft := hmin j.castSucc (hh ▸ hstep)
          have hn : (j.castSucc : Fin (k+1)).val + 1 = (j.succ : Fin (k+1)).val := rfl
          simp only [f, Function.update_of_ne hl, Function.update_self, hh]
          change (r.val j.castSucc).val < a.val
          rw [hh] at hn
          omega
        · simpa only [f, Function.update_of_ne hl, Function.update_of_ne hh] using r.property hstep
  exact ⟨⟨f, hf⟩, i, fun j hj => (Function.update_of_ne hj _ _).symm,
    by simpa only [f, Function.update_self] using ha⟩

private theorem pow_join {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {m n : ℕ} {i j t : α}
    (hm : 0 < (A ^ m) i j) (hn : 0 < (A ^ n) j t) :
    0 < (A ^ (m+n)) i t := by
  rw [pow_add, Matrix.mul_apply]
  exact (Finset.sum_pos_iff_of_nonneg
    (fun a _ => mul_nonneg (Matrix.pow_apply_nonneg hA m i a)
      (Matrix.pow_apply_nonneg hA n a t))).mpr ⟨j, Finset.mem_univ _, mul_pos hm hn⟩

private theorem pow_loop {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i : α) (hi : 0 < A i i) (m : ℕ) : 0 < (A ^ m) i i := by
  induction m with
  | zero => simp
  | succ m ih => exact pow_join hA ih (by simpa using hi : 0 < (A ^ 1) i i)

private def weight {n k : ℕ} (r : MinorIndex n k) : ℕ :=
  ∑ i : Fin k, (r.val i).val

private theorem weight_step {n k : ℕ} {r c : MinorIndex n k} (i : Fin k)
    (he : ∀ j, j ≠ i → r.val j = c.val j)
    (hs : (c.val i).val + 1 = (r.val i).val) : weight c + 1 = weight r := by
  unfold weight
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have eqsum : ∑ j ∈ (Finset.univ.erase i), (r.val j).val =
      ∑ j ∈ (Finset.univ.erase i), (c.val j).val :=
    Finset.sum_congr rfl fun j hj => congrArg Fin.val (he j (Finset.mem_erase.mp hj).1)
  omega

/-- A nonsingular totally nonnegative matrix with positive neighbors has primitive
compounds at every order, including order zero. -/
theorem compound_primitive {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsTotallyNonneg) (hd : A.det ≠ 0) (hneighbors : PositiveNeighbors A) :
    (compound A k).IsPrimitive := by
  classical
  let B := compound A k
  let center := firstTuple hk
  have hB (r c : MinorIndex n k) : 0 ≤ B r c := hA r.property c.property
  have hdiag (r : MinorIndex n k) : 0 < B r r := principal_minor_pos A hA hd r.val r.property
  have reach (m : ℕ) (r : MinorIndex n k) (hm : weight r ≤ m) :
      0 < (B ^ m) r center ∧ 0 < (B ^ m) center r := by
    induction m generalizing r with
    | zero =>
      by_cases h : r = center
      · subst r
        exact ⟨pow_loop hB center (hdiag center) _, pow_loop hB center (hdiag center) _⟩
      · obtain ⟨c, i, he, hs⟩ := exists_lower_tuple r h
        have := weight_step i he hs
        omega
    | succ m ih =>
      by_cases h : r = center
      · subst r
        exact ⟨pow_loop hB center (hdiag center) _, pow_loop hB center (hdiag center) _⟩
      · obtain ⟨c, i, he, hs⟩ := exists_lower_tuple r h
        have hw := weight_step i he hs
        obtain ⟨hc, hc'⟩ := ih c (by omega)
        obtain ⟨hstep, hstep'⟩ := compound_step_pos hA hd hneighbors r c i he hs
        have hf : 0 < (B ^ 1) r c := by simpa [B] using hstep
        have hb : 0 < (B ^ 1) c r := by simpa [B] using hstep'
        exact ⟨by simpa only [Nat.add_comm 1 m] using pow_join hB hf hc,
          pow_join hB hc' hb⟩
  let m := (Finset.univ : Finset (MinorIndex n k)).sup weight + 1
  have hweight (r : MinorIndex n k) : weight r ≤ m :=
    (Finset.le_sup (f := weight) (Finset.mem_univ r)).trans (Nat.le_succ _)
  exact ⟨hB, m + m, by dsimp [m]; omega, fun r c =>
    pow_join hB (reach m r (hweight r)).1 (reach m c (hweight c)).2⟩

end D5.S3.Combinatorics.Veronese.PrincipalMinors
