/- GID: D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms
   mirror-E: none(waiver:symbolic-bordered-factor-monomial-expansion)
   anchors: []
   utility: none
   digest: Monomial contributions to the shifted bordered factors of the output matrix. -/

import D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling
import D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors

/-!
# Monomial contributions to bordered factors

Matching selected identity rows and columns can be removed one pair at a time.
The border then reduces to a Jacobi minor. Its forced entries give individual
monomials, and each maximal common interval contributes its own list.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Hankel.ContinuousNarayana

open Polynomial
open scoped BigOperators

noncomputable section

abbrev Contribution := ℕ × ℝ

def evalTerms (ts : List Contribution) : ℝ[X] :=
  (ts.map (fun t => monomial t.1 t.2)).sum

def mulTerms (as bs : List Contribution) : List Contribution :=
  as.flatMap fun a => bs.map fun b => (a.1 + b.1, a.2 * b.2)

@[simp] theorem evalTerms_append (as bs : List Contribution) :
    evalTerms (as ++ bs) = evalTerms as + evalTerms bs := by
  simp [evalTerms]

private theorem evalTerms_leftMono (a : Contribution) (bs : List Contribution) :
    evalTerms (bs.map fun b => (a.1 + b.1, a.2 * b.2)) =
      monomial a.1 a.2 * evalTerms bs := by
  induction bs with
  | nil => simp [evalTerms]
  | cons b bs ih =>
    change monomial (a.1 + b.1) (a.2 * b.2) +
        evalTerms (bs.map fun b => (a.1 + b.1, a.2 * b.2)) =
      monomial a.1 a.2 * (monomial b.1 b.2 + evalTerms bs)
    rw [← monomial_mul_monomial, ih, mul_add]

@[simp] theorem evalTerms_mul (as bs : List Contribution) :
    evalTerms (mulTerms as bs) = evalTerms as * evalTerms bs := by
  induction as with
  | nil => simp [mulTerms, evalTerms]
  | cons a as ih =>
    rw [mulTerms, List.flatMap_cons, evalTerms_append, evalTerms_leftMono]
    change monomial a.1 a.2 * evalTerms bs + evalTerms (mulTerms as bs) =
      (monomial a.1 a.2 + evalTerms as) * evalTerms bs
    rw [ih, add_mul]

theorem mem_mulTerms {as bs : List Contribution} {t : Contribution} :
    t ∈ mulTerms as bs ↔
      ∃ a ∈ as, ∃ b ∈ bs, t = (a.1 + b.1, a.2 * b.2) := by
  simp only [mulTerms, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

def sumTerms {ι : Type*} (s : Finset ι) (f : ι → List Contribution) : List Contribution :=
  s.toList.flatMap f

@[simp] theorem evalTerms_sum {ι : Type*} (s : Finset ι) (f : ι → List Contribution) :
    evalTerms (sumTerms s f) = ∑ i ∈ s, evalTerms (f i) := by
  classical
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
  unfold sumTerms
  induction s.toList with
  | nil => rfl
  | cons i is ih => simp [ih]

theorem mem_sumTerms {ι : Type*} {s : Finset ι} {f : ι → List Contribution}
    {t : Contribution} : t ∈ sumTerms s f ↔ ∃ i ∈ s, t ∈ f i := by
  simp [sumTerms]

private def tailIndices {k : ℕ} {α : Type*} [Preorder α]
    (I : Fin (k + 1) ↪o α) : Fin k ↪o α :=
  (Fin.succOrderEmb k).trans I

private def dropPrefix {k q m : ℕ} (h : q + m ≤ k)
    (I : Fin k ↪o ℕ) : Fin m ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i : Fin m => I ⟨q + i.val, by omega⟩) (by
    intro i j hij
    apply I.strictMono
    change q + i.val < q + j.val
    exact Nat.add_lt_add_left hij q)

private theorem commonLength_le {k : ℕ} (I J : Fin k ↪o ℕ) (s : ℕ) :
    commonInitialLength I J s ≤ k := by
  classical
  unfold commonInitialLength
  exact Nat.find_min' _ (Or.inl rfl)

private theorem commonLength_pos {k : ℕ} (I J : Fin (k + 1) ↪o ℕ)
    (h : I 0 = J 0) : 0 < commonInitialLength I J (I 0) := by
  classical
  by_contra! hz
  have hstop : let q := commonInitialLength I J (I 0)
      q = k + 1 ∨ ∃ i : Fin (k + 1),
        i.val = q ∧ (I i ≠ I 0 + q ∨ J i ≠ I 0 + q) := by
    unfold commonInitialLength
    exact @Nat.find_spec (fun q => q = k + 1 ∨ ∃ i : Fin (k + 1),
      i.val = q ∧ (I i ≠ I 0 + q ∨ J i ≠ I 0 + q))
      (fun _ => Classical.propDecidable _) ⟨k + 1, Or.inl rfl⟩
  dsimp only at hstop
  rw [Nat.eq_zero_of_le_zero hz] at hstop
  rcases hstop with he | ⟨i, hi, hg⟩
  · omega
  · have hi₀ : i = 0 := Fin.ext hi
    subst i
    simp [h] at hg

/-- Contributions of the tridiagonal peeling recursion with supplied interval lists. -/
def peelFactorTerms (b : ℕ → ℝ) (interval : ℕ → ℕ → List Contribution) {k : ℕ}
    (I J : Fin k ↪o ℕ) : List Contribution :=
  match k, I, J with
  | 0, _, _ => [(0, 1)]
  | k + 1, I, J =>
    if hupper : I 0 < J 0 then
      if J 0 = I 0 + 1 then peelFactorTerms b interval (tailIndices I) (tailIndices J)
      else []
    else if hlower : J 0 < I 0 then
      if I 0 = J 0 + 1 then mulTerms [(1, b (I 0))]
        (peelFactorTerms b interval (tailIndices I) (tailIndices J))
      else []
    else
      let q := commonInitialLength I J (I 0)
      let m := k + 1 - q
      have hq : 0 < q := commonLength_pos I J (by omega)
      have hle : q ≤ k + 1 := commonLength_le I J (I 0)
      have hsplit : q + m ≤ k + 1 := by dsimp [m]; omega
      mulTerms (interval (I 0) q)
        (peelFactorTerms b interval (dropPrefix hsplit I) (dropPrefix hsplit J))
termination_by k
decreasing_by all_goals omega

theorem eval_peelFactorTerms (b : ℕ → ℝ) (interval : ℕ → ℕ → List Contribution)
    (hinterval : ∀ s n, evalTerms (interval s n) = jacobiContinuant b s n)
    {k : ℕ} (I J : Fin k ↪o ℕ) :
    evalTerms (peelFactorTerms b interval I J) = jacobiMinor b I J := by
  rw [jacobiMinor_eq_peel]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [peelFactorTerms, jacobiPeel, evalTerms]
    | succ k =>
      rw [peelFactorTerms, jacobiPeel]
      split_ifs
      · exact ih k (by omega) _ _
      · rfl
      · rw [evalTerms_mul]
        have hmono : evalTerms [(1, b (I 0))] = X * C (b (I 0)) := by
          change monomial 1 (b (I 0)) + 0 = _
          rw [add_zero, ← C_mul_X_pow_eq_monomial, pow_one, mul_comm]
        rw [hmono, ih k (by omega)]
        rfl
      · rfl
      · rw [evalTerms_mul, hinterval, ih _ (by
          have := commonLength_pos I J (by omega)
          omega)]
        rfl

private theorem peelFactorTerms_nonneg (b : ℕ → ℝ) (interval : ℕ → ℕ → List Contribution)
    (hb : ∀ h > 0, 0 ≤ b h)
    (hinterval : ∀ s n, ∀ t ∈ interval s n, 0 ≤ t.2)
    {k : ℕ} (I J : Fin k ↪o ℕ) :
    ∀ t ∈ peelFactorTerms b interval I J, 0 ≤ t.2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [peelFactorTerms]
    | succ k =>
      rw [peelFactorTerms]
      split_ifs
      · exact ih k (by omega) _ _
      · simp
      · intro t ht
        obtain ⟨a, ha, b', hb', rfl⟩ := mem_mulTerms.mp ht
        simp only [List.mem_singleton] at ha
        subst a
        exact mul_nonneg (hb _ (by omega)) (ih k (by omega) _ _ b' hb')
      · simp
      · intro t ht
        obtain ⟨a, ha, b', hb', rfl⟩ := mem_mulTerms.mp ht
        have hq := commonLength_pos I J (by omega)
        exact mul_nonneg (hinterval _ _ a ha) (ih _ (by omega) _ _ b' hb')

private def subtractIndices {k d : ℕ} (I : Fin k ↪o Fin d) (offset : ℕ)
    (h : ∀ i, offset ≤ (I i).val) : Fin k ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i : Fin k => (I i).val - offset) (by
    intro i j hij
    have hlt : (I i).val < (I j).val := I.strictMono hij
    have hi := h i
    change (I i).val - offset < (I j).val - offset
    omega)

private theorem all_ge_head {d k : ℕ} (I : Fin (k + 1) ↪o Fin d) (i : Fin (k + 1)) :
    (I 0).val ≤ (I i).val :=
  I.monotone (Fin.zero_le i)

/-- Contributions of a shifted bordered factor, deleting matched identity entries
before translating the Jacobi rows. -/
def borderedFactorTerms (b : ℕ → ℝ) (interval : ℕ → ℕ → List Contribution)
    {M k : ℕ} (p : Fin M) (I J : Fin k ↪o Fin (M + 1)) : List Contribution :=
  match k, I, J with
  | 0, _, _ => [(0, 1)]
  | k + 1, I, J =>
    let offset := M - (p.val + 1)
    if hi : (I 0).val < offset then
      if I 0 = J 0 then borderedFactorTerms b interval p (tailIndices I) (tailIndices J)
      else []
    else if hj : (J 0).val < offset then []
    else if hitop : (I 0).val = offset then
      if hjtop : (J 0).val = offset then
        peelFactorTerms b interval
          (subtractIndices (tailIndices I) (offset + 1) (by
            intro i
            have hlt : (I 0).val < (I i.succ).val := I.strictMono (Fin.succ_pos i)
            change offset + 1 ≤ (I i.succ).val
            omega))
          (subtractIndices (tailIndices J) offset (fun i =>
            hjtop ▸ all_ge_head J i.succ))
      else []
    else
      peelFactorTerms b interval
        (subtractIndices I (offset + 1) (fun i => by have := all_ge_head I i; omega))
        (subtractIndices J offset (fun i => by have := all_ge_head J i; omega))

private theorem det_strip_head {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ[X])
    (h₀ : A 0 0 = 1) (hrow : ∀ j : Fin k, A 0 j.succ = 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h₀, hrow, Fin.succAbove_zero]

private theorem borderedEntry_pos (b : ℕ → ℝ) {i j : ℕ} (hi : 0 < i) :
    borderedEntry b i j = jacobiEntry b (i - 1) j := by
  simp only [borderedEntry, ite_eq_right (Nat.ne_of_gt hi), jacobiEntry, Matrix.of_apply,
    show i - 1 + 1 = i by omega]

theorem eval_borderedFactorTerms (b : ℕ → ℝ) (interval : ℕ → ℕ → List Contribution)
    (hinterval : ∀ s n, evalTerms (interval s n) = jacobiContinuant b s n)
    {M k : ℕ} (p : Fin M) (I J : Fin k ↪o Fin (M + 1)) :
    evalTerms (borderedFactorTerms b interval p I J) =
      matrixMinor (shiftedBordered b M p) I J := by
  induction k with
  | zero => simp [borderedFactorTerms, evalTerms, matrixMinor]
  | succ k ih =>
    rw [borderedFactorTerms]
    let offset := M - (p.val + 1)
    change evalTerms (if hi : (I 0).val < offset then _ else _) = _
    by_cases hi : (I 0).val < offset
    · rw [dite_eq_left hi]
      change (I 0).val < M - (p.val + 1) at hi
      by_cases he : I 0 = J 0
      · rw [ite_eq_left he, ih]
        unfold matrixMinor
        symm
        apply det_strip_head
        · change shiftedBordered b M p (I 0) (J 0) = 1
          simp only [shiftedBordered, Matrix.of_apply, ite_eq_left hi, ite_eq_left he]
        · intro j
          have h : I 0 ≠ J j.succ := by
            rw [he]
            exact ne_of_lt (J.strictMono (Fin.succ_pos j))
          change shiftedBordered b M p (I 0) (J j.succ) = 0
          simp only [shiftedBordered, Matrix.of_apply, ite_eq_left hi, ite_eq_right h]
      · rw [ite_eq_right he]
        change 0 = _
        symm
        unfold matrixMinor
        rcases lt_or_gt_of_ne (fun e => he (Fin.ext e)) with hlt | hgt
        · apply Matrix.det_eq_zero_of_row_eq_zero 0
          intro j
          have h : I 0 ≠ J j := by
            intro e
            have hj := all_ge_head J j
            rw [← e] at hj
            omega
          simp [shiftedBordered, hi, h]
        · apply Matrix.det_eq_zero_of_column_eq_zero 0
          intro i
          have hcol : (J 0).val < offset := hgt.trans hi
          have h : I i ≠ J 0 := by
            intro e
            have hir := all_ge_head I i
            rw [e] at hir
            omega
          by_cases hir : (I i).val < offset <;>
            simp [shiftedBordered, offset, hir, h, hcol]
    · rw [dite_eq_right hi]
      by_cases hj : (J 0).val < offset
      · rw [dite_eq_left hj]
        change 0 = _
        symm
        unfold matrixMinor
        apply Matrix.det_eq_zero_of_column_eq_zero 0
        intro i
        have hir := all_ge_head I i
        simp [shiftedBordered, offset, hj, show ¬ (I i).val < offset by omega]
      · rw [dite_eq_right hj]
        by_cases hitop : (I 0).val = offset
        · rw [dite_eq_left hitop]
          by_cases hjtop : (J 0).val = offset
          · rw [dite_eq_left hjtop, eval_peelFactorTerms b interval hinterval]
            unfold matrixMinor jacobiMinor
            symm
            rw [det_strip_head _]
            · congr 1
              apply Matrix.ext
              intro i j
              have hir : (I i.succ).val > offset := hitop ▸ I.strictMono (Fin.succ_pos i)
              have hjc : (J j.succ).val > offset := hjtop ▸ J.strictMono (Fin.succ_pos j)
              change shiftedBordered b M p (I i.succ) (J j.succ) =
                jacobiEntry b ((I i.succ).val - (offset + 1)) ((J j.succ).val - offset)
              simp only [shiftedBordered, Matrix.of_apply, ← show offset = M - (p.val + 1) from rfl,
                ite_eq_right (show ¬ (I i.succ).val < offset by omega),
                ite_eq_right (show ¬ (J j.succ).val < offset by omega)]
              rw [borderedEntry_pos b (by omega), Nat.sub_sub]
            · simp [shiftedBordered, offset, hitop, hjtop, borderedEntry]
            · intro j
              have hjc : (J j.succ).val > offset := hjtop ▸ J.strictMono (Fin.succ_pos j)
              simp [shiftedBordered, offset, hitop, borderedEntry,
                show ¬ (J j.succ).val < offset by omega,
                show (J j.succ).val - offset ≠ 0 by omega]
          · rw [dite_eq_right hjtop]
            change 0 = _
            symm
            unfold matrixMinor
            apply Matrix.det_eq_zero_of_row_eq_zero 0
            intro j
            have hjc := all_ge_head J j
            simp [shiftedBordered, offset, hitop, borderedEntry,
              show ¬ (J j).val < offset by omega,
              show (J j).val - offset ≠ 0 by omega]
        · rw [dite_eq_right hitop, eval_peelFactorTerms b interval hinterval]
          unfold matrixMinor jacobiMinor
          congr 1
          apply Matrix.ext
          intro i j
          have hir := all_ge_head I i
          have hjc := all_ge_head J j
          change jacobiEntry b ((I i).val - (offset + 1)) ((J j).val - offset) =
            shiftedBordered b M p (I i) (J j)
          simp only [shiftedBordered, Matrix.of_apply, ← show offset = M - (p.val + 1) from rfl,
            ite_eq_right (show ¬ (I i).val < offset by omega),
            ite_eq_right (show ¬ (J j).val < offset by omega)]
          rw [borderedEntry_pos b (by omega), Nat.sub_sub]

theorem borderedFactorTerms_nonneg (b : ℕ → ℝ) (interval : ℕ → ℕ → List Contribution)
    (hb : ∀ h > 0, 0 ≤ b h)
    (hinterval : ∀ s n, ∀ t ∈ interval s n, 0 ≤ t.2)
    {M k : ℕ} (p : Fin M) (I J : Fin k ↪o Fin (M + 1)) :
    ∀ t ∈ borderedFactorTerms b interval p I J, 0 ≤ t.2 := by
  induction k with
  | zero => simp [borderedFactorTerms]
  | succ k ih =>
    rw [borderedFactorTerms]
    split_ifs
    · exact ih _ _
    · simp
    · simp
    · exact peelFactorTerms_nonneg b interval hb hinterval _ _
    · simp
    · exact peelFactorTerms_nonneg b interval hb hinterval _ _

end

end D5.S3.Combinatorics.Hankel.ContinuousNarayana
