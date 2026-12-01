/- GID: D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original flat Bernoulli game and the recurrence for its losing-word counts. -/

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-! The flat Bernoulli game of Hetyei, arXiv:0912.0573v1, §6.
At paper index i+1, a stored digit d stands for the label d+1. A move
keeps a nonempty prefix and deletes a suffix whose first label is its
strict minimum. The recursive predicate follows these cuts down to
positions with no legal move. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Hetyei

/-- Digits are stored one below the labels in the flat Bernoulli game. -/
def Word (n : ℕ) := (i : Fin n) → Fin (i.val + 1)
deriving Fintype

def digit {n : ℕ} (w : Word n) (i : ℕ) : ℕ :=
  if h : i < n then (w ⟨i, h⟩).val else 0

private theorem digit_le {n : ℕ} (w : Word n) (i : ℕ) : digit w i ≤ i := by
  unfold digit
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · omega

def takeWord {k n : ℕ} (w : Word n) (h : k ≤ n) : Word k :=
  fun i => w ⟨i.val, i.isLt.trans_le h⟩

@[simp] private theorem digit_prefix {k n : ℕ} (w : Word n) (h : k ≤ n) {i : ℕ} (hi : i < k) :
    digit (takeWord w h) i = digit w i := by
  simp [digit, hi, hi.trans_le h, takeWord]

@[simp] private theorem prefix_prefix {j k n : ℕ} (w : Word n) (h : k ≤ n) (hj : j ≤ k) :
    takeWord (takeWord w h) hj = takeWord w (hj.trans h) := rfl

private theorem word_ext {n : ℕ} {v w : Word n}
    (h : ∀ i < n, digit v i = digit w i) : v = w := by
  funext i
  apply Fin.ext
  simpa [digit, i.isLt] using h i i.isLt

/-- The remaining rank must be positive and the first deleted digit
must be strictly smaller than each of the other deleted digits. -/
def Legal {n : ℕ} (w : Word n) (k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ ∀ j, k < j → j < n → digit w k < digit w j

/-- A position is losing in normal play if no legal cut reaches a losing prefix. -/
def Losing (n : ℕ) (w : Word n) : Prop :=
  ∀ k, (h : Legal w k) → ¬ Losing k (takeWord w h.2.1.le)
termination_by n
decreasing_by exact h.2.1

private theorem losing_iff {n : ℕ} {w : Word n} :
    Losing n w ↔ ∀ k, (h : Legal w k) → ¬ Losing k (takeWord w h.2.1.le) := by
  exact iff_of_eq (Losing.eq_def n w)

private theorem legal_prefix {n j k : ℕ} {w : Word n} (hj : Legal w j) (hk : Legal w k)
    (h : j < k) : Legal (takeWord w hk.2.1.le) j := by
  refine ⟨hj.1, h, fun i hji hik => ?_⟩
  rw [digit_prefix _ _ h, digit_prefix _ _ hik]
  exact hj.2.2 i hji (hik.trans hk.2.1)

private def WinningMove {n : ℕ} (w : Word n) :=
  { k : ℕ // ∃ h : Legal w k, Losing k (takeWord w h.2.1.le) }

private theorem winningMove_unique {n : ℕ} {w : Word n} : Subsingleton (WinningMove w) := by
  constructor
  intro ⟨j, hj, hLj⟩ ⟨k, hk, hLk⟩
  apply Subtype.ext
  rcases lt_trichotomy j k with hjk | h | hkj
  · exact False.elim ((losing_iff.mp hLk) j (legal_prefix hj hk hjk) hLj)
  · exact h
  · exact False.elim ((losing_iff.mp hLj) k (legal_prefix hk hj hkj) hLk)

/-- The number of kernel positions of rank n. -/
noncomputable def kappa (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {w : Word n // Losing n w}

private theorem word_card (n : ℕ) : Fintype.card (Word n) = n.factorial := by
  change Fintype.card ((i : Fin n) → Fin (i.val + 1)) = _
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun j => j + 1)]
  exact Finset.prod_range_add_one_eq_factorial n

/-- Legal extensions of a fixed prefix. Written with first deleted digit a
and the remaining digits translated down by a+1. -/
private def Tail (k d : ℕ) :=
  Σ a : Fin (k + 1), (i : Fin d) → Fin (k + 1 + i.val - a.val)

private instance (k d : ℕ) : Fintype (Tail k d) := by
  unfold Tail
  infer_instance

private theorem attach_lt {n k d : ℕ} (hn : n = k + d + 1) (i : Fin d) :
    k + 1 + i.val < n := by have := i.isLt; omega

private def extract {n k d : ℕ} (hn : n = k + d + 1) {w : Word n} (h : Legal w k) :
    Tail k d :=
  ⟨⟨digit w k, Nat.lt_succ_of_le (digit_le w k)⟩, fun i =>
    ⟨digit w (k + 1 + i.val) - (digit w k + 1), by
      have hi := attach_lt hn i
      have hlow := h.2.2 _ (by omega) hi
      have hhigh := digit_le w (k + 1 + i.val)
      change _ < k + 1 + i.val - digit w k
      omega⟩⟩

private def attach {n k d : ℕ} (_hn : n = k + d + 1) (v : Word k) (s : Tail k d) : Word n :=
  fun i =>
    if h : i.val < k then v ⟨i.val, h⟩
    else if he : i.val = k then
      ⟨s.1.val, by have := s.1.isLt; omega⟩
    else
      let j : Fin d := ⟨i.val - (k + 1), by have := i.isLt; omega⟩
      ⟨s.1.val + 1 + (s.2 j).val, by have := (s.2 j).isLt; dsimp [j] at *; omega⟩

private theorem digit_attach_prefix {n k d : ℕ} (hn : n = k + d + 1) (v : Word k)
    (s : Tail k d) {i : ℕ} (hi : i < k) :
    digit (attach hn v s) i = digit v i := by
  have hin : i < n := by omega
  simp [digit, attach, hi, hin]

private theorem digit_attach_first {n k d : ℕ} (hn : n = k + d + 1) (v : Word k)
    (s : Tail k d) : digit (attach hn v s) k = s.1.val := by
  have hkn : k < n := by omega
  simp [digit, attach, hkn]

private theorem digit_attach_tail {n k d : ℕ} (hn : n = k + d + 1) (v : Word k)
    (s : Tail k d) (i : Fin d) :
    digit (attach hn v s) (k + 1 + i.val) = s.1.val + 1 + (s.2 i).val := by
  have hi := attach_lt hn i
  have h₁ : ¬ k + 1 + i.val < k := by omega
  have h₂ : ¬ k + 1 + i.val = k := by omega
  simp only [digit, hi, dite_true, attach, h₁, dite_false, h₂]
  have he : (⟨k + 1 + i.val - (k + 1), by omega⟩ : Fin d) = i :=
    Fin.ext (by simp)
  exact congrArg (fun j : Fin d => s.1.val + 1 + (s.2 j).val) he

private theorem legal_attach {n k d : ℕ} (hn : n = k + d + 1) (v : Word k)
    (s : Tail k d) (hk : 0 < k) : Legal (attach hn v s) k := by
  refine ⟨hk, by omega, fun j hkj hjn => ?_⟩
  let i : Fin d := ⟨j - (k + 1), by omega⟩
  have hej : k + 1 + i.val = j := by dsimp [i]; omega
  rw [digit_attach_first, ← hej, digit_attach_tail]
  omega

private theorem prefix_attach {n k d : ℕ} (hn : n = k + d + 1) (v : Word k)
    (s : Tail k d) (h : k ≤ n) : takeWord (attach hn v s) h = v := by
  apply word_ext
  intro i hi
  rw [digit_prefix _ _ hi, digit_attach_prefix _ _ _ hi]

private theorem tail_ext {k d : ℕ} {s t : Tail k d} (h : s.1.val = t.1.val)
    (hd : ∀ i, (s.2 i).val = (t.2 i).val) : s = t := by
  rcases s with ⟨a, f⟩
  rcases t with ⟨b, g⟩
  have hab : a = b := Fin.ext h
  subst b
  have hfg : f = g := funext fun i => Fin.ext (hd i)
  rw [hfg]

private noncomputable def splitLegal {n k d : ℕ} (hn : n = k + d + 1) (hk : 0 < k) :
    { w : Word n // ∃ h : Legal w k, Losing k (takeWord w h.2.1.le) } ≃
      { v : Word k // Losing k v } × Tail k d where
  toFun w :=
    let h := w.2.choose
    (⟨takeWord w.val h.2.1.le, w.2.choose_spec⟩, extract hn h)
  invFun p := ⟨attach hn p.1.val p.2, by
    refine ⟨legal_attach hn p.1.val p.2 hk, ?_⟩
    rw [prefix_attach]
    exact p.1.2⟩
  left_inv w := by
    apply Subtype.ext
    apply word_ext
    intro i hi
    rcases lt_trichotomy i k with hil | rfl | hki
    · rw [digit_attach_prefix _ _ _ hil, digit_prefix _ _ hil]
    · rw [digit_attach_first]
      rfl
    · let j : Fin d := ⟨i - (k + 1), by omega⟩
      have hej : k + 1 + j.val = i := by dsimp [j]; omega
      rw [← hej, digit_attach_tail]
      change digit w.val k + 1 + (digit w.val (k + 1 + j.val) - (digit w.val k + 1)) = _
      have := w.2.choose.2.2 _ (by omega : k < k + 1 + j.val) (attach_lt hn j)
      omega
  right_inv p := by
    apply Prod.ext
    · exact Subtype.ext (prefix_attach hn p.1.val p.2 (by omega))
    · change extract hn (legal_attach hn p.1.val p.2 hk) = p.2
      apply tail_ext
      · exact digit_attach_first _ _ _
      · intro i
        change digit (attach hn p.1.val p.2) (k + 1 + i.val) -
          (digit (attach hn p.1.val p.2) k + 1) = _
        rw [digit_attach_tail, digit_attach_first]
        omega

private theorem tail_card (k d : ℕ) : Fintype.card (Tail k d) =
    d.factorial * (k + d + 1).choose (d + 1) := by
  unfold Tail
  rw [Fintype.card_sigma]
  simp only [Fintype.card_pi, Fintype.card_fin]
  calc
    _ = ∑ a : Fin (k + 1), ((k - a.val) + 1).ascFactorial d := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Nat.ascFactorial_eq_prod_range]
      rw [Fin.prod_univ_eq_prod_range (fun i => k + 1 + i - a.val)]
      apply Finset.prod_congr rfl
      intro i _
      have := a.isLt
      omega
    _ = ∑ a : Fin (k + 1), (a.val + 1).ascFactorial d := by
      apply Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (k + 1)))
      intro a
      rw [Fin.revPerm_apply, Fin.val_rev]
      simp
    _ = _ := by
      simp_rw [Nat.ascFactorial_eq_factorial_mul_choose]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => (a + d).choose d)]
      rw [Nat.sum_range_add_choose]

private noncomputable def legalLosing (n : ℕ) (j : Fin n) :=
  {w : Word (n + 1) // ∃ h : Legal w (j.val + 1),
    Losing (j.val + 1) (takeWord w h.2.1.le)}

private noncomputable def winningPartition (n : ℕ) :
    {w : Word (n + 1) // ¬ Losing (n + 1) w} ≃ Σ j : Fin n, legalLosing n j := by
  classical
  have ex (w : {w : Word (n + 1) // ¬ Losing (n + 1) w}) :
      ∃ k, ∃ h : Legal w.val k, Losing k (takeWord w.val h.2.1.le) := by
    have hw := w.property
    rw [losing_iff] at hw
    push Not at hw
    exact hw
  refine
    { toFun := fun w =>
        let k := (ex w).choose
        let h := (ex w).choose_spec.choose
        let j : Fin n := ⟨k - 1, by have hh : k < n + 1 := h.2.1; have hp : 0 < k := h.1; omega⟩
        ⟨j, ⟨w.val, by
          have he : j.val + 1 = k := by have := h.1; dsimp [j]; omega
          exact (congrArg (fun k => ∃ h : Legal w.val k, Losing k
            (takeWord w.val h.2.1.le)) he).mpr (ex w).choose_spec⟩⟩
      invFun := fun p => ⟨p.2.val, by
        obtain ⟨h, hl⟩ := p.2.property
        exact fun hw => (losing_iff.mp hw) _ h hl⟩
      left_inv := fun w => Subtype.ext rfl
      right_inv := ?_ }
  rintro ⟨j, w, hw⟩
  dsimp
  apply Sigma.subtype_ext
  · apply Fin.ext
    let v : {w : Word (n + 1) // ¬ Losing (n + 1) w} :=
      ⟨w, fun hl => (losing_iff.mp hl) _ hw.choose hw.choose_spec⟩
    change (ex v).choose - 1 = j.val
    have h : (ex v).choose = j.val + 1 :=
      congrArg Subtype.val
        ((winningMove_unique (w := w)).allEq
          (⟨_, (ex v).choose_spec⟩ : WinningMove w) ⟨_, hw⟩)
    omega
  · rfl

/-- Partition winning words by the rank of their unique losing follower. -/
theorem kappa_recurrence (n : ℕ) :
    (n + 1).factorial = kappa (n + 1) +
      ∑ j : Fin n, kappa (j.val + 1) * ((n - (j.val + 1)).factorial *
        (n + 1).choose (n - j.val)) := by
  classical
  let P := fun w : Word (n + 1) => Losing (n + 1) w
  let (j : Fin n) : Fintype (legalLosing n j) := by
    unfold legalLosing
    infer_instance
  rw [← word_card]
  calc
    _ = Fintype.card {w // P w} + Fintype.card {w // ¬ P w} := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl P).symm
    _ = _ := by
      rw [Fintype.card_congr (winningPartition n), Fintype.card_sigma]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hj := j.isLt
      have he : n + 1 = (j.val + 1) + (n - (j.val + 1)) + 1 := by omega
      unfold legalLosing
      rw [Fintype.card_congr (splitLegal he (by omega)), Fintype.card_prod, tail_card, ← he]
      have hd : n - (j.val + 1) + 1 = n - j.val := by omega
      rw [hd]
      rfl

end Hetyei
