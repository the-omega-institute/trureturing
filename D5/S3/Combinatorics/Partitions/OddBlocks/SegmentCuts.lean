/- GID: D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin, mathlib/module/Mathlib.Combinatorics.Enumerative.Stirling, mathlib/module/Mathlib.Data.Fintype.BigOperators, mathlib/module/Mathlib.Data.Fintype.Sum, mathlib/module/Mathlib.Data.Finset.Sort, mathlib/module/Mathlib.Data.Fin.Tuple.Basic, mathlib/module/Mathlib.Order.Partition.Finpartition, mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset]
   utility: none
   digest: Moving the first paired cut reverses the sign on pairs of restricted-growth words. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Moving the first paired cut reverses the sign on pairs of restricted-growth words

Ehrenborg, Happ, Hedmark and Hettle, *Box polynomials and the excedance
matrix*, Questions 9.4 and 9.5, https://arxiv.org/abs/1708.09804v1.
Labels start at zero in Lean. Adding one recovers the paper's labels.
-/

namespace D5.S3.Combinatorics.Partitions.OddBlocks.Cuts

open Finset
open scoped BigOperators

variable {r m : ℕ}

private abbrev Segments (r : ℕ) := (i : Fin r) → List (Fin (i.val + 1))

def weight {r : ℕ} (s : Segments r) : ℕ := ∑ i, (s i).length

def Word (r m : ℕ) := {s : Segments r // weight s = m}

private theorem weight_snoc {r : ℕ} (s : Segments r) (xs : List (Fin (r + 1))) :
    weight (Fin.snoc s xs) = weight s + xs.length := by
  simp [weight, Fin.sum_univ_castSucc]

private def zeroWord (r : ℕ) : Word r 0 := ⟨fun _ => [], by simp [weight]⟩

private theorem zeroWord_unique (w : Word r 0) : w = zeroWord r := by
  apply Subtype.ext
  funext i
  apply List.length_eq_zero_iff.mp
  have h := Finset.single_le_sum (f := fun j => (w.val j).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change (w.val i).length ≤ weight w.val at h
  rw [w.property] at h
  exact Nat.eq_zero_of_le_zero h

private def zeroWeightEquiv (r : ℕ) : Word r 0 ≃ Unit where
  toFun _ := ()
  invFun _ := zeroWord r
  left_inv w := (zeroWord_unique w).symm
  right_inv _ := rfl

private def zeroLevelsEquiv (m : ℕ) : Word 0 (m + 1) ≃ Empty where
  toFun w := False.elim (by have h := w.property; simp [weight] at h)
  invFun e := e.elim
  left_inv w := False.elim (by have h := w.property; simp [weight] at h)
  right_inv e := e.elim

private def consLast {r m : ℕ} (x : Fin (r + 1)) (w : Word (r + 1) m) :
    Word (r + 1) (m + 1) :=
  ⟨Fin.snoc (Fin.init w.val) (x :: w.val (Fin.last r)), by
    rw [weight_snoc]
    have h : weight (Fin.init w.val) + (w.val (Fin.last r)).length = m := by
      simpa only [Fin.snoc_init_self, w.property] using
        (weight_snoc (Fin.init w.val) (w.val (Fin.last r))).symm
    simp only [List.length_cons]
    omega⟩

private def emptyLast {r m : ℕ} (w : Word r m) : Word (r + 1) m :=
  ⟨Fin.snoc w.val [], by simp [weight_snoc, w.property]⟩

private def splitLastAux {r m : ℕ} (pre : Segments r) :
    (xs : List (Fin (r + 1))) → weight pre + xs.length = m + 1 →
      (Fin (r + 1) × Word (r + 1) m) ⊕ Word r (m + 1)
  | [], h => .inr ⟨pre, by simpa using h⟩
  | x :: xs, h => .inl (x, ⟨Fin.snoc pre xs, by
      rw [weight_snoc]
      simp only [List.length_cons] at h
      omega⟩)

private def splitLast {r m : ℕ} (w : Word (r + 1) (m + 1)) :
    (Fin (r + 1) × Word (r + 1) m) ⊕ Word r (m + 1) :=
  splitLastAux (Fin.init w.val) (w.val (Fin.last r)) (by
    simpa only [Fin.snoc_init_self, w.property] using
      (weight_snoc (Fin.init w.val) (w.val (Fin.last r))).symm)

private theorem splitLastAux_nil {r m : ℕ} (pre : Segments r) (xs : List (Fin (r + 1)))
    (hw : weight pre + xs.length = m + 1) (h : xs = []) :
    splitLastAux pre xs hw = .inr ⟨pre, by simpa [h] using hw⟩ := by
  subst xs
  rfl

private theorem splitLastAux_cons {r m : ℕ} (pre : Segments r) (xs : List (Fin (r + 1)))
    (hw : weight pre + xs.length = m + 1) (x : Fin (r + 1)) (ys : List (Fin (r + 1)))
    (h : xs = x :: ys) :
    splitLastAux pre xs hw = .inl (x, ⟨Fin.snoc pre ys, by
      rw [weight_snoc]
      simp only [h, List.length_cons] at hw
      omega⟩) := by
  subst xs
  rfl

private def splitLastEquiv (r m : ℕ) :
    Word (r + 1) (m + 1) ≃ (Fin (r + 1) × Word (r + 1) m) ⊕ Word r (m + 1) where
  toFun := splitLast
  invFun := Sum.elim (fun (x, w) => consLast x w) emptyLast
  left_inv w := by
    cases h : w.val (Fin.last r) with
    | nil =>
      rw [splitLast, splitLastAux_nil _ _ _ h]
      apply Subtype.ext
      change Fin.snoc (Fin.init w.val) [] = w.val
      rw [← h, Fin.snoc_init_self]
    | cons x xs =>
      rw [splitLast, splitLastAux_cons _ _ _ _ _ h]
      apply Subtype.ext
      change Fin.snoc (Fin.init (Fin.snoc (Fin.init w.val) xs))
        (x :: Fin.snoc (Fin.init w.val) xs (Fin.last r)) = w.val
      rw [Fin.init_snoc, Fin.snoc_last, ← h, Fin.snoc_init_self]
  right_inv s := by
    rcases s with ⟨x, w⟩ | w
    · simp only [Sum.elim_inl]
      have hh : (consLast x w).val (Fin.last r) = x :: w.val (Fin.last r) := by simp [consLast]
      rw [splitLast, splitLastAux_cons _ _ _ x (w.val (Fin.last r)) hh]
      apply congrArg (fun w' : Word (r + 1) m => Sum.inl (x, w'))
      apply Subtype.ext
      change Fin.snoc (Fin.init (Fin.snoc (Fin.init w.val) (x :: w.val (Fin.last r))))
        (w.val (Fin.last r)) = w.val
      rw [Fin.init_snoc, Fin.snoc_init_self]
    · simp only [Sum.elim_inr]
      have hh : (emptyLast w).val (Fin.last r) = [] := by simp [emptyLast]
      rw [splitLast, splitLastAux_nil _ _ _ hh]
      apply congrArg Sum.inr
      apply Subtype.ext
      change Fin.init (Fin.snoc (α := fun i : Fin (r + 1) => List (Fin (i.val + 1))) w.val []) = w.val
      rw [Fin.init_snoc]

private theorem wordFinite (r m : ℕ) : Finite (Word r m) := by
  cases m with
  | zero => exact Finite.of_injective _ (zeroWeightEquiv r).injective
  | succ m =>
    cases r with
    | zero => exact Finite.of_injective _ (zeroLevelsEquiv m).injective
    | succ r =>
      have h₁ := wordFinite (r + 1) m
      have h₂ := wordFinite r (m + 1)
      let first : Fintype (Word (r + 1) m) := @Fintype.ofFinite _ h₁
      let second : Fintype (Word r (m + 1)) := @Fintype.ofFinite _ h₂
      exact Finite.of_injective _ (splitLastEquiv r m).injective
termination_by r + m

instance : Finite (Word r m) := wordFinite r m
noncomputable instance : Fintype (Word r m) := Fintype.ofFinite _

/-- The number of genuine r-record words with m nonrecords. -/
private theorem card_word (r m : ℕ) :
    Fintype.card (Word r m) = Nat.stirlingSecond (m + r) r := by
  cases m with
  | zero =>
    rw [Fintype.card_congr (zeroWeightEquiv r)]
    simp [Nat.stirlingSecond_self]
  | succ m =>
    cases r with
    | zero =>
      rw [Fintype.card_congr (zeroLevelsEquiv m)]
      simp
    | succ r =>
      rw [Fintype.card_congr (splitLastEquiv r m), Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, card_word (r + 1) m, card_word r (m + 1)]
      have e : m + 1 + (r + 1) = (m + (r + 1)) + 1 := by omega
      rw [e, Nat.stirlingSecond_succ_succ]
      congr 2
      omega
termination_by r + m


/-- Each level stores the concatenated nonrecord word and its cut. Both
factors have the same record at the start of that level. -/
structure CutPair (r m : ℕ) where
  word : Word r m
  cut : (i : Fin r) → Fin ((word.val i).length + 1)

private theorem CutPair.ext_data {p q : CutPair r m}
    (hw : p.word.val = q.word.val) (hc : ∀ i, (p.cut i).val = (q.cut i).val) : p = q := by
  cases p with
  | mk pw pc =>
    cases q with
    | mk qw qc =>
      have e : pw = qw := Subtype.ext hw
      subst qw
      congr
      funext i
      exact Fin.ext (hc i)

private def leftSegments (p : CutPair r m) : Segments r :=
  fun i => (p.word.val i).take (p.cut i).val

private def rightSegments (p : CutPair r m) : Segments r :=
  fun i => (p.word.val i).drop (p.cut i).val

private def leftLength (p : CutPair r m) : ℕ := ∑ i, (p.cut i).val

private theorem leftSegments_weight (p : CutPair r m) :
    weight (leftSegments p) = leftLength p := by
  unfold weight leftLength leftSegments
  apply Finset.sum_congr rfl
  intro i _
  rw [List.length_take, min_eq_left (Nat.le_of_lt_succ (p.cut i).isLt)]

private theorem segments_weight_add (p : CutPair r m) :
    weight (leftSegments p) + weight (rightSegments p) = m := by
  refine Eq.trans ?_ p.word.property
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← List.length_append]
  exact congrArg List.length (List.take_append_drop _ _)

private abbrev WordPairs (r m : ℕ) := Σ k : Fin (m + 1), Word r k.val × Word r (m - k.val)

def split (p : CutPair r m) : WordPairs r m :=
  have h := segments_weight_add p
  have e := leftSegments_weight p
  ⟨⟨leftLength p, by omega⟩, ⟨leftSegments p, e⟩, ⟨rightSegments p, by change _ = m - leftLength p; omega⟩⟩

private def join (w : WordPairs r m) : CutPair r m :=
  ⟨⟨fun i => w.2.1.val i ++ w.2.2.val i, by
      simp only [weight, List.length_append, Finset.sum_add_distrib]
      change weight w.2.1.val + weight w.2.2.val = m
      rw [w.2.1.property, w.2.2.property]
      have h := w.1.isLt
      omega⟩,
    fun i => ⟨(w.2.1.val i).length, by simp only [List.length_append]; omega⟩⟩

@[simp] theorem join_split (p : CutPair r m) : join (split p) = p := by
  apply CutPair.ext_data
  · funext i
    exact List.take_append_drop _ _
  · intro i
    exact (List.length_take).trans (min_eq_left (Nat.le_of_lt_succ (p.cut i).isLt))

@[simp] theorem leftSegments_join (w : WordPairs r m) :
    leftSegments (join w) = w.2.1.val := by
  funext i
  exact List.take_left

@[simp] theorem rightSegments_join (w : WordPairs r m) :
    rightSegments (join w) = w.2.2.val := by
  funext i
  exact List.drop_left

private theorem wordPairs_ext {a b : WordPairs r m}
    (h : a.1.val = b.1.val) (hl : a.2.1.val = b.2.1.val) (hr : a.2.2.val = b.2.2.val) :
    a = b := by
  rcases a with ⟨i, al, ar⟩
  rcases b with ⟨j, bl, br⟩
  have hij : i = j := Fin.ext h
  subst j
  have el : al = bl := Subtype.ext hl
  have er : ar = br := Subtype.ext hr
  cases el
  cases er
  rfl

@[simp] theorem split_join (w : WordPairs r m) : split (join w) = w := by
  apply wordPairs_ext
  · exact (leftSegments_weight (join w)).symm.trans
      ((congrArg weight (leftSegments_join w)).trans w.2.1.property)
  · exact leftSegments_join w
  · exact rightSegments_join w

def cutPairEquiv (r m : ℕ) : CutPair r m ≃ WordPairs r m :=
  ⟨split, join, join_split, split_join⟩

noncomputable instance : Fintype (CutPair r m) :=
  Fintype.ofEquiv (WordPairs r m) (cutPairEquiv r m).symm

/-- At even cuts, move one letter left if one is available.
At odd cuts, move one letter right. -/
def stepCut (n : ℕ) (c : Fin (n + 1)) : Fin (n + 1) :=
  if c.val % 2 = 0 then
    if h : c.val < n then ⟨c.val + 1, by omega⟩ else c
  else ⟨c.val - 1, by omega⟩

private theorem stepCut_eq_self_iff (n : ℕ) (c : Fin (n + 1)) :
    stepCut n c = c ↔ c.val = n ∧ n % 2 = 0 := by
  have hc := c.isLt
  unfold stepCut
  split <;> rename_i hp
  · split <;> rename_i hi
    · simp only [Fin.ext_iff]
      omega
    · omega
  · simp only [Fin.ext_iff]
    omega

private theorem stepCut_involutive (n : ℕ) : Function.Involutive (stepCut n) := by
  intro c
  have hc := c.isLt
  by_cases he : c.val % 2 = 0
  · by_cases h : c.val < n
    · have ho : (c.val + 1) % 2 ≠ 0 := by omega
      simp [stepCut, he, h, ho]
    · simp [stepCut, he, h]
  · have hEven : (c.val - 1) % 2 = 0 := by omega
    have hLt : c.val - 1 < n := by omega
    have e : c.val - 1 + 1 = c.val := by omega
    simp [stepCut, he, hEven, hLt, e]

private theorem stepCut_adjacent {n : ℕ} {c : Fin (n + 1)} (h : stepCut n c ≠ c) :
    (stepCut n c).val = c.val + 1 ∨ (stepCut n c).val + 1 = c.val := by
  have hc := c.isLt
  by_cases he : c.val % 2 = 0
  · by_cases hl : c.val < n
    · exact Or.inl (by simp [stepCut, he, hl])
    · exact False.elim (h (by simp [stepCut, he, hl]))
  · right
    simp only [stepCut, ite_eq_right he, Fin.val_mk]
    omega

private def eligible (p : CutPair r m) : Finset (Fin r) :=
  Finset.univ.filter fun i => stepCut (p.word.val i).length (p.cut i) ≠ p.cut i

@[simp] theorem mem_eligible (p : CutPair r m) (i : Fin r) :
    i ∈ eligible p ↔ stepCut (p.word.val i).length (p.cut i) ≠ p.cut i := by
  simp [eligible]

private def toggleAt (p : CutPair r m) (i : Fin r) : CutPair r m :=
  ⟨p.word, Function.update p.cut i (stepCut (p.word.val i).length (p.cut i))⟩

private theorem eligible_toggleAt (p : CutPair r m) (i : Fin r) :
    eligible (toggleAt p i) = eligible p := by
  ext j
  simp only [mem_eligible, toggleAt]
  by_cases e : j = i
  · subst j
    rw [Function.update_self, stepCut_involutive]
    exact ne_comm
  · rw [Function.update_of_ne e]

private theorem toggleAt_toggleAt (p : CutPair r m) (i : Fin r) :
    toggleAt (toggleAt p i) i = p := by
  refine CutPair.ext_data (p := toggleAt (toggleAt p i) i) (q := p) rfl ?_
  intro j
  by_cases e : j = i
  · subst j
    simp only [toggleAt, Function.update_self]
    exact congrArg Fin.val (stepCut_involutive _ _)
  · simp [toggleAt, Function.update_of_ne e]

/-- Toggle the first matched cut, leaving all level words unchanged. -/
def involute (p : CutPair r m) : CutPair r m :=
  if h : (eligible p).Nonempty then toggleAt p ((eligible p).min' h) else p

theorem involute_at_first (p : CutPair r m) (h : (eligible p).Nonempty) :
    involute p = toggleAt p ((eligible p).min' h) ∧
      ∀ j ∈ eligible p, (eligible p).min' h ≤ j := by
  exact ⟨dite_eq_left h, fun j hj => Finset.min'_le _ _ hj⟩

theorem involute_involutive (r m : ℕ) : Function.Involutive (@involute r m) := by
  intro p
  by_cases h : (eligible p).Nonempty
  · have he := eligible_toggleAt p ((eligible p).min' h)
    have h' : (eligible (toggleAt p ((eligible p).min' h))).Nonempty := by simpa only [he] using h
    rw [(involute_at_first p h).1, (involute_at_first _ h').1]
    have e : (eligible (toggleAt p ((eligible p).min' h))).min' h' = (eligible p).min' h := by
      simp only [he]
    rw [e, toggleAt_toggleAt]
  · simp [involute, h]

private theorem fixed_iff_no_eligible (p : CutPair r m) :
    involute p = p ↔ ¬ (eligible p).Nonempty := by
  by_cases h : (eligible p).Nonempty
  · simp only [(involute_at_first p h).1, h, not_true_eq_false, iff_false]
    intro e
    let i := (eligible p).min' h
    have hi := (mem_eligible p i).mp ((eligible p).min'_mem h)
    apply hi
    apply Fin.ext
    have ev := congrArg (fun q : CutPair r m => (q.cut i).val) e
    simpa [toggleAt, i] using ev
  · simp [involute, h]

def EvenWord (r m : ℕ) := {w : Word r m // ∀ i, (w.val i).length % 2 = 0}

theorem fixed_iff (p : CutPair r m) :
    involute p = p ↔
      ∀ i, (p.cut i).val = (p.word.val i).length ∧ (p.word.val i).length % 2 = 0 := by
  rw [fixed_iff_no_eligible]
  simp [Finset.Nonempty, stepCut_eq_self_iff]

def sign (p : CutPair r m) : ℤ := (-1) ^ leftLength p

theorem fixed_sign (p : CutPair r m) (h : involute p = p) : sign p = 1 := by
  have hc := (fixed_iff p).mp h
  rw [sign, leftLength, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_eq_one
  intro i _
  have e : (p.cut i).val = 2 * ((p.word.val i).length / 2) := by
    obtain ⟨hl, hp⟩ := hc i
    omega
  rw [e, pow_mul]
  simp

private theorem sign_toggleAt (p : CutPair r m) (i : Fin r) (hi : i ∈ eligible p) :
    sign (toggleAt p i) = - sign p := by
  have ha := stepCut_adjacent ((mem_eligible p i).mp hi)
  let rest := ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, (p.cut j).val
  have hp : leftLength p = rest + (p.cut i).val := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have ht : leftLength (toggleAt p i) = rest + (stepCut (p.word.val i).length (p.cut i)).val := by
    unfold leftLength
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [toggleAt, Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rcases ha with ha | ha
  · have e : leftLength (toggleAt p i) = leftLength p + 1 := by omega
    simp [sign, e, pow_succ]
  · have e : leftLength p = leftLength (toggleAt p i) + 1 := by omega
    simp [sign, e, pow_succ]

theorem sign_involute_of_ne (p : CutPair r m) (h : involute p ≠ p) :
    sign (involute p) = - sign p := by
  have he : (eligible p).Nonempty := by
    by_contra hn
    exact h ((fixed_iff_no_eligible p).mpr hn)
  rw [(involute_at_first p he).1]
  exact sign_toggleAt _ _ ((eligible p).min'_mem he)

private def terminal (w : EvenWord r m) : CutPair r m :=
  ⟨w.val, fun i => ⟨(w.val.val i).length, Nat.lt_succ_self _⟩⟩

def fixedEquiv (r m : ℕ) : {p : CutPair r m // involute p = p} ≃ EvenWord r m where
  toFun p := ⟨p.val.word, fun i => ((fixed_iff p.val).mp p.property i).2⟩
  invFun w := ⟨terminal w, (fixed_iff _).mpr (fun i => ⟨rfl, w.property i⟩)⟩
  left_inv p := by
    apply Subtype.ext
    refine CutPair.ext_data (p := terminal _) (q := p.val) rfl ?_
    exact fun i => (((fixed_iff p.val).mp p.property i).1).symm
  right_inv _ := rfl

noncomputable instance : Fintype (EvenWord r m) := Fintype.ofFinite
  {w : Word r m // ∀ i, (w.val i).length % 2 = 0}

/-- The weight of each individual Stirling fiber, including the left sign. -/
private theorem signed_fiber (r m : ℕ) (k : Fin (m + 1)) :
    (∑ w : Word r k.val × Word r (m - k.val), sign (join ⟨k, w⟩)) =
      (-1 : ℤ) ^ k.val * Nat.stirlingSecond (k.val + r) r *
        Nat.stirlingSecond (m - k.val + r) r := by
  have h (w : Word r k.val × Word r (m - k.val)) : leftLength (join ⟨k, w⟩) = k.val := by
    rw [← leftSegments_weight, leftSegments_join]
    exact w.1.property
  simp only [sign, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    card_word, Nat.cast_mul]
  ac_rfl

def stirlingConvolution (r m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1),
    (-1 : ℤ) ^ k * Nat.stirlingSecond (k + r) r * Nat.stirlingSecond (m - k + r) r

private theorem signed_sum_eq_convolution (r m : ℕ) :
    (∑ p : CutPair r m, sign p) = stirlingConvolution r m := by
  calc
    _ = ∑ w : WordPairs r m, sign (join w) :=
      Fintype.sum_equiv (cutPairEquiv r m) _ _ (fun p => by simp [cutPairEquiv])
    _ = _ := by
      rw [stirlingConvolution, ← Fin.sum_univ_eq_sum_range]
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl (fun k _ => signed_fiber r m k)

theorem signed_sum_eq_fixed (r m : ℕ) :
    (∑ p : CutPair r m, sign p) = Fintype.card (EvenWord r m) := by
  classical
  let fixed := (Finset.univ : Finset (CutPair r m)).filter fun p => involute p = p
  have hm (p : CutPair r m) : p ∈ fixed ↔ involute p = p := by simp [fixed]
  have hn (p : CutPair r m) : p ∈ fixedᶜ ↔ involute p ≠ p := by simp [hm]
  have cancel : ∑ p ∈ fixedᶜ, sign p = 0 := by
    refine Finset.sum_involution (fun p _ => involute p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [sign_involute_of_ne p ((hn p).mp hp), add_neg_cancel]
    · intro p hp _
      exact (hn p).mp hp
    · intro p hp
      apply (hn (involute p)).mpr
      rw [involute_involutive r m p]
      exact Ne.symm ((hn p).mp hp)
    · intro p _
      exact involute_involutive r m p
  let _ : Fintype {p : CutPair r m // involute p = p} := Fintype.ofFinite _
  have hc : fixed.card = Fintype.card (EvenWord r m) :=
    (Fintype.card_of_subtype fixed hm).symm.trans (Fintype.card_congr (fixedEquiv r m))
  rw [← Finset.sum_add_sum_compl fixed, cancel, add_zero]
  calc
    _ = ∑ _p ∈ fixed, (1 : ℤ) :=
      Finset.sum_congr rfl (fun p hp => fixed_sign p ((hm p).mp hp))
    _ = _ := by simp [hc]

/-- Corollary 4.7's convolution counts the words with an even segment
at every level, including the tail. -/
theorem convolution_eq_even_words (r m : ℕ) :
    stirlingConvolution r m = Fintype.card (EvenWord r m) :=
  (signed_sum_eq_convolution r m).symm.trans (signed_sum_eq_fixed r m)

end D5.S3.Combinatorics.Partitions.OddBlocks.Cuts
