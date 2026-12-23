/- GID: D5/S3/Combinatorics/SubsetSums/ShentuCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubsetSums/ShentuCounts
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Finset.Powerset,mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/SubsetSums/ShentuCounts.result; instance=D5/S3/Combinatorics/SubsetSums/ShentuCounts.initial
   digest: Shentu’s subset count exceeds its index from the eighth term onward. -/

import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Buyun Shentu, OEIS A400093, revision 11, lines 5, 6 and 11.
The indices in the powerset are zero-based. Equal weights at distinct indices
give distinct choices. The first three weights are prescribed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.SubsetSums.ShentuCounts

/-- The prefix of length n, with the first seed terms prescribed. -/
def subsetPrefix (seed : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun n old i =>
    if i = n + 1 then
      if n + 1 ≤ seed then n + 1
      else ((Finset.range n).powerset.filter
        (fun s => (∑ j ∈ s, old (j + 1)) = n + 1)).card
    else old i)

/-- Buyun Shentu’s sequence with seed 1, 2, 3. -/
def shentu (n : ℕ) : ℕ := subsetPrefix 3 n n


/- For a row f of subset counts, mass f t counts all subsets with sum below t.
Appending a weight adds one translate of the row. -/
private def mass (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => mass f n + f n

private lemma massSucc (f : ℕ → ℕ) (t : ℕ) : mass f (t+1) = mass f t + f t := rfl
private lemma massZero (f : ℕ → ℕ) : mass f 0 = 0 := rfl

private def addWeight (f : ℕ → ℕ) (w t : ℕ) := f t + if w ≤ t then f (t-w) else 0

private lemma massAdd (f : ℕ → ℕ) (w t : ℕ) :
    mass (addWeight f w) t = mass f t + mass f (t-w) := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    rw [mass, ih, massSucc f t, addWeight]
    split
    next h => rw [show t+1-w=t-w+1 by omega, massSucc f (t-w)]; omega
    next h => rw [show t+1-w=0 by omega, show t-w=0 by omega]; omega

/- j weights have total s. The middle bound gives the desired lower estimate.
The cumulative estimates bound the next weight by at most a third of s. A shift
by w can lose up to nine at a small degree. The term 9 min(j,t) pays for that
loss, since a shift reaching t satisfies j+1 < w ≤ t. Beyond s the translated
row instead contributes at least 9(s-w), enough for the increase 18w. -/
private structure Good (f : ℕ → ℕ) (j s : ℕ) : Prop where
  large : 16 ≤ j
  enough : 4*(j+1) ≤ s
  balance : mass f (j+1) = s + 18
  middle : ∀ t, 8 ≤ t → t+8 ≤ s → min t (s-t) < f t
  early : ∀ t, 17 ≤ t → t < 28 → 28 ≤ f t ∧ 3*f t + 18 ≤ mass f t
  small : ∀ t, t < 28 → 3*f t ≤ mass f t + 9
  gap : ∀ t, 28 ≤ t → 3*f t + 18*min t s ≤ mass f t + 9*min j t

private lemma Good.next {f j s} (h : Good f j s) :
    j+1 < f (j+1) ∧ 28 ≤ f (j+1) ∧ 3*f (j+1) ≤ s := by
  have a := h.large
  have b := h.enough
  have c := h.balance
  have d := h.middle (j+1) (by omega) (by omega)
  by_cases e : j+1 < 28
  · have := h.early (j+1) (by omega) e
    omega
  have := h.gap (j+1) (by omega)
  omega

private lemma middle_step {f j s w} (h : Good f j s) (hw : 28 ≤ w) (hs : 3*w ≤ s)
    (t : ℕ) (a : 8 ≤ t) (b : t+8 ≤ s+w) :
    min t (s+w-t) < addWeight f w t := by
  unfold addWeight
  by_cases l : 2*t ≤ s
  · have := h.middle t a (by omega)
    omega
  rw [ite_eq_left (by omega)]
  have d := h.middle (t-w) (by omega) (by omega)
  by_cases r : s ≤ 2*(t-w)
  · omega
  have := h.middle t a (by omega)
  omega

private lemma gap_step {f j s w} (h : Good f j s) (hw : 28 ≤ w) (hs : 3*w ≤ s)
    (hj : j+1 < w) (t : ℕ) (ht : 28 ≤ t) :
    3*addWeight f w t + 18*min t (s+w) ≤ mass (addWeight f w) t + 9*min (j+1) t := by
  rw [massAdd, addWeight]
  have g := h.gap t ht
  split
  next he =>
    by_cases e : t-w < 28
    · have := h.small (t-w) e
      omega
    have := h.gap (t-w) (by omega)
    omega
  next he => omega

private lemma Good.step {f j s} (h : Good f j s) :
    Good (addWeight f (f (j+1))) (j+1) (s+f (j+1)) := by
  obtain ⟨hj,hw,hs⟩ := h.next
  have a := h.large
  have b := h.enough
  refine ⟨by omega, by omega, ?_, middle_step h hw hs, ?_, ?_, gap_step h hw hs hj⟩
  · rw [massAdd, show j+1+1-f (j+1)=0 by omega, massZero f, massSucc f (j+1), h.balance]
    omega
  · intro t u v
    rw [massAdd, addWeight, ite_eq_right (by omega)]
    have := h.early t u v
    omega
  · intro t v
    rw [massAdd, addWeight, ite_eq_right (by omega)]
    have := h.small t v
    omega

/- Finite rows with a zero tail. The scan tracks the degree and the mass
strictly below it. Its final test certifies the inequalities on the entire tail. -/
private def read : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::_, 0 => a
  | _::l, n+1 => read l n

private def plus : List ℕ → List ℕ → List ℕ
  | [], v => v
  | u, [] => u
  | a::l, b::r => (a+b)::plus l r

private def push (l : List ℕ) (w : ℕ) := plus l (List.replicate w 0 ++ l)

private lemma read_plus (l r : List ℕ) (t : ℕ) :
    read (plus l r) t = read l t + read r t := by
  induction l generalizing r t with
  | nil => simp [plus,read]
  | cons a l ih =>
    cases r with
    | nil => simp [plus,read]
    | cons b r => cases t <;> simp [plus,read,ih]

private lemma read_shift (w t : ℕ) (l : List ℕ) :
    read (List.replicate w 0 ++ l) t = if w ≤ t then read l (t-w) else 0 := by
  induction w generalizing t with
  | zero => simp
  | succ w ih =>
    cases t <;> simp [List.replicate_succ,read,ih]

private lemma read_push (l : List ℕ) (w : ℕ) :
    addWeight (read l) w = read (push l w) := by
  funext t
  rw [addWeight, push, read_plus, read_shift]

private def point (t c x : ℕ) : Prop :=
  (8 ≤ t → t+8 ≤ 176 → min t (176-t) < x) ∧
  (17 ≤ t → t < 28 → 28 ≤ x ∧ 3*x + 18 ≤ c) ∧
  (t < 28 → 3*x ≤ c+9) ∧
  (28 ≤ t → 3*x + 18*min t 176 ≤ c + 9*min 16 t)

private instance (t c x : ℕ) : Decidable (point t c x) := by unfold point; infer_instance

private def scan : List ℕ → ℕ → ℕ → Bool
  | [], t, c => decide (176 ≤ t ∧ 18*176 ≤ c)
  | x::l, t, c => decide (point t c x) && scan l (t+1) (c+x)

private theorem certify (l : List ℕ) (t c : ℕ) (h : scan l t c = true) (n : ℕ) :
    point (t+n) (c+mass (read l) n) (read l n) := by
  induction l generalizing t c n with
  | nil =>
    have e : 176 ≤ t ∧ 18*176 ≤ c := of_decide_eq_true h
    rw [read]
    unfold point
    omega
  | cons a l ih =>
    rw [scan, Bool.and_eq_true] at h
    cases n with
    | zero => simpa [mass, read] using (of_decide_eq_true h.1 : point t c a)
    | succ n =>
      have eq (k : ℕ) : mass (read (a::l)) (k+1) = a + mass (read l) k := by
        induction k with
        | zero => simp [mass,read]
        | succ k hk =>
          rw [massSucc, hk, read, massSucc (read l), Nat.add_assoc]
      rw [eq, read, show t+(n+1)=t+1+n by omega, ← Nat.add_assoc]
      exact ih _ _ h.2 n

/- Recover the exact powerset recurrence by splitting on the last index. -/
open Finset

private def count (n t : ℕ) :=
  (((range n).powerset).filter fun s => (∑ j ∈ s, shentu (j+1)) = t).card

private lemma prefix_step (n i : ℕ) : subsetPrefix 3 (n+1) i =
    if i = n+1 then
      if n+1 ≤ 3 then n+1 else
        ((range n).powerset.filter (fun s => (∑ j ∈ s, subsetPrefix 3 n (j+1)) = n+1)).card
    else subsetPrefix 3 n i := rfl

private lemma prev (i n : ℕ) (h : i ≤ n) : subsetPrefix 3 n i = shentu i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hi ih =>
    rw [prefix_step]
    rw [ite_eq_right (by omega)]
    exact ih

private lemma value (n : ℕ) : shentu (n+1) = if n+1 ≤ 3 then n+1 else count n (n+1) := by
  rw [shentu, prefix_step]
  rw [ite_eq_left rfl]
  split
  · rfl
  · unfold count
    congr 1
    apply filter_congr
    intro s hs
    have e : (∑ j ∈ s, subsetPrefix 3 n (j+1)) = ∑ j ∈ s, shentu (j+1) := by
      apply sum_congr rfl
      intro j hj
      exact prev _ _ (mem_range.mp (mem_powerset.mp hs hj))
    exact iff_of_eq (congrArg (fun z => z = n+1) e)

private lemma count_zero : count 0 = read [1] := by
  funext t
  cases t <;> simp [count, read, filter_singleton]

private lemma fresh {s : Finset ℕ} {n : ℕ} (h : s ∈ (range n).powerset) : n ∉ s :=
  fun e => notMem_range_self (mem_powerset.mp h e)

private lemma count_step (n : ℕ) : count (n+1) = addWeight (count n) (shentu (n+1)) := by
  funext t
  unfold addWeight count
  let P := (range n).powerset
  let ok (s : Finset ℕ) := (∑ j ∈ s, shentu (j+1)) = t
  have dis : Disjoint (P.filter ok) ((P.image (insert n)).filter ok) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨u, _, rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact fresh (mem_filter.mp hs).1 (mem_insert_self _ _)
  rw [range_add_one, powerset_insert, filter_union, card_union_of_disjoint dis]
  congr 1
  rw [filter_image]
  rw [card_image_of_injOn]
  · split
    next h =>
      congr 1
      apply filter_congr
      intro s hs
      unfold ok
      rw [sum_insert (fresh hs)]
      omega
    next h =>
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hp,eq⟩ := mem_filter.mp hs
      unfold ok at eq
      rw [sum_insert (fresh hp)] at eq
      omega
  · intro s hs u hu he
    have a := fresh (mem_filter.mp hs).1
    have b := fresh (mem_filter.mp hu).1
    simpa [a,b] using congrArg (fun z : Finset ℕ => z.erase n) he

/- Verify each proposed weight from its preceding row. Also check the lower
bound for indices 8 through 16 and the invariant after all 16 updates. -/
private def checkRows : List ℕ → ℕ → List ℕ → Bool
  | [], j, l => decide (j = 16 ∧ mass (read l) 17 = 194) && scan l 0 0
  | w::rest, j, l =>
    decide ((if j+1 ≤ 3 then j+1 else read l (j+1)) = w ∧ (8 ≤ j+1 → j+1 < w)) &&
    checkRows rest (j+1) (push l w)

private theorem seedSound (ws : List ℕ) (j : ℕ) (l : List ℕ)
    (eq : count j = read l) (pass : checkRows ws j l = true) :
    Good (count 16) 16 176 ∧ ∀ n, j < n → 8 ≤ n → n ≤ 16 → n < shentu n := by
  induction ws generalizing j l with
  | nil =>
    rw [checkRows, Bool.and_eq_true] at pass
    obtain ⟨rfl,h⟩ := (of_decide_eq_true pass.1 : j = 16 ∧ mass (read l) 17 = 194)
    have all (t : ℕ) : point t (mass (read l) t) (read l t) := by
      simpa only [Nat.zero_add] using certify l 0 0 pass.2 t
    rw [eq]
    exact ⟨⟨by decide, by decide, h, fun t => (all t).1, fun t => (all t).2.1,
      fun t => (all t).2.2.1, fun t => (all t).2.2.2⟩, fun n a b c => by omega⟩
  | cons w rest ih =>
    rw [checkRows, Bool.and_eq_true] at pass
    obtain ⟨e,b⟩ := (of_decide_eq_true pass.1 :
      (if j+1 ≤ 3 then j+1 else read l (j+1)) = w ∧ (8 ≤ j+1 → j+1 < w))
    have v : shentu (j+1) = w := by rw [value,eq,e]
    have z : count (j+1) = read (push l w) := by rw [count_step,eq,v,read_push]
    obtain ⟨g,u⟩ := ih _ _ z pass.2
    refine ⟨g, fun n h a c => ?_⟩
    by_cases i : n = j+1
    · subst n
      exact v.symm ▸ b a
    exact u n (by omega) a c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem initial : Good (count 16) 16 176 ∧ ∀ n, 0 < n → 8 ≤ n → n ≤ 16 → n < shentu n :=
  seedSound [1,2,3,1,2,5,6,10,11,11,15,17,19,23,23,27] 0 [1] count_zero (by decide +kernel)

private lemma largeRows (j : ℕ) (hj : 16 ≤ j) : ∃ s, Good (count j) j s := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨176, initial.1⟩
  | succ j hj ih =>
    obtain ⟨s, h⟩ := ih
    refine ⟨s + count j (j+1), ?_⟩
    rw [count_step, value, ite_eq_right (by omega)]
    exact h.step

/-- The unconditional lower bound asked for in OEIS A400093. -/
theorem result : ∀ n : ℕ, 8 ≤ n → n < shentu n := by
  intro n hn
  by_cases h : 17 ≤ n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨s,g⟩ := largeRows j (by omega)
    rw [value, ite_eq_right (by omega)]
    exact g.next.1
  exact initial.2 n (by omega) hn (by omega)

end D5.S3.Combinatorics.SubsetSums.ShentuCounts
