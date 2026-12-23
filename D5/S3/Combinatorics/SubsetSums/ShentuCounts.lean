/- GID: D5/S3/Combinatorics/SubsetSums/ShentuCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubsetSums/ShentuCounts
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Real,mathlib/module/Mathlib.Analysis.SpecificLimits.Basic,mathlib/module/Mathlib.Data.Finset.Powerset,mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/SubsetSums/ShentuCounts.result; instance=D5/S3/Combinatorics/SubsetSums/ShentuCounts.initial
   digest: Shentu’s subset counts exceed their indices from eight and grow faster than every positive power, with successive ratios at most 2455/2342 from 78. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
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

private def weightSum (j : ℕ) := ∑ i ∈ range j, shentu (i+1)

private def fits : List ℕ → ℕ → Prop
  | [], s => s = 176
  | w::ws,s => w ≤ s+1 ∧ fits ws (s+w)

private lemma seedBounds (ws : List ℕ) (j : ℕ) (l : List ℕ)
    (eq : count j = read l) (pass : checkRows ws j l = true)
    (ok : fits ws (weightSum j)) :
    weightSum 16 = 176 ∧ ∀ i, j ≤ i → i < 16 → shentu (i+1) ≤ weightSum i + 1 := by
  induction ws generalizing j l with
  | nil =>
    rw [checkRows, Bool.and_eq_true] at pass
    obtain ⟨rfl,_⟩ := (of_decide_eq_true pass.1 : j = 16 ∧ mass (read l) 17 = 194)
    exact ⟨ok,fun i a b => by omega⟩
  | cons w ws ih =>
    rw [checkRows, Bool.and_eq_true] at pass
    obtain ⟨e,_⟩ := (of_decide_eq_true pass.1 :
      (if j+1 ≤ 3 then j+1 else read l (j+1)) = w ∧ (8 ≤ j+1 → j+1 < w))
    have v : shentu (j+1) = w := by rw [value,eq,e]
    have z : count (j+1) = read (push l w) := by rw [count_step,eq,v,read_push]
    rw [fits] at ok
    obtain ⟨s,h⟩ := ih _ _ z pass.2 (by rw [weightSum,sum_range_succ,v];exact ok.2)
    refine ⟨s,fun i a b => ?_⟩
    rcases a.eq_or_lt with rfl|lt
    · exact v.trans_le ok.1
    exact h i lt b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma seedControl : weightSum 16 = 176 ∧
    ∀ i, 0 ≤ i → i < 16 → shentu (i+1) ≤ weightSum i + 1 :=
  seedBounds [1,2,3,1,2,5,6,10,11,11,15,17,19,23,23,27] 0 [1] count_zero
    (by decide +kernel) (by norm_num [weightSum,fits])

/- The balance equation uniquely determines the mass parameter of each good row. -/
private lemma identifies (j : ℕ) (hj : 16 ≤ j) :
    ∀ s, Good (count j) j s → s = weightSum j := by
  induction j,hj using Nat.le_induction with
  | base =>
    intro s g
    rw [seedControl.1]
    exact Nat.add_right_cancel (g.balance.symm.trans initial.1.balance)
  | succ j hj ih =>
    intro s g
    obtain ⟨t,f⟩ := largeRows j hj
    have eq := g.balance
    rw [count_step,value,ite_eq_right (by omega)] at eq
    rw [weightSum,sum_range_succ,value,ite_eq_right (by omega)]
    exact (Nat.add_right_cancel (eq.symm.trans f.step.balance)).trans
      (congrArg (fun a => a + count j (j+1)) (ih t f))

/-- Each position fits the preceding interval of subset sums. From the
sixteenth prefix onward the next position uses at most a third of its weight. -/
private theorem prefixBounds (j : ℕ) :
    let S := ∑ i ∈ range j, shentu (i+1)
    shentu (j+1) ≤ S+1 ∧ (16 ≤ j → 3*shentu (j+1) ≤ S ∧ 4*(j+1) ≤ S) := by
  change shentu (j+1) ≤ weightSum j + 1 ∧ (16 ≤ j →
    3*shentu (j+1) ≤ weightSum j ∧ 4*(j+1) ≤ weightSum j)
  by_cases hj : 16 ≤ j
  · obtain ⟨s,g⟩ := largeRows j hj
    rw [← identifies j hj s g,value,ite_eq_right (by omega)]
    have a := g.next.2.2
    exact ⟨by omega, fun _ => ⟨a,g.enough⟩⟩
  exact ⟨seedControl.2 j (by omega) (by omega), fun h => False.elim (hj h)⟩

section Growth

variable (w : ℕ → ℕ)

private def total (s : Finset ℕ) := ∑ i ∈ s, w i
private def Full (s : Finset ℕ) : Prop :=
  ∀ t ≤ total w s, ∃ r ⊆ s, total w r = t
private lemma extend {s : Finset ℕ} (h : Full w s) {i : ℕ} (hi : i ∉ s)
    (hw : w i ≤ total w s + 1) : Full w (insert i s) := by
  intro t ht
  rw [total, sum_insert hi] at ht
  by_cases H : t ≤ total w s
  · obtain ⟨r,hr,e⟩ := h t H
    exact ⟨r,hr.trans (subset_insert _ _),e⟩
  unfold total at H
  obtain ⟨r,hr,e⟩ := h (t-w i) (by unfold total; omega)
  refine ⟨insert i r,insert_subset_insert i hr,?_⟩
  unfold total at *
  rw [sum_insert (show i ∉ r from fun a => hi (hr a))]
  omega

private structure Split (j k : ℕ) (s f : Finset ℕ) : Prop where
  kept : s ⊆ range j
  free : f ⊆ range j
  dis : Disjoint s f
  many : f.card = k
  rich : Full w s
  heavy : total w (range j) ≤ 2 * total w s

/- Retain the heavier of two positions and leave the other free. Even if
the second is heavier it has weight at most 4/9 of the prior total, so
it fits the interval covered by the retained positions. -/
private lemma addPair {j k : ℕ} {s f : Finset ℕ} (h : Split w j k s f)
    (a : 3 * w j ≤ total w (range j)) (b : 3 * w (j+1) ≤ total w (range (j+1))) :
    ∃ s' f', Split w (j+2) (k+1) s' f' := by
  have E : total w (range (j+1)) = total w (range j) + w j := sum_range_succ w j
  have E' : total w (range (j+2)) = total w (range (j+1)) + w (j+1) :=
    sum_range_succ w (j+1)
  have H := h.heavy
  suffices ∀ x y, j ≤ x → x < j+2 → j ≤ y → y < j+2 → x ≠ y →
      w x ≤ total w s + 1 → w j + w (j+1) ≤ 2*w x →
      Split w (j+2) (k+1) (insert x s) (insert y f) by
    rcases le_total (w j) (w (j+1)) with r|r
    · exact ⟨_,_,this (j+1) j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · exact ⟨_,_,this j (j+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  intro x y hx hx' hy hy' hne hw h2
  have xs : x ∉ s := fun a => (Nat.not_lt_of_ge hx) (mem_range.mp (h.kept a))
  have yf : y ∉ f := fun a => (Nat.not_lt_of_ge hy) (mem_range.mp (h.free a))
  have r : range j ⊆ range (j+2) := range_mono (by omega)
  refine ⟨insert_subset (mem_range.mpr hx') (h.kept.trans r),
    insert_subset (mem_range.mpr hy') (h.free.trans r), ?_, by rw [card_insert_of_notMem yf,h.many],
    extend w h.rich xs hw, ?_⟩
  · apply disjoint_left.mpr
    intro z hz gz
    rcases mem_insert.mp hz with rfl|u <;> rcases mem_insert.mp gz with eq|v
    · exact hne eq
    · have := mem_range.mp (h.free v); omega
    · have := mem_range.mp (h.kept u); omega
    · exact disjoint_left.mp h.dis u v
  · rw [show total w (insert x s) = w x + total w s from sum_insert xs]
    omega

private lemma grow {j k : ℕ} {s f : Finset ℕ} (h : Split w j k s f)
    (a : 3*w j ≤ total w (range j)) : Split w (j+1) k (insert j s) f := by
  have H := h.heavy
  have xs : j ∉ s := fun u => notMem_range_self (h.kept u)
  have yf : j ∉ f := fun u => notMem_range_self (h.free u)
  refine ⟨by rw [range_add_one];exact insert_subset_insert j h.kept,
    h.free.trans (range_mono (by omega)),?_,h.many,extend w h.rich xs (by omega),?_⟩
  · exact disjoint_insert_left.mpr ⟨yf,h.dis⟩
  · rw [show total w (insert j s) = w j + total w s from sum_insert xs,
        show total w (range (j+1)) = total w (range j) + w j from sum_range_succ w j]
    omega

/- Restriction to the free positions maps the family of exact sums onto
their powerset. The complementary positions supply the missing weight. -/
private lemma choices {j k n : ℕ} {s f : Finset ℕ} (h : Split w j k s f)
    (a : total w f ≤ n) (b : n ≤ total w s) :
    2^k ≤ ((range j).powerset.filter fun u => total w u = n).card := by
  let A := (range j).powerset.filter fun u => total w u = n
  have H : f.powerset ⊆ A.image (fun u => u ∩ f) := by
    intro v hv
    have vsub := mem_powerset.mp hv
    have vn : total w v ≤ n := le_trans (sum_le_sum_of_subset vsub) a
    obtain ⟨r,rs,er⟩ := h.rich (n-total w v) (by omega)
    refine mem_image.mpr ⟨r ∪ v,mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset (rs.trans h.kept) (vsub.trans h.free)),?_⟩,?_⟩
    · unfold total at *
      rw [sum_union ((h.dis.mono_left rs).mono_right vsub),er]
      omega
    · ext i
      simp only [mem_inter,mem_union]
      exact ⟨fun e => e.1.elim (fun u => False.elim (disjoint_left.mp h.dis (rs u) e.2)) id,
        fun u => ⟨Or.inr u,vsub u⟩⟩
  have e := (card_le_card H).trans card_image_le
  rw [card_powerset,h.many] at e
  exact e

private lemma lower (init : Full w (range 16))
    (bound : ∀ j ≥ 16, 3*w j ≤ total w (range j))
    (k j : ℕ) (m : 16+2*k ≤ j) (small : total w (range (16+2*k)) ≤ j+1)
    (big : 2*(j+1) ≤ total w (range j)) :
    2^k ≤ ((range j).powerset.filter fun u => total w u = j+1).card := by
  have pairs (l : ℕ) : ∃ s f, Split w (16+2*l) l s f := by
    induction l with
    | zero => exact ⟨range 16,∅,subset_rfl,empty_subset _,disjoint_empty_right _,
        card_empty,init,by simp; omega⟩
    | succ l ih =>
      obtain ⟨s,f,h⟩ := ih
      rw [show 16+2*(l+1) = 16+2*l+2 by omega]
      exact addPair w h (bound _ (by omega)) (bound _ (by omega))
  obtain ⟨s,f,h⟩ := pairs k
  have T : ∃ u, Split w j k u f := by
    clear big small
    induction j,m using Nat.le_induction with
    | base => exact ⟨s,h⟩
    | succ j hj ih =>
      obtain ⟨u,hu⟩ := ih
      exact ⟨_,grow w hu (bound _ (by omega))⟩
  obtain ⟨u,hu⟩ := T
  exact choices w hu ((sum_le_sum_of_subset h.free).trans small) (by have := hu.heavy;omega)

private def coeff (i : ℕ) := ((range i).powerset.filter fun s => total w s = i+1).card

private lemma indicator (M a : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ i ∈ range M, if i < a then x else 0) ≤ a*x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hx
  exact_mod_cast (card_le_card (show (range M).filter (· < a) ⊆ range a from
    fun i h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range _)

private lemma productBound (h : ∀ i ≥ 7, i ≤ w i) (M : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    (∑ s ∈ (range M).powerset, z ^ total w s) ≤ Real.exp (7+1/(1-z)) := by
  simp only [total, ← prod_pow_eq_pow_sum, ← prod_one_add]
  apply (Real.prod_one_add_le_exp_sum _ (fun i => pow_nonneg hz.le (w i))).trans
  apply Real.exp_le_exp.mpr
  have q : (∑ i ∈ range M, z^i) ≤ 1/(1-z) := by
    apply (le_div_iff₀ (by linarith : 0 < 1-z)).mpr
    linarith [geom_sum_mul z M, pow_nonneg hz.le M]
  have a := indicator M 7 1 (by norm_num)
  rw [mul_one,Nat.cast_ofNat] at a
  apply le_trans _ (add_le_add a q)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · exact (pow_le_one₀ hz.le hz'.le).trans (le_add_of_nonneg_right (pow_nonneg hz.le i))
  · rw [zero_add]
    exact pow_le_pow_of_le_one hz.le hz'.le (h _ (by omega))

/- Charge each weight after the three seeds to a different coefficient
of the final product. Group by sum minus one. The empty subset can only
increase the first fiber. -/
private lemma upper (h : ∀ i ≥ 7, i ≤ w i)
    (rec : ∀ i, w i = if i+1 ≤ 3 then i+1 else coeff w i)
    (M : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    (total w (range M) : ℝ)*z^M ≤ 9 + Real.exp (7+1/(1-z)) := by
  let F (i : ℕ) := ∑ s ∈ (range M).powerset with total w s - 1 = i, z ^ total w s
  have hf : (∑ i ∈ range M, F i) ≤ Real.exp (7+1/(1-z)) :=
    le_trans (sum_fiberwise_le_sum_of_sum_fiber_nonneg
      (g := fun s => total w s - 1) (f := fun s => z ^ total w s)
      (fun _ _ => sum_nonneg (fun _ _ => by positivity))) (productBound w h M hz hz')
  have a := indicator M 3 3 (by norm_num)
  norm_num at a
  apply le_trans _ (add_le_add a hf)
  unfold total
  rw [Nat.cast_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have im := mem_range.mp hi
  rw [rec]
  split
  · rw [ite_eq_left (show i < 3 by omega)]
    have hn : 0 ≤ F i := sum_nonneg (fun _ _ => by positivity)
    exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hz.le hz'.le) |>.trans (by exact_mod_cast (show i+1 ≤ 3 by omega))) hn
  · rw [ite_eq_right (show ¬i < 3 by omega),zero_add,coeff,← nsmul_eq_mul,← sum_const]
    apply le_trans (b := ∑ s ∈ (range i).powerset with total w s = i+1, z ^ total w s)
    · apply sum_le_sum
      intro s hs
      exact pow_le_pow_of_le_one hz.le hz'.le (by rw [(mem_filter.mp hs).2];omega)
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro s hs
      obtain ⟨u,e⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp u).trans
        (range_mono im.le)),by omega⟩

/- Choose z close enough to one that each successive dyadic scale
outgrows the cost of adding 2D more positions. -/
private lemma cutoff (h : ∀ i ≥ 7, i ≤ w i)
    (rec : ∀ i, w i = if i+1 ≤ 3 then i+1 else coeff w i)
    (D : ℕ) (hd : 0 < D) :
    ∃ K : ℕ, ∀ k ≥ K, total w (range (16+2*(D*(k+1)))) ≤ 2^k := by
  obtain ⟨z,hz,hlo,hhi⟩ := exists_pow_btwn (show 2*D ≠ 0 by omega)
    (show (1:ℝ)/2 < 1 by norm_num) zero_lt_one
  have hz' : z < 1 := lt_of_not_ge fun hz1 => hhi.not_ge (one_le_pow₀ hz1)
  let L := 9 + Real.exp (7+1/(1-z))
  have hp : 0 < z^16*z^(2*D) := by positivity
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (L/(z^16*z^(2*D)))
    (show 1 < 2*z^(2*D) by linarith)
  refine ⟨K,fun k hk => ?_⟩
  let M := 16+2*(D*(k+1))
  have H : L < (2:ℝ)^k*z^M := by
    have e := (div_lt_iff₀ hp).mp (hK.trans_le
      (pow_le_pow_right₀ (show 1 ≤ 2*z^(2*D) by linarith) hk))
    apply e.trans_eq
    unfold M
    rw [← mul_assoc 2 D, pow_add, pow_mul z (2*D), pow_succ, mul_pow]
    ring
  have R : (total w (range M) : ℝ) < 2^k :=
    lt_of_mul_lt_mul_right ((upper w h rec M hz hz').trans_lt H) (by positivity)
  exact_mod_cast R.le

/- For n between two consecutive powers of two, the free choices
outnumber n raised to any fixed power, with one extra power to absorb B. -/
private lemma conclusion (h : ∀ i ≥ 7, i ≤ w i)
    (rec : ∀ i, w i = if i+1 ≤ 3 then i+1 else coeff w i)
    (init : Full w (range 16))
    (bound : ∀ j ≥ 16, 3*w j ≤ total w (range j))
    (big : ∀ j ≥ 16, 4*(j+1) ≤ total w (range j))
    (d : ℝ) (hd : 0 < d) (B : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ j : ℕ, N ≤ j+1 → B * (↑(j+1 : ℕ) : ℝ)^d < w j := by
  obtain ⟨D,hD⟩ := exists_nat_gt (d+1)
  have dp : 0 < D := by exact_mod_cast (show (0:ℝ) < D by linarith)
  obtain ⟨K,hK⟩ := cutoff w h rec D dp
  obtain ⟨T,hT⟩ := exists_nat_gt B
  refine ⟨max (17+T) (2^K),le_trans (by omega : 1 ≤ 17+T) (le_max_left _ _),fun j hj => ?_⟩
  rw [max_le_iff] at hj
  obtain ⟨k,hk,hl⟩ := exists_nat_pow_near (show 1 ≤ j+1 by omega) (show 1 < (2:ℕ) by decide)
  have kk : K ≤ k := by
    by_contra! hk'
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k+1 ≤ K by omega)
    omega
  have sm := (hK k kk).trans hk
  have b := big (16+2*(D*(k+1))) (by omega)
  have g := big j (by omega)
  have lw : 2^(D*(k+1)) ≤ w j := by
    rw [rec,ite_eq_right (by omega)]
    exact lower w init bound _ j (by omega) sm (by omega)
  have np : (1:ℝ) ≤ ↑(j+1 : ℕ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
  have bn : B < (↑(j+1 : ℕ) : ℝ) :=
    hT.trans_le (by exact_mod_cast (show T ≤ j+1 by omega))
  calc
    _ < (↑(j+1 : ℕ) : ℝ) * (↑(j+1 : ℕ) : ℝ)^d :=
      mul_lt_mul_of_pos_right bn (Real.rpow_pos_of_pos (by linarith) d)
    _ = (↑(j+1 : ℕ) : ℝ)^(d+1) := by rw [Real.rpow_add_one (by linarith),mul_comm]
    _ ≤ (↑(j+1 : ℕ) : ℝ)^(D:ℝ) := Real.rpow_le_rpow_of_exponent_le np hD.le
    _ ≤ (w j : ℝ) := by
      rw [Real.rpow_natCast]
      have z := Nat.pow_le_pow_left hl.le D
      rw [← pow_mul,mul_comm (k+1)] at z
      exact_mod_cast z.trans lw

private def wt (i : ℕ) := shentu (i+1)

private lemma full (j : ℕ) : Full wt (range j) := by
  induction j with
  | zero =>
    intro t ht
    simp [total] at ht
    exact ⟨∅,empty_subset _, by simp [total,ht]⟩
  | succ j ih =>
    rw [range_add_one]
    exact extend wt ih notMem_range_self (prefixBounds j).1

/-- The ratio of Shentu’s sequence to each fixed positive power tends to infinity. -/
theorem superpolynomial : ∀ d : ℝ, 0 < d → ∀ B : ℝ, ∃ N : ℕ, 1 ≤ N ∧
    ∀ n : ℕ, N ≤ n → B * (n : ℝ) ^ d < (shentu n : ℝ) := by
  intro d hd B
  have h (i : ℕ) (hi : 7 ≤ i) : i ≤ wt i :=
    le_trans (Nat.le_succ i) (result (i+1) (by omega)).le
  have recurrence (i : ℕ) : wt i = if i+1 ≤ 3 then i+1 else coeff wt i := value i
  obtain ⟨N,hn,p⟩ := conclusion wt h recurrence (full 16)
    (fun j hj => ((prefixBounds j).2 hj).1) (fun j hj => ((prefixBounds j).2 hj).2) d hd B
  refine ⟨N,hn,fun n hN => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact p j hN

end Growth

/- The rational factor 2455/2342 has eighth power less than 3/2. Multiplying
the difference inequality by 2342 lets us track integer margins. We extend the
coefficient row by zero to the left of degree zero. -/
private def delta (f : ℕ → ℕ) (t : ℕ) : ℤ :=
  2455 * (if t = 0 then 0 else (f (t-1) : ℤ)) - 2342 * (f t : ℤ)

private lemma delta_step (f : ℕ → ℕ) (w t : ℕ) (hw : 0 < w) :
    delta (addWeight f w) t =
    delta f t + if w ≤ t then delta f (t-w) else 0 := by
  unfold delta addWeight
  rw [show t-1-w = t-w-1 by omega]
  split_ifs <;> omega

/- Negative differences can occur below degree 79. The worst deficit is
28583. In the interior, measure the distance to the nearer end of the
difference row, then subtract j + 88 to pay for shifting this deficit. -/
private structure Ratio (f : ℕ → ℕ) (j s : ℕ) : Prop where
  large : 30 ≤ j
  support : 1117 ≤ s
  bulk : ∀ t, j+1 ≤ t → t+(j+1) ≤ s → min t (s-t) + 88 ≤ f t
  floor : ∀ t, -28583 ≤ delta f t
  pos : ∀ t, 79 ≤ t → 0 ≤ delta f t
  margin : ∀ t, 79 ≤ t →
    28583 * (min t (s+1-t) : ℕ) ≤ delta f t + 28583 * ((j:ℤ)+88)

private lemma ratio_middle {f j s w} (h : Ratio f j s) (hw : j+89 ≤ w)
    (hs : 3*w+9*j ≤ s) (t : ℕ) (a : j+1+1 ≤ t) (b : t+(j+1+1) ≤ s+w) :
    min t (s+w-t) + 88 ≤ addWeight f w t := by
  have := h.large
  unfold addWeight
  by_cases l : 2*t ≤ s
  · have := h.bulk t (by omega) (by omega)
    omega
  rw [ite_eq_left (by omega)]
  have d := h.bulk (t-w) (by omega) (by omega)
  by_cases r : s ≤ 2*(t-w)
  · omega
  have := h.bulk t (by omega) (by omega)
  omega

/- In the crossing region the two distances add to s + 1 - w.
The new distance is at most (s + 1 + w)/2. Their excess covers the
extra allowance because 3w + 9j ≤ s. -/
private lemma ratio_gap {f j s w} (h : Ratio f j s) (hw : j+89 ≤ w)
    (hs : 3*w+9*j ≤ s) (t : ℕ) (a : 79 ≤ t) :
    0 ≤ delta (addWeight f w) t ∧
    28583 * (min t (s+w+1-t) : ℕ) ≤ delta (addWeight f w) t + 28583 * ((j:ℤ)+1+88) := by
  have H := h.large
  have P := h.pos t a
  have Q := h.margin t a
  rw [delta_step f w t (by omega)]
  split
  next ht =>
    by_cases e : t-w < 79
    · have := h.floor (t-w)
      omega
    have U := h.pos (t-w) (by omega)
    have V := h.margin (t-w) (by omega)
    by_cases l : 2*t ≤ s+1
    · omega
    by_cases r : s+1 ≤ 2*(t-w)
    · omega
    omega
  next ht => omega

private lemma Ratio.step {f j s} (h : Ratio f j s) (g : Good f j s) :
    Ratio (addWeight f (f (j+1))) (j+1) (s+f (j+1)) := by
  have a := h.large
  have b := h.support
  have c := g.enough
  have hw : j+89 ≤ f (j+1) := by
    have := h.bulk (j+1) le_rfl (by omega)
    omega
  have hs : 3*f (j+1)+9*j ≤ s := by
    have H := g.gap (j+1) (by omega)
    rw [g.balance] at H
    omega
  refine ⟨by omega,by omega,ratio_middle h hw hs,?_,fun t ht => (ratio_gap h hw hs t ht).1,?_⟩
  · intro t
    by_cases ht : 79 ≤ t
    · exact le_trans (by decide : (-28583:ℤ) ≤ 0) (ratio_gap h hw hs t ht).1
    rw [delta_step _ _ _ (by omega),ite_eq_right (by omega),add_zero]
    exact h.floor t
  · intro t ht
    have := (ratio_gap h hw hs t ht).2
    omega

/- Scan the initial row from left to right, keeping the previous coefficient
y. The last test is the margin inequality after moving all negative terms
to the other side. At j = 30 the allowance is 118. -/
private def valid (t y x : ℕ) : Prop :=
  (31 ≤ t → t+31 ≤ 1117 → min t (1117-t) + 88 ≤ x) ∧
  2342*x ≤ 2455*y+28583 ∧
  (79 ≤ t → 2342*x ≤ 2455*y) ∧
  (79 ≤ t → 2342*x + 28583 * min t (1118-t) ≤ 2455*y + 28583*118)

private instance (t y x : ℕ) : Decidable (valid t y x) := by unfold valid; infer_instance

private def auditRow : List ℕ → ℕ → ℕ → Bool
  | [], t, _ => decide (1118 ≤ t)
  | x::l,t,y => decide (valid t y x) && auditRow l (t+1) x

private lemma audit_sound (l : List ℕ) (t y : ℕ) (h : auditRow l t y = true) (n : ℕ) :
    valid (t+n) (if n = 0 then y else read l (n-1)) (read l n) := by
  induction l generalizing n t y with
  | nil =>
    have e : 1118 ≤ t := of_decide_eq_true h
    simp only [read]
    unfold valid
    omega
  | cons x l ih =>
    rw [auditRow,Bool.and_eq_true] at h
    cases n with
    | zero => simpa [read] using (of_decide_eq_true h.1 : valid t y x)
    | succ n =>
      rw [show t+(n+1)=t+1+n by omega]
      have r := ih _ _ h.2 n
      cases n <;> simpa [read] using r

private def verifyRatio : List ℕ → ℕ → List ℕ → Bool
  | [], j, l => decide (j = 30 ∧ mass (read l) 31 = 1135 ∧ read l 82 = 2342 ∧ read l 83 = 2455) && auditRow l 0 0
  | w::ws, j, l =>
    decide ((if j+1 ≤ 3 then j+1 else read l (j+1)) = w) &&
    verifyRatio ws (j+1) (push l w)

private lemma verifyRatio_sound (ws : List ℕ) (j : ℕ) (l : List ℕ)
    (eq : count j = read l) (pass : verifyRatio ws j l = true) :
    Ratio (count 30) 30 1117 ∧ mass (count 30) 31 = 1135 ∧
      count 30 82 = 2342 ∧ count 30 83 = 2455 := by
  induction ws generalizing j l with
  | nil =>
    rw [verifyRatio,Bool.and_eq_true] at pass
    obtain ⟨rfl,c⟩ := (of_decide_eq_true pass.1 : j = 30 ∧ mass (read l) 31 = 1135 ∧ read l 82 = 2342 ∧ read l 83 = 2455)
    rw [eq]
    have H (t : ℕ) : valid t (if t=0 then 0 else read l (t-1)) (read l t) := by
      simpa only [Nat.zero_add] using audit_sound l 0 0 pass.2 t
    refine ⟨⟨by decide,by decide,fun t => (H t).1,?_,?_,?_⟩,c⟩
    · intro t
      have := (H t).2.1
      unfold delta
      split_ifs at * <;> omega
    · intro t ht
      have := (H t).2.2.1 ht
      unfold delta
      split_ifs at * <;> omega
    · intro t ht
      have := (H t).2.2.2 ht
      unfold delta
      split_ifs at * <;> omega
  | cons w ws ih =>
    rw [verifyRatio,Bool.and_eq_true] at pass
    have e : (if j+1 ≤ 3 then j+1 else read l (j+1)) = w := of_decide_eq_true pass.1
    have v : shentu (j+1) = w := by rw [value,eq,e]
    have z : count (j+1) = read (push l w) := by rw [count_step,eq,v,read_push]
    exact ih _ _ z pass.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma ratioSeed : Ratio (count 30) 30 1117 ∧ mass (count 30) 31 = 1135 ∧
      count 30 82 = 2342 ∧ count 30 83 = 2455 :=
  verifyRatio_sound [1,2,3,1,2,5,6,10,11,11,15,17,19,23,23,27,33,36,42,46,49,56,61,66,72,78,86,96,106,114]
    0 [1] count_zero (by decide +kernel)

private lemma allRatio (j : ℕ) (hj : 30 ≤ j) : ∃ s, Good (count j) j s ∧ Ratio (count j) j s := by
  induction j,hj using Nat.le_induction with
  | base =>
    obtain ⟨s,g⟩ := largeRows 30 (by decide)
    have b := g.balance
    have c := ratioSeed.2.1
    change mass (count 30) 31 = s+18 at b
    rw [c] at b
    have : s = 1117 := by omega
    subst s
    exact ⟨1117,g,ratioSeed.1⟩
  | succ j hj ih =>
    obtain ⟨s,g,h⟩ := ih
    refine ⟨s + count j (j+1), ?_⟩
    rw [count_step,value,ite_eq_right (by omega)]
    exact ⟨g.step,h.step g⟩

private lemma bound (k : ℕ) (hk : 78 ≤ k) : 2342 * shentu (k+1) ≤ 2455 * shentu k := by
  obtain ⟨s,_,h⟩ := allRatio k (by omega)
  have e := h.pos (k+1) (by omega)
  have eq : count k k = shentu k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have r := result (j+1) (by omega)
    rw [count_step,addWeight,ite_eq_right (by omega),add_zero]
    exact (by rw [value,ite_eq_right (by omega)])
  rw [delta,ite_eq_right (by omega),Nat.add_sub_cancel,eq] at e
  rw [value,ite_eq_right (by omega)]
  omega

private lemma atSmall (n : ℕ) (a : 31 ≤ n) (b : n ≤ 83) :
    shentu n = count 30 n := by
  have fixed (j : ℕ) (hj : 30 ≤ j) : count j n = count 30 n := by
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      obtain ⟨s,g,h⟩ := allRatio j hj
      have e := g.enough
      have z := h.bulk (j+1) le_rfl (by omega)
      rw [count_step,value,ite_eq_right (by omega),addWeight,ite_eq_right (by omega),add_zero,ih]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [value,ite_eq_right (by omega),fixed j (by omega)]

/-- The optimal ratio bound from index 78 is attained at index 82. -/
theorem sharpBound :
    (∀ k : ℕ, 78 ≤ k → 2342 * shentu (k+1) ≤ 2455 * shentu k) ∧
    shentu 82 = 2342 ∧ shentu 83 = 2455 :=
  ⟨bound, (atSmall 82 (by decide) (by decide)).trans ratioSeed.2.2.1,
    (atSmall 83 (by decide) (by decide)).trans ratioSeed.2.2.2⟩

private lemma eighth (x y : ℕ) (h : 2342*x ≤ 2455*y) : 2*x^8 ≤ 3*y^8 := by
  have e := Nat.pow_le_pow_left h 8
  rw [Nat.mul_pow,Nat.mul_pow] at e
  have z := Nat.mul_le_mul_right (y^8) (by decide : 2*2455^8 ≤ 3*2342^8)
  omega

/-- Shentu’s proposed bound on successive terms, written without radicals. -/
theorem ratioResult : ∀ k : ℕ, 78 ≤ k → 2 * shentu (k + 1) ^ 8 ≤ 3 * shentu k ^ 8 :=
  fun k hk => eighth _ _ (sharpBound.1 k hk)

end D5.S3.Combinatorics.SubsetSums.ShentuCounts
