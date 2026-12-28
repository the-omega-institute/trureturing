/- GID: D5/S0/Computability/ExactCheckCapacity
   generality: I
   mirror-B: D5/B/S0/Computability/ExactCheckCapacity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three fixed half-duplex data rounds with exact checks have sharp capacity ten. -/

import D5.S0.Computability.ExactCheckProtocol
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Three-round capacity with adversarial silence

For the model of Research 473 a common initial pattern allows projection
to the shorter block. Eleven labels would force a full five-element fibre.
Relabel that fibre and test only pairs of outside rows whose tails cease
to be compatible. A bad pair leaves at most three other outside rows.
The two noiseless rounds for exchanging check bits follow the data rounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.ExactCheckCapacity

open D5.S0.Computability.ExactCheckProtocol

private theorem compatible_symm {d : ℕ} {u v : Row d} (h : Compatible u v) : Compatible v u :=
  ⟨h.2.1, h.1, h.2.2.elim Or.inr Or.inl⟩

/-- The first four symbols describe two senders. Every other symbol
is an oriented send/listen pair with matching bits. -/
private def inPattern (p : Fin 5) (x : Fin 8) : Bool :=
  if p.val = 0 then decide (x.val < 4)
  else
    let i := p.val - 1
    decide (x.val = i ∨ x.val = 4 + i / 2 ∨ x.val = 6 + i % 2)

private theorem twice :
    ∀ x : Fin 8, (∑ p : Fin 5, if inPattern p x then (1 : ℕ) else 0) = 2 := by
  intro x
  fin_cases x <;> decide +kernel

private theorem no_mismatch :
    ∀ (p : Fin 5) (a b : Fin 8), inPattern p a = true → inPattern p b = true →
      mismatch a b = false := by
  decide +kernel

private abbrev tailRow {d : ℕ} (u : Row (d + 1)) : Row d := fun i => u i.succ

private theorem tail_mismatch {d : ℕ} {u v : Row (d + 1)}
    (first : mismatch (u 0) (v 0) = false) (h : Mismatch u v) :
    Mismatch (tailRow u) (tailRow v) := by
  obtain ⟨i, hi⟩ := h
  cases i using Fin.cases with
  | zero => simp [first] at hi
  | succ j => exact ⟨j, hi⟩

private theorem lift_silence {d : ℕ} {u v : Row (d + 1)}
    (h : Silent (tailRow u) (tailRow v)) : Silent u v := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.succ, hi⟩

private theorem compatible_tail {d : ℕ} {u v : Row (d + 1)} {p : Fin 5}
    (hu : inPattern p (u 0) = true) (hv : inPattern p (v 0) = true)
    (h : Compatible u v) : Compatible (tailRow u) (tailRow v) := by
  have a := tail_mismatch (u := u) (v := v) (no_mismatch p _ _ hu hv)
  have b := tail_mismatch (u := v) (v := u) (no_mismatch p _ _ hv hu)
  exact ⟨fun t => a (h.1 (lift_silence t)), fun t => b (h.2.1 (lift_silence t)),
    h.2.2.imp a b⟩

private def GoodRows {d : ℕ} (s : Finset (Row d)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Compatible u v

private def part {d : ℕ} (s : Finset (Row (d + 1))) (p : Fin 5) : Finset (Row (d + 1)) :=
  s.filter fun u => inPattern p (u 0) = true

/-- A map preserving pairwise compatibility on distinct rows preserves cardinality. -/
private theorem compatible_image {d k : ℕ} {s : Finset (Row d)} (f : Row d → Row k)
    (proj : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Compatible (f u) (f v)) :
    GoodRows (s.image f) ∧ (s.image f).card = s.card := by
  constructor
  · intro x hx y hy ne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact proj u hu v hv (fun e => ne (congrArg f e))
  · apply Finset.card_image_iff.mpr
    intro u hu v hv e
    by_contra ne
    exact compatible_ne (proj u hu v hv ne) e

private theorem project_part {d : ℕ} {s : Finset (Row (d + 1))}
    (h : GoodRows s) (p : Fin 5) :
    GoodRows ((part s p).image tailRow) ∧
      ((part s p).image tailRow).card = (part s p).card := by
  have proj : ∀ u ∈ part s p, ∀ v ∈ part s p, u ≠ v →
      Compatible (tailRow u) (tailRow v) := by
    intro u hu v hv ne
    obtain ⟨hu',hu''⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv',hv''⟩ := Finset.mem_filter.mp hv
    exact compatible_tail hu'' hv'' (h u hu' v hv' ne)
  exact compatible_image tailRow proj

private theorem double_count {d : ℕ} (s : Finset (Row (d + 1))) :
    (∑ p : Fin 5, (part s p).card) = s.card * 2 := by
  calc
    _ = ∑ p : Fin 5, ∑ u ∈ s, if inPattern p (u 0) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [part, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ _ ∈ s, (2 : ℕ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => twice (u 0)
    _ = _ := by simp

/-- At length zero all rows coincide. -/
private theorem empty_bound (s : Finset (Row 0)) : s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u _ v _
  exact funext fun i => Fin.elim0 i

private theorem step_bound {d k : ℕ}
    (b : ∀ t : Finset (Row d), GoodRows t → t.card ≤ k)
    (s : Finset (Row (d + 1))) (h : GoodRows s) : s.card * 2 ≤ 5 * k := by
  rw [← double_count]
  calc
    _ ≤ ∑ _ : Fin 5, k := by
      apply Finset.sum_le_sum
      intro p _
      obtain ⟨ht, e⟩ := project_part h p
      rw [← e]
      exact b _ ht
    _ = 5 * k := by simp

private theorem one_bound (s : Finset (Row 1)) (h : GoodRows s) : s.card ≤ 2 := by
  have h' := step_bound (d := 0) (k := 1) (fun t _ => empty_bound t) s h
  omega

private theorem two_bound (s : Finset (Row 2)) (h : GoodRows s) : s.card ≤ 5 := by
  have h' := step_bound one_bound s h
  omega

private theorem full_first_pattern {s : Finset (Row 3)} (h : GoodRows s)
    (hs : 11 ≤ s.card) : ∃ p : Fin 5, p ≠ 0 ∧ (part s p).card = 5 := by
  have cap (p : Fin 5) : (part s p).card ≤ 5 := by
    obtain ⟨ht, e⟩ := project_part h p
    rw [← e]
    exact two_bound _ ht
  by_contra hn
  have small (p : Fin 5) (hp : p ≠ 0) : (part s p).card ≤ 4 := by
    have hi := cap p
    have hne : (part s p).card ≠ 5 := fun e => hn ⟨p,hp,e⟩
    omega
  have remaining : (∑ j : Fin 4, (part s j.succ).card) ≤ 4 * 4 := by
    calc
      _ ≤ ∑ _ : Fin 4, (4 : ℕ) := Finset.sum_le_sum fun j _ => small _ (Fin.succ_ne_zero j)
      _ = 4 * 4 := by simp
  have total := double_count s
  rw [Fin.sum_univ_succ] at total
  have hz := cap 0
  omega

/-! ## Normalizing a full pattern -/

/-- Bit 1 of the mask flips Alice's transmissions. Bit 0 flips Bob's. -/
private def flipLetter (f : Fin 4) (x : Fin 8) : Fin 8 :=
  let mask := if x.val < 4 then f.val else if x.val < 6 then f.val / 2 else f.val % 2
  ⟨(x.val ^^^ mask) % 8, Nat.mod_lt _ (by decide)⟩

private def swapLetter (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
  | 4 => 6 | 5 => 7 | 6 => 4 | _ => 5

set_option maxHeartbeats 1500000 in
-- Check both directional flags for each of the 256 local cases.
private theorem flip_local : ∀ (f : Fin 4) (u v : Fin 8),
    silent (flipLetter f u) (flipLetter f v) = silent u v ∧
    mismatch (flipLetter f u) (flipLetter f v) = mismatch u v := by
  intro f
  fin_cases f <;> decide +kernel

private theorem swap_local : ∀ u v : Fin 8,
    silent (swapLetter u) (swapLetter v) = silent v u ∧
    mismatch (swapLetter u) (swapLetter v) = mismatch v u := by decide +kernel

variable {d : ℕ}

private def relabel (f : Fin d → Fin 4) (exchangePlayers : Bool) (u : Row d) : Row d :=
  fun i => let a := flipLetter (f i) (u i)
           if exchangePlayers then swapLetter a else a

private theorem relabel_preserves (f : Fin d → Fin 4) (e : Bool) {u v : Row d}
    (h : Compatible u v) : Compatible (relabel f e u) (relabel f e v) := by
  have silentFlip (x y : Row d) : Silent (relabel f false x) (relabel f false y) ↔
      Silent x y := by
    unfold Silent
    apply exists_congr
    intro i
    change silent (flipLetter (f i) (x i)) (flipLetter (f i) (y i)) = true ↔ _
    rw [(flip_local _ _ _).1]
  have mismatchFlip (x y : Row d) : Mismatch (relabel f false x) (relabel f false y) ↔
      Mismatch x y := by
    unfold Mismatch
    apply exists_congr
    intro i
    change mismatch (flipLetter (f i) (x i)) (flipLetter (f i) (y i)) = true ↔ _
    rw [(flip_local _ _ _).2]
  have silentSwap (x y : Row d) : Silent (relabel f true x) (relabel f true y) ↔
      Silent y x := by
    unfold Silent
    apply exists_congr
    intro i
    change silent (swapLetter (flipLetter (f i) (x i)))
      (swapLetter (flipLetter (f i) (y i))) = true ↔ _
    rw [(swap_local _ _).1, (flip_local _ _ _).1]
  have mismatchSwap (x y : Row d) : Mismatch (relabel f true x) (relabel f true y) ↔
      Mismatch y x := by
    unfold Mismatch
    apply exists_congr
    intro i
    change mismatch (swapLetter (flipLetter (f i) (x i)))
      (swapLetter (flipLetter (f i) (y i))) = true ↔ _
    rw [(swap_local _ _).2, (flip_local _ _ _).2]
  cases e with
  | false =>
    simp only [Compatible, silentFlip, mismatchFlip]
    exact h
  | true =>
    simp only [Compatible, silentSwap, mismatchSwap]
    exact compatible_symm h

/-- The value at zero is unused. The other four pattern indices rotate
to D00 by complementing precisely the two bits in p-1. -/
private def firstMask (p : Fin 5) : Fin 4 := ⟨(p.val - 1) % 4, Nat.mod_lt _ (by decide)⟩

private theorem head_eq : ∀ p : Fin 5, p ≠ 0 → ∀ (e : Bool) (x : Fin 8),
    inPattern 1 (if e then swapLetter (flipLetter (firstMask p) x)
                  else flipLetter (firstMask p) x) = inPattern p x := by decide +kernel

private theorem relabel_good {s : Finset (Row d)} (h : GoodRows s) (f : Fin d → Fin 4)
    (e : Bool) :
    GoodRows (s.image (relabel f e)) ∧ (s.image (relabel f e)).card = s.card := by
  exact compatible_image (relabel f e) fun u hu v hv ne =>
    relabel_preserves f e (h u hu v hv ne)

private theorem relabel_part {s : Finset (Row 3)} {p : Fin 5} (hp : p ≠ 0)
    {f : Fin 3 → Fin 4} (hf : f 0 = firstMask p) (e : Bool) :
    part (s.image (relabel f e)) 1 = (part s p).image (relabel f e) := by
  have eq (u : Row 3) : inPattern 1 (relabel f e u 0) = inPattern p (u 0) := by
    unfold relabel
    rw [hf]
    exact head_eq p hp e (u 0)
  apply Finset.ext
  intro v
  constructor
  · intro hv
    obtain ⟨hv,hm⟩ := Finset.mem_filter.mp hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
      ⟨hu, (eq u).symm.trans hm⟩, rfl⟩
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hu,hm⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hu, (eq u).trans hm⟩

/-- Every move in this reduction preserves the number of labels. -/
private theorem normalized_of_large {s : Finset (Row 3)} (h : GoodRows s)
    (large : 11 ≤ s.card) :
    ∃ t : Finset (Row 3), GoodRows t ∧ t.card = s.card ∧ (part t 1).card = 5 ∧
      GoodRows ((part t 1).image tailRow) ∧ ((part t 1).image tailRow).card = 5 := by
  obtain ⟨p, hp, size⟩ := full_first_pattern h large
  let f : Fin 3 → Fin 4 := fun _ => firstMask p
  obtain ⟨ht,ct⟩ := relabel_good h f false
  have hs : GoodRows (part s p) := by
    intro u hu v hv ne
    exact h u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 ne
  have cp : (part (s.image (relabel f false)) 1).card = 5 := by
    rw [relabel_part hp (show f 0 = firstMask p from rfl) false,
        (relabel_good hs f false).2, size]
  obtain ⟨hg, cg⟩ := project_part ht 1
  exact ⟨_, ht, ct, cp, hg, cg.trans cp⟩

/-- Pass from arbitrary finite labels to rows, preserving cardinality. -/
private theorem protocol_rows {ι : Type} [Fintype ι] {p : Protocol ι d} (h : Valid p) :
    ∃ s : Finset (Row d), GoodRows s ∧ s.card = Fintype.card ι := by
  obtain ⟨w, _, hi, hf⟩ := (valid_iff_compatible_rows p).mp h
  refine ⟨Finset.univ.image w, ?_, ?_⟩
  · intro u hu v hv ne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hf i j (fun e => ne (congrArg w e))
  · rw [Finset.card_image_of_injective _ hi, Finset.card_univ]

/-- The positions are numbered from zero. -/
private def triple (a b c : Fin 8) : Row 3 :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

/-- The five suffixes of the canonical two-round family. -/
private def standard (a : Fin 5 → Fin 8) : List (Row 3) :=
  [triple (a 0) 0 4, triple (a 1) 2 5, triple (a 2) 4 2,
   triple (a 3) 5 0, triple (a 4) 7 7]

private def firstSymbols : List (Fin 8) := [0, 4, 6]

private def assign (a b c d e : Fin 8) : Fin 5 → Fin 8 :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c
    else if i.val = 3 then d else e

private def score (m n s t : Bool) : Bool :=
  (!s || m) && (!t || n) && (m || n)

private theorem score_spec (m n s t : Bool) :
    score m n s t = true ↔
      (s = true → m = true) ∧ (t = true → n = true) ∧ (m = true ∨ n = true) := by
  cases m <;> cases n <;> cases s <;> cases t <;> decide

private def any2 (p : Fin 2 → Bool) : Bool := p 0 || p 1
private def any3 (p : Fin 3 → Bool) : Bool := (p 0 || p 1) || p 2

private theorem any2_spec (p : Fin 2 → Bool) :
    any2 p = true ↔ ∃ i, p i = true := by
  rw [any2, Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi

private theorem any3_spec (p : Fin 3 → Bool) :
    any3 p = true ↔ ∃ i, p i = true := by
  simp only [any3, Bool.or_eq_true]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

private def edge2 (u v : Row 2) : Bool :=
  score (any2 fun i => mismatch (u i) (v i)) (any2 fun i => mismatch (v i) (u i))
    (any2 fun i => silent (u i) (v i)) (any2 fun i => silent (v i) (u i))

private def edge3 (u v : Row 3) : Bool :=
  score (any3 fun i => mismatch (u i) (v i)) (any3 fun i => mismatch (v i) (u i))
    (any3 fun i => silent (u i) (v i)) (any3 fun i => silent (v i) (u i))

private theorem edge2_spec (u v : Row 2) : edge2 u v = true ↔ Compatible u v := by
  simp only [edge2, score_spec, any2_spec, Compatible, Silent, Mismatch]

private theorem edge3_spec (u v : Row 3) : edge3 u v = true ↔ Compatible u v := by
  simp only [edge3, score_spec, any3_spec, Compatible, Silent, Mismatch]

/-! ## The two-round orbit

Complementary pairs of patterns each miss some label. This forces two
distinct initial double sends. At least one second letter involves a
listener. Move that row to 04, choose a partner starting with 1 or 2,
and inspect triples of their common neighbours. Each surviving family
must reach the entire canonical list under one relabelling.
-/

namespace Orbit

private def tailsWithFirst {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: tailsWithFirst xs

private theorem first_of_subfamily {α : Type} (t : Finset α) (ht : t.Nonempty)
    (xs : List α) (inc : ∀ u ∈ t, u ∈ xs) :
    ∃ a ys, (a,ys) ∈ tailsWithFirst xs ∧ a ∈ t ∧ ∀ u ∈ t, u ≠ a → u ∈ ys := by
  induction xs with
  | nil =>
    obtain ⟨a,ha⟩ := ht
    have h := inc a ha
    simp at h
  | cons a l ih =>
    by_cases ha : a ∈ t
    · refine ⟨a,l, List.mem_cons_self,ha,?_⟩
      intro u hu ne
      exact (List.mem_cons.mp (inc u hu)).resolve_left ne
    · have sub : ∀ u ∈ t, u ∈ l := by
        intro u hu
        exact (List.mem_cons.mp (inc u hu)).resolve_left (fun e => ha (e ▸ hu))
      obtain ⟨b,ys,hb,hm,hh⟩ := ih sub
      exact ⟨b,ys,List.mem_cons_of_mem _ hb,hm,hh⟩

private def enumerate : ℕ → List (Row 2) → List (List (Row 2))
  | 0, _ => [[]]
  | k+1, xs =>
    if xs.length < k+1 then []
    else (tailsWithFirst xs).flatMap fun ay =>
      (enumerate k (ay.2.filter (edge2 ay.1))).map (ay.1 :: ·)

private theorem enumerate_complete (k : ℕ) (xs : List (Row 2)) (s : Finset (Row 2))
    (good : GoodRows s) (card : s.card = k) (inc : ∀ u ∈ s, u ∈ xs) :
    ∃ ys ∈ enumerate k xs, ys.toFinset = s := by
  induction k generalizing xs s with
  | zero =>
    rw [Finset.card_eq_zero.mp card]
    exact ⟨[], List.mem_cons_self, by simp⟩
  | succ k ih =>
    have sub : s ⊆ xs.toFinset := fun u h => List.mem_toFinset.mpr (inc u h)
    have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le xs)
    have ne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a,l,hfirst,ha,hafter⟩ := first_of_subfamily s ne xs inc
    have ge : GoodRows (s.erase a) := by
      intro x hx y hy hxy
      exact good x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy
    have ce : (s.erase a).card = k := by
      rw [Finset.card_erase_of_mem ha]; omega
    have inside : ∀ u ∈ s.erase a, u ∈ l.filter (edge2 a) := by
      intro u hu
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hu
      exact List.mem_filter.mpr ⟨hafter u hm hne, (edge2_spec _ _).mpr (good a ha u hm hne.symm)⟩
    obtain ⟨ys,hys,hy⟩ := ih _ _ ge ce inside
    refine ⟨a :: ys, ?_, ?_⟩
    · rw [enumerate, ite_eq_right (by omega)]
      exact List.mem_flatMap.mpr ⟨(a,l),hfirst,List.mem_map.mpr ⟨ys,hys,rfl⟩⟩
    · rw [List.toFinset_cons, hy, Finset.insert_erase ha]

private def two (a b : Fin 8) : Row 2 := fun i => if i.val = 0 then a else b

private def pool : List (Row 2) :=
  (List.finRange 8).flatMap fun a => (List.finRange 8).map fun b => two a b

private theorem pool_complete (u : Row 2) : u ∈ pool := by
  apply List.mem_flatMap.mpr
  refine ⟨u 0, by simp, List.mem_map.mpr ⟨u 1, by simp, ?_⟩⟩
  funext i
  fin_cases i <;> rfl

private def canon : List (Row 2) :=
  [two 0 4, two 2 5, two 4 2, two 5 0, two 7 7]

private def flips (a b : Fin 4) : Fin 2 → Fin 4 := fun i => if i.val = 0 then a else b

private def fits (ys : List (Row 2)) (a b : Fin 4) (e : Bool) : Bool :=
  canon.all fun v => ys.any fun y =>
    let r := relabel (flips a b) e y
    decide (r 0 = v 0 ∧ r 1 = v 1)

private def canonicalizable (ys : List (Row 2)) : Bool :=
  (List.finRange 4).any fun a => (List.finRange 4).any fun b =>
    [false,true].any fun e => fits ys a b e

private theorem gap {s : Finset (Row 2)} (h : GoodRows s) (size : s.card = 5)
    (p q : Fin 5) :
    ∃ u ∈ s, inPattern p (u 0) ≠ true ∧ inPattern q (u 0) ≠ true := by
  have cap (i : Fin 5) : (part s i).card ≤ 2 := by
    obtain ⟨hg, hc⟩ := project_part h i
    rw [← hc]
    exact one_bound _ hg
  by_contra miss
  have cover : s ⊆ part s p ∪ part s q := by
    intro u hu
    apply Finset.mem_union.mpr
    by_cases hp : inPattern p (u 0) = true
    · exact Or.inl (Finset.mem_filter.mpr ⟨hu,hp⟩)
    · have hq : inPattern q (u 0) = true := by
        by_contra hn
        exact miss ⟨u,hu,hp,hn⟩
      exact Or.inr (Finset.mem_filter.mpr ⟨hu,hq⟩)
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have cp := cap p
  have cq := cap q
  omega

private theorem partner {s : Finset (Row 2)} (h : GoodRows s) (size : s.card = 5) :
    ∃ v ∈ s, v 0 = 1 ∨ v 0 = 2 := by
  obtain ⟨v,hv,h1,h4⟩ := gap h size 1 4
  have test : ∀ x : Fin 8, inPattern 1 x ≠ true → inPattern 4 x ≠ true →
      x = 1 ∨ x = 2 := by decide
  exact ⟨v,hv,test _ h1 h4⟩

private theorem anchor_exists {s : Finset (Row 2)} (h : GoodRows s) (size : s.card = 5) :
    ∃ u ∈ s, (u 0).val < 4 ∧ 4 ≤ (u 1).val := by
  obtain ⟨u,hu,h2,h3⟩ := gap h size 2 3
  obtain ⟨v,hv,hv0⟩ := partner h size
  have test : ∀ x : Fin 8, inPattern 2 x ≠ true → inPattern 3 x ≠ true →
      x = 0 ∨ x = 3 := by decide
  have hu0 := test _ h2 h3
  have hlt : (u 0).val < 4 := by omega
  have klt : (v 0).val < 4 := by omega
  have ne : u ≠ v := by
    intro eq
    rw [eq] at hu0
    omega
  by_cases a : 4 ≤ (u 1).val
  · exact ⟨u,hu,hlt,a⟩
  by_cases b : 4 ≤ (v 1).val
  · exact ⟨v,hv,klt,b⟩
  have none : ∀ x y : Fin 8, x.val < 4 → y.val < 4 → mismatch x y ≠ true := by decide
  exfalso
  rcases (h u hu v hv ne).2.2 with ⟨i,hi⟩ | ⟨i,hi⟩
  · fin_cases i
    · exact none _ _ hlt klt hi
    · exact none _ _ (Nat.lt_of_not_ge a) (Nat.lt_of_not_ge b) hi
  · fin_cases i
    · exact none _ _ klt hlt hi
    · exact none _ _ (Nat.lt_of_not_ge b) (Nat.lt_of_not_ge a) hi

private def renameLetter (a : Fin 4) (e : Bool) (x : Fin 8) : Fin 8 :=
  if e then swapLetter (flipLetter a x) else flipLetter a x

private def anchor : Row 2 := two 0 4

private theorem move_to_anchor {u : Row 2} (hu : (u 0).val < 4) (hv : 4 ≤ (u 1).val) :
    ∃ (f : Fin 2 → Fin 4) (e : Bool), relabel f e u = anchor := by
  have first : ∀ (x : Fin 8) (e : Bool), x.val < 4 →
      ∃ a : Fin 4, renameLetter a e x = 0 := by decide +kernel
  have lastBit : ∀ x : Fin 8, 4 ≤ x.val →
      ∃ (b : Fin 4) (e : Bool), renameLetter b e x = 4 := by decide +kernel
  obtain ⟨b,e,hb⟩ := lastBit (u 1) hv
  obtain ⟨a,ha⟩ := first (u 0) e hu
  refine ⟨flips a b,e,?_⟩
  funext i
  fin_cases i
  · exact ha
  · exact hb

/-- Pull the second flip back through the first exchange of players. -/
private def combine (a b : Fin 4) (e : Bool) : Fin 4 :=
  let k := if e then (b.val % 2) * 2 + b.val / 2 else b.val
  ⟨(a.val ^^^ k) % 4, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2000000 in
-- Verify the composite of two flips and two player permutations on all eight symbols.
private theorem combine_ok : ∀ (a b : Fin 4) (e d : Bool) (x : Fin 8),
    renameLetter (combine a b e) (if d then !e else e) x =
    renameLetter b d (renameLetter a e x) := by
  intro a
  fin_cases a <;> decide +kernel

private def adjacent : List (Row 2) := pool.filter (edge2 anchor)

private def partners : List (Row 2) :=
  adjacent.filter fun y => decide (y 0 = 1 ∨ y 0 = 2)

/-- In order the possible partners are 12, 13, 15, 22, 23 and 25. Only the
last has triangles, with suffixes 42,50,77 and 43,51,76. -/
private def orbitCheck : Bool :=
  partners.all fun y =>
    (enumerate 3 (adjacent.filter (edge2 y))).all fun zs =>
      canonicalizable (anchor :: y :: zs)

private theorem canonicalizable_sound {ys : List (Row 2)} {s : Finset (Row 2)}
    (yes : canonicalizable ys = true) (inc : ∀ y ∈ ys, y ∈ s) :
    ∃ (f : Fin 2 → Fin 4) (e : Bool), ∀ v ∈ canon, ∃ y ∈ s, relabel f e y = v := by
  unfold canonicalizable at yes
  obtain ⟨a,_,yes⟩ := List.any_eq_true.mp yes
  obtain ⟨b,_,yes⟩ := List.any_eq_true.mp yes
  obtain ⟨e,_,yes⟩ := List.any_eq_true.mp yes
  refine ⟨flips a b,e,?_⟩
  intro v hv
  unfold fits at yes
  obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes v hv)
  have eq' : relabel (flips a b) e y 0 = v 0 ∧ relabel (flips a b) e y 1 = v 1 :=
    of_decide_eq_true eq
  refine ⟨y,inc y hy,?_⟩
  funext i
  fin_cases i
  · exact eq'.1
  · exact eq'.2

private theorem anchored_sound (ok : orbitCheck = true) (s : Finset (Row 2))
    (good : GoodRows s) (size : s.card = 5) (ha : anchor ∈ s) :
    ∃ (f : Fin 2 → Fin 4) (e : Bool),
      ∀ v ∈ canon, ∃ y ∈ s, relabel f e y = v := by
  obtain ⟨y,hy,first⟩ := partner good size
  have ne : y ≠ anchor := by
    intro he
    rw [he] at first
    exact (by decide : ¬ (anchor 0 = 1 ∨ anchor 0 = 2)) first
  have nearby (z : Row 2) (hz : z ∈ s) (hne : z ≠ anchor) : z ∈ adjacent :=
    List.mem_filter.mpr ⟨pool_complete z,(edge2_spec _ _).mpr (good _ ha _ hz hne.symm)⟩
  have chosen : y ∈ partners :=
    List.mem_filter.mpr ⟨nearby y hy ne,decide_eq_true first⟩
  let r := (s.erase anchor).erase y
  have inside (z : Row 2) (hz : z ∈ r) : z ∈ s :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have gr : GoodRows r := fun z hz w hw hne => good z (inside z hz) w (inside w hw) hne
  have cr : r.card = 3 := by
    have hm : y ∈ s.erase anchor := Finset.mem_erase.mpr ⟨ne,hy⟩
    unfold r
    rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem ha]; omega
  have inc : ∀ z ∈ r, z ∈ adjacent.filter (edge2 y) := by
    intro z hz
    obtain ⟨nzy,hm⟩ := Finset.mem_erase.mp hz
    obtain ⟨nza,hz'⟩ := Finset.mem_erase.mp hm
    exact List.mem_filter.mpr ⟨nearby z hz' nza,(edge2_spec _ _).mpr (good y hy z hz' nzy.symm)⟩
  obtain ⟨zs,hzs,eq⟩ := enumerate_complete 3 _ r gr cr inc
  unfold orbitCheck at ok
  have checked := List.all_eq_true.mp (List.all_eq_true.mp ok y chosen) zs hzs
  apply canonicalizable_sound checked
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ha
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hy
  apply inside
  rw [← eq]
  exact List.mem_toFinset.mpr hz

private theorem orbit_sound (ok : orbitCheck = true) (s : Finset (Row 2))
    (good : GoodRows s) (size : s.card = 5) :
    ∃ (f : Fin 2 → Fin 4) (e : Bool),
      ∀ v ∈ canon, ∃ y ∈ s, relabel f e y = v := by
  obtain ⟨u,hu,hu0,hu1⟩ := anchor_exists good size
  obtain ⟨f,e,he⟩ := move_to_anchor hu0 hu1
  obtain ⟨gt,ct⟩ := relabel_good good f e
  have ha : anchor ∈ s.image (relabel f e) := Finset.mem_image.mpr ⟨u,hu,he⟩
  obtain ⟨g,d,hits⟩ := anchored_sound ok _ gt (ct.trans size) ha
  refine ⟨fun i => combine (f i) (g i) e, if d then !e else e, ?_⟩
  intro v hv
  obtain ⟨y,hy,ey⟩ := hits v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨x,hx,?_⟩
  rw [← ey]
  funext i
  exact combine_ok (f i) (g i) e d (x i)

private def extend (f : Fin 2 → Fin 4) : Fin 3 → Fin 4 := Fin.cases 0 f

private theorem normalized_seed {s : Finset (Row 3)} (h : GoodRows s)
    (large : 11 ≤ s.card) (ok : orbitCheck = true) :
    ∃ (t : Finset (Row 3)) (a : Fin 5 → Fin 8),
      GoodRows t ∧ t.card = s.card ∧ part t 1 = (standard a).toFinset := by
  obtain ⟨u,good,card,hp,gh,ch⟩ := normalized_of_large h large
  obtain ⟨f,e,hits⟩ := orbit_sound ok _ gh ch
  let g : Row 3 → Row 3 := relabel (extend f) e
  let t := u.image g
  have eq : part t 1 = (part u 1).image g :=
    relabel_part (p := 1) (by decide) (f := extend f) (by rfl) e
  obtain ⟨gt,ct⟩ := relabel_good good (extend f) e
  have gp : GoodRows (part u 1) := by
    intro x hx y hy ne
    exact good x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 ne
  have left : (part t 1).card = 5 := by
    rw [eq]
    exact (relabel_good gp (extend f) e).2.trans hp
  have find (b c : Fin 8) (m : two b c ∈ canon) :
      ∃ x : Fin 8, triple x b c ∈ part t 1 := by
    obtain ⟨y,hy,ey⟩ := hits _ m
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    have proj : tailRow (g z) = two b c := by
      calc
        _ = relabel f e (tailRow z) := by
          funext i
          fin_cases i <;> rfl
        _ = _ := ey
    have y1 : g z 1 = b := congrFun proj 0
    have y2 : g z 2 = c := congrFun proj 1
    have repr : triple (g z 0) b c = g z := by
      funext i
      fin_cases i
      · rfl
      · exact y1.symm
      · exact y2.symm
    refine ⟨g z 0, ?_⟩
    rw [repr, eq]
    exact Finset.mem_image_of_mem _ hz
  obtain ⟨a,ha⟩ := find 0 4 (by simp [canon])
  obtain ⟨b,hb⟩ := find 2 5 (by simp [canon])
  obtain ⟨c,hc⟩ := find 4 2 (by simp [canon])
  obtain ⟨p,hp'⟩ := find 5 0 (by simp [canon])
  obtain ⟨q,hq⟩ := find 7 7 (by simp [canon])
  let assignment := assign a b c p q
  refine ⟨t, assignment, gt, ct.trans card, ?_⟩
  have sub : (standard assignment).toFinset ⊆ part t 1 := by
    intro z hz
    have mem := List.mem_toFinset.mp hz
    simp only [standard, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hp'
    · exact hq
  -- The five second letters are already distinct, independently of assignment.
  have project : (standard assignment).toFinset.image (fun u => u 1) =
      ({0,2,4,5,7} : Finset (Fin 8)) := by
    simp only [standard, List.toFinset_cons, List.toFinset_nil, Finset.image_insert,
      Finset.image_empty]; rfl
  have five : 5 ≤ (standard assignment).toFinset.card := by
    calc
      5 = ((standard assignment).toFinset.image (fun u => u 1)).card := by
        rw [project]; decide
      _ ≤ _ := Finset.card_image_le
  exact (Finset.eq_of_subset_of_card_le sub (left.le.trans five)).symm

set_option maxHeartbeats 8000000 in
-- Reduce the anchored enumeration and its normalization witnesses in the kernel.
private theorem orbit_checked : orbitCheck = true := by decide +kernel

end Orbit

open Orbit

/-! ## Extending the normalized rows -/

namespace PairBound

/-- Each canonical tail separately admits a prefix common to both rows. -/
private def linked (u v : Row 3) : Bool :=
  edge3 u v && canon.all fun f =>
    firstSymbols.any fun p =>
      let r := triple p (f 0) (f 1)
      edge3 u r && edge3 v r

private def palette (a b : Fin 8) : List (Row 2) :=
  if a.val / 2 = b.val / 2 then [two 4 5, two 5 4, two 7 7]
  else [two 4 4, two 5 5, two 7 7]

private def letters : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
private def heads : List (Fin 8) := [1, 2, 3, 5, 7]

private theorem letters_mem : ∀ x : Fin 8, x ∈ letters := by decide

private theorem heads_mem :
    ∀ x : Fin 8, inPattern 1 x ≠ true → x ∈ heads := by decide

private def over3 (xs : List (Fin 8)) (p : Fin 8 → Fin 8 → Fin 8 → Bool) : Bool :=
  xs.all fun x => letters.all fun y => letters.all fun z => p x y z

private theorem over3_apply {xs : List (Fin 8)} {p : Fin 8 → Fin 8 → Fin 8 → Bool}
    (ok : over3 xs p = true) {x : Fin 8} (hx : x ∈ xs) (y z : Fin 8) :
    p x y z = true := by
  unfold over3 at ok
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok x hx)
    y (letters_mem y)) z (letters_mem z)

private def residual (a b c d : Fin 8) : Bool :=
  over3 heads fun x y z =>
    let w := triple x y z
    !(linked (triple 2 a b) w) || !(linked (triple 7 c d) w) ||
      decide (x ≠ 2 ∧ two y z ∈ palette a b)

private def test15 (a : Fin 8) : Bool :=
  over3 letters fun b c d =>
    edge2 (two a b) (two c d) || !(linked (triple 1 a b) (triple 5 c d))

private def test27 (a : Fin 8) : Bool :=
  over3 letters fun b c d =>
    edge2 (two a b) (two c d) || !(linked (triple 2 a b) (triple 7 c d)) ||
      residual a b c d

set_option maxHeartbeats 16000000 in
-- Test the 4096 ordered tail pairs for first letters one and five.
private theorem checked15 (a : Fin 8) : test15 a = true := by
  fin_cases a <;> decide +kernel

set_option maxHeartbeats 16000000 in
-- For two and seven the kernel also checks the residual triples for surviving pairs.
private theorem checked27 (a : Fin 8) : test27 a = true := by
  fin_cases a <;> decide +kernel

/-! Interpret the checks for arbitrary rows. -/

private theorem triple_repr (u : Row 3) {x : Fin 8} (h : u 0 = x) :
    triple x (u 1) (u 2) = u := by
  funext i
  fin_cases i
  · exact h.symm
  · rfl
  · rfl

private theorem two_repr (u : Row 3) : two (u 1) (u 2) = tailRow u := by
  funext i
  fin_cases i <;> rfl

private theorem tails15 {u v : Row 3} (hu : u 0 = 1) (hv : v 0 = 5)
    (hl : linked u v = true) : Compatible (tailRow u) (tailRow v) := by
  have ok := checked15 (u 1)
  unfold test15 at ok
  have e := over3_apply ok (letters_mem (u 2)) (v 1) (v 2)
  change (edge2 (two (u 1) (u 2)) (two (v 1) (v 2)) ||
    !(linked (triple 1 (u 1) (u 2)) (triple 5 (v 1) (v 2)))) = true at e
  rw [triple_repr u hu, triple_repr v hv, two_repr u, two_repr v, hl] at e
  exact (edge2_spec _ _).mp (by simpa using e)

private theorem rest27 {u v w : Row 3} (hu : u 0 = 2) (hv : v 0 = 7)
    (hl : linked u v = true) (bad : ¬ Compatible (tailRow u) (tailRow v))
    (hw : inPattern 1 (w 0) ≠ true)
    (huw : linked u w = true) (hvw : linked v w = true) :
    w 0 ≠ 2 ∧ tailRow w ∈ palette (u 1) (u 2) := by
  have ok := checked27 (u 1)
  unfold test27 at ok
  have e := over3_apply ok (letters_mem (u 2)) (v 1) (v 2)
  change (edge2 (two (u 1) (u 2)) (two (v 1) (v 2)) ||
    !(linked (triple 2 (u 1) (u 2)) (triple 7 (v 1) (v 2))) ||
    residual (u 1) (u 2) (v 1) (v 2)) = true at e
  rw [triple_repr u hu, triple_repr v hv, two_repr u, two_repr v, hl] at e
  have no : edge2 (tailRow u) (tailRow v) = false := by
    cases he : edge2 (tailRow u) (tailRow v) with
    | false => rfl
    | true => exact (bad ((edge2_spec _ _).mp he)).elim
  have r : residual (u 1) (u 2) (v 1) (v 2) = true := by simpa [no] using e
  unfold residual at r
  have k := over3_apply r (heads_mem _ hw) (w 1) (w 2)
  change (!(linked (triple 2 (u 1) (u 2)) (triple (w 0) (w 1) (w 2))) ||
    !(linked (triple 7 (v 1) (v 2)) (triple (w 0) (w 1) (w 2))) ||
    decide (w 0 ≠ 2 ∧ two (w 1) (w 2) ∈ palette (u 1) (u 2))) = true at k
  rw [triple_repr u hu, triple_repr v hv, triple_repr w rfl, huw, hvw] at k
  rw [← two_repr w]
  simpa using k

/-- Every other pair of outside heads lies in a common pattern. -/
private theorem head_cases :
    ∀ a b : Fin 8, inPattern 1 a ≠ true → inPattern 1 b ≠ true →
      (∃ p : Fin 5, inPattern p a = true ∧ inPattern p b = true) ∨
      (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨ (a = 2 ∧ b = 7) ∨
      (a = 7 ∧ b = 2) := by
  decide

private def Obstruction (t : Finset (Row 3)) : Prop :=
  ∃ u ∈ t, ∃ v ∈ t, u 0 = 2 ∧ v 0 = 7 ∧ ¬ Compatible (tailRow u) (tailRow v)

private def Outside (t : Finset (Row 3)) : Prop :=
  ∀ u ∈ t, inPattern 1 (u 0) ≠ true

private def LinkedRows (t : Finset (Row 3)) : Prop :=
  ∀ u ∈ t, ∀ v ∈ t, u ≠ v → linked u v = true

private theorem projects {t : Finset (Row 3)} (ho : Outside t) (hl : LinkedRows t)
    (hfree : ¬ Obstruction t) :
    GoodRows (t.image tailRow) ∧ (t.image tailRow).card = t.card := by
  have proj : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → Compatible (tailRow u) (tailRow v) := by
    intro u hu v hv ne
    have uv := hl u hu v hv ne
    rcases head_cases _ _ (ho u hu) (ho v hv) with
      ⟨p, hp, hq⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
    · unfold linked at uv
      exact compatible_tail (u := u) (v := v) hp hq
        ((edge3_spec u v).mp (Bool.and_eq_true_iff.mp uv).1)
    · exact tails15 h k uv
    · exact compatible_symm (tails15 k h (hl v hv u hu ne.symm))
    · by_contra bad
      exact hfree ⟨u, hu, v, hv, h, k, bad⟩
    · by_contra bad
      exact hfree ⟨v, hv, u, hu, k, h, fun e => bad (compatible_symm e)⟩
  exact compatible_image tailRow proj

private theorem outside_bound {t : Finset (Row 3)} (ho : Outside t)
    (hl : LinkedRows t) : t.card ≤ 5 := by
  by_cases obs : Obstruction t
  · obtain ⟨u, hu, v, hv, u2, v7, bad⟩ := obs
    have ne : u ≠ v := by
      intro e
      have eq := congrFun e 0
      rw [u2, v7] at eq
      exact (by decide : (2 : Fin 8) ≠ 7) eq
    let r := (t.erase u).erase v
    have mem (w : Row 3) (hw : w ∈ r) : w ≠ v ∧ w ≠ u ∧ w ∈ t := by
      obtain ⟨wv, ww⟩ := Finset.mem_erase.mp hw
      exact ⟨wv, Finset.mem_erase.mp ww⟩
    have remains (w : Row 3) (hw : w ∈ r) :
        w 0 ≠ 2 ∧ tailRow w ∈ palette (u 1) (u 2) := by
      obtain ⟨wv, wu, wt⟩ := mem w hw
      exact rest27 u2 v7 (hl u hu v hv ne) bad (ho w wt)
        (hl u hu w wt wu.symm) (hl v hv w wt wv.symm)
    have rOut : Outside r := fun w hw => ho w (mem w hw).2.2
    have rLink : LinkedRows r := fun w hw z hz =>
      hl w (mem w hw).2.2 z (mem z hz).2.2
    have hfree : ¬ Obstruction r := by
      rintro ⟨w, hw, _, _, h2, _⟩
      exact (remains w hw).1 h2
    have eq := (projects rOut rLink hfree).2
    have sub : r.image tailRow ⊆ (palette (u 1) (u 2)).toFinset := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact List.mem_toFinset.mpr (remains w hw).2
    have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    have len : (palette (u 1) (u 2)).length = 3 := by
      unfold palette
      split <;> rfl
    rw [eq, len] at bound
    have vrow : v ∈ t.erase u := Finset.mem_erase.mpr ⟨ne.symm, hv⟩
    unfold r at bound
    rw [Finset.card_erase_of_mem vrow, Finset.card_erase_of_mem hu] at bound
    omega
  · obtain ⟨h, eq⟩ := projects ho hl obs
    rw [← eq]
    exact two_bound _ h

private theorem seed_for {a : Fin 5 → Fin 8} (ha : ∀ i, a i ∈ firstSymbols)
    (f : Row 2) (hf : f ∈ canon) :
    ∃ p ∈ firstSymbols, triple p (f 0) (f 1) ∈ standard a := by
  simp only [canon, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨a 0, ha 0, by simp [standard, two]⟩
  · exact ⟨a 1, ha 1, by simp [standard, two]⟩
  · exact ⟨a 2, ha 2, by simp [standard, two]⟩
  · exact ⟨a 3, ha 3, by simp [standard, two]⟩
  · exact ⟨a 4, ha 4, by simp [standard, two]⟩

private theorem linked_outside {s : Finset (Row 3)} {a : Fin 5 → Fin 8}
    (ha : ∀ i, a i ∈ firstSymbols) (hs : GoodRows s)
    (hp : part s 1 = (standard a).toFinset) :
    LinkedRows (s \ part s 1) := by
  intro u hu v hv ne
  obtain ⟨us, un⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨vs, vn⟩ := Finset.mem_sdiff.mp hv
  unfold linked
  refine Bool.and_eq_true_iff.mpr ⟨(edge3_spec _ _).mpr (hs u us v vs ne), ?_⟩
  apply List.all_eq_true.mpr
  intro f hf
  obtain ⟨p, hp', hm⟩ := seed_for ha f hf
  let w := triple p (f 0) (f 1)
  have hw : w ∈ part s 1 := by
    rw [hp]
    exact List.mem_toFinset.mpr hm
  have ws := (Finset.mem_filter.mp hw).1
  have uw : u ≠ w := fun e => un (e.symm ▸ hw)
  have vw : v ≠ w := fun e => vn (e.symm ▸ hw)
  exact List.any_eq_true.mpr ⟨p, hp', Bool.and_eq_true_iff.mpr
    ⟨(edge3_spec _ _).mpr (hs u us w ws uw), (edge3_spec _ _).mpr (hs v vs w ws vw)⟩⟩

end PairBound

open PairBound

/-- Five rows in the normalized fibre leave room for at most five more. -/
private theorem normalized_bound (s : Finset (Row 3)) (a : Fin 5 → Fin 8)
    (ha : ∀ i, a i ∈ firstSymbols) (hs : GoodRows s)
    (hp : part s 1 = (standard a).toFinset) : s.card ≤ 10 := by
  have ho : Outside (s \ part s 1) := by
    intro x hx hit
    obtain ⟨xs, xn⟩ := Finset.mem_sdiff.mp hx
    exact xn (Finset.mem_filter.mpr ⟨xs, hit⟩)
  have h₁ := outside_bound ho (linked_outside ha hs hp)
  have h₂ : (part s 1).card ≤ 5 := by
    rw [hp]
    exact List.toFinset_card_le (standard a)
  have sum : s.card ≤ (s \ part s 1).card + (part s 1).card :=
    Finset.card_le_card_sdiff_add_card
  omega

/-- The equality returned by normalized_seed already supplies the prefix condition. -/
private theorem normalized_bound_of_part (s : Finset (Row 3)) (a : Fin 5 → Fin 8)
    (hs : GoodRows s) (hp : part s 1 = (standard a).toFinset) : s.card ≤ 10 := by
  have hasPrefix : ∀ x : Fin 8, inPattern 1 x = true → x ∈ firstSymbols := by decide
  have mem (x y z : Fin 8) (hm : triple x y z ∈ standard a) : x ∈ firstSymbols := by
    have h : triple x y z ∈ part s 1 := by
      rw [hp]
      exact List.mem_toFinset.mpr hm
    exact hasPrefix x (Finset.mem_filter.mp h).2
  refine normalized_bound s a ?_ hs hp
  intro i
  fin_cases i
  · exact mem (a 0) 0 4 (by simp [standard])
  · exact mem (a 1) 2 5 (by simp [standard])
  · exact mem (a 2) 4 2 (by simp [standard])
  · exact mem (a 3) 5 0 (by simp [standard])
  · exact mem (a 4) 7 7 (by simp [standard])

set_option maxHeartbeats 2000000 in
-- The lower bound checks compatibility on all 90 distinct ordered pairs.
/-- The exact threshold holds for every finite label type, including an empty one. -/
theorem capacity (ι : Type) [Fintype ι] :
    (∃ p : Protocol ι 3, Valid p) ↔ Fintype.card ι ≤ 10 := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨s, hs, cs⟩ := protocol_rows h
    by_contra hn
    obtain ⟨t, a, ht, ct, hp⟩ := normalized_seed hs (by omega) orbit_checked
    have bound := normalized_bound_of_part t a ht hp
    omega
  · intro hc
    obtain ⟨j⟩ : Nonempty (ι ↪ Fin 10) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hc)
    let w : Fin 10 → Row 3 := fun i =>
      let b : Fin 8 := if i.val < 5 then 4 else 5
      match i.val % 5 with
      | 0 => triple 0 4 b | 1 => triple 2 5 b
      | 2 => triple 4 2 b | 3 => triple 5 0 b
      | _ => triple 7 7 b
    have good : Family w := by unfold Family w; decide +kernel
    have hf : Family (w ∘ j) := fun i k h => good _ _ (fun eq => h (j.injective eq))
    refine ⟨decoded (w ∘ j), (valid_iff_compatible_rows _).mpr ⟨w ∘ j, rfl, ?_, hf⟩⟩
    intro i k he
    exact Classical.byContradiction fun h => compatible_ne (hf i k h) he

end D5.S0.Computability.ExactCheckCapacity
