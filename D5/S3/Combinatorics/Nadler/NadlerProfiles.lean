/- GID: D5/S3/Combinatorics/Nadler/NadlerProfiles
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Nadler/NadlerProfiles
   mirror-E: none(waiver:source-profile-graph)
   anchors: []
   utility: none
   digest: Future walk counts through the adjacency radius separate Nadler's realizable profiles, and the horizon is sharp. -/

import Init

/-!
The profile set and insertion sites are from Nathaniel Nadler, *123-Avoiding permutations
with an adjacency constraint*, arXiv:2610.02526v1, Definitions 2–4 and Theorem 2.
The dead state is represented by the empty list. Each legal site contributes one
summand to the future walk count.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Nadler.NadlerProfiles

variable {m b j x y base : Nat} {α : Type}

private def trim (b : Nat) (xs : List Nat) : List Nat :=
  xs.takeWhile (fun x => x < b)

/-- Length of the longest initial segment whose deficits are strictly below the bound. -/
def live (b : Nat) (xs : List Nat) : Nat := (trim b xs).length

private def child (m j : Nat) (xs : List Nat) : List Nat :=
  trim m (if j = 0 then 0 :: xs.map (· + 1) else (xs.take j).map (· + 1) ++ [0])

private def walks (m : Nat) : Nat → List Nat → Nat
  | 0, _ => 1
  | t + 1, xs => ((List.range xs.length).map (fun j => walks m t (child m j xs))).sum

private theorem trim_trim (xs : List Nat) (h : b ≤ m) :
    trim b (trim m xs) = trim b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x < m
    · by_cases hb : x < b
      · simp only [trim, List.takeWhile_cons, decide_eq_true_eq, hx, hb, ite_true] at ih ⊢
        rw [ih]
      · simp only [trim, List.takeWhile_cons, decide_eq_true_eq, hx, hb, ite_true, ite_false]
    · have hb : ¬ x < b := by omega
      simp [trim, hx, hb]

private theorem trim_take (xs : List Nat) (j b : Nat) :
    trim b (xs.take j) = (trim b xs).take j := by
  induction xs generalizing j with
  | nil => simp [trim]
  | cons x xs ih =>
    cases j with
    | zero => simp [trim]
    | succ j =>
      by_cases hx : x < b
      · simp [trim, hx, show (xs.take j).takeWhile (fun x => x < b) =
            (xs.takeWhile (fun x => x < b)).take j from ih j]
      · simp [trim, hx]

private theorem trim_append (xs ys : List Nat) (b : Nat) :
    trim b (xs ++ ys) =
      if (trim b xs).length = xs.length then xs ++ trim b ys else trim b xs := by
  induction xs with
  | nil => simp [trim]
  | cons x xs ih =>
    by_cases hx : x < b
    · simp only [trim, List.cons_append, List.takeWhile_cons, decide_eq_true_eq,
        hx, ite_true, List.length_cons, Nat.add_right_cancel_iff] at ih ⊢
      rw [ih]
      split <;> rename_i h <;> simp [h]
    · simp [trim, hx]

private theorem trim_add (xs : List Nat) (b : Nat) :
    trim (b + 1) (xs.map (· + 1)) = (trim b xs).map (· + 1) := by
  simp only [trim, List.takeWhile_map, Function.comp_def, Nat.add_lt_add_iff_right]

private theorem live_child (xs : List Nat) (hpos : 0 < b) (hm : b ≤ m) (hsite : j < xs.length) :
    live b (child m j xs) =
      if j = 0 then 1 + live (b - 1) xs
      else if j ≤ live (b - 1) xs then j + 1 else live (b - 1) xs := by
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  simp only [live, child, trim_trim _ hm, Nat.add_sub_cancel]
  by_cases hj : j = 0
  · subst j
    show (trim (b + 1) (0 :: List.map (· + 1) xs)).length = 1 + (trim b xs).length
    rw [show trim (b + 1) (0 :: List.map (· + 1) xs)
      = 0 :: trim (b + 1) (List.map (· + 1) xs) by simp [trim]]
    simp [trim_add, Nat.add_comm]
  · simp only [hj, ite_false]
    rw [trim_append, trim_add, trim_take]
    simp only [List.length_map, List.length_take]
    have hmin : min j xs.length = j := Nat.min_eq_left (Nat.le_of_lt hsite)
    rw [hmin]
    by_cases h : j ≤ (trim b xs).length
    · have hmin' : min j (trim b xs).length = j := Nat.min_eq_left h
      simp only [hmin', ite_eq_left h]
      simp [trim, List.length_take, hmin]
    · have hlt : (trim b xs).length < j := by omega
      simp [h, Nat.min_eq_right (Nat.le_of_lt hlt), Nat.ne_of_lt hlt]

private theorem trim_valid (xs : List Nat) : ∀ x ∈ trim m xs, x < m := by
  induction xs with
  | nil => simp [trim]
  | cons y ys ih =>
    by_cases hy : y < m
    · rw [show trim m (y :: ys) = y :: trim m ys by simp [trim, hy]]
      intro x hx
      exact (List.mem_cons.mp hx).elim (fun h => h ▸ hy) (ih x)
    · simp [trim, hy]

private theorem child_valid (xs : List Nat) :
    ∀ x ∈ child m j xs, x < m := trim_valid _

private theorem live_eq_length (xs : List Nat) (h : ∀ x ∈ xs, x < m) :
    live m xs = xs.length := by
  have hh : ∀ x ∈ xs, decide (x < m) = true := fun x hx => decide_eq_true (h x hx)
  have ht := List.takeWhile_append_of_pos (l₂ := []) hh
  simpa [live, trim] using congrArg List.length ht

private theorem sum_map_le (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (by
      intro y hy
      exact h y (by simp [hy])))

private theorem walks_one (xs : List Nat) : walks m 1 xs = xs.length := by
  simp [walks, List.map_const']

private def nextLength (j k : Nat) : Nat :=
  if j = 0 then 1 + k else if j ≤ k then j + 1 else k

private theorem nextLength_mono {k l : Nat} (j : Nat) (h : k ≤ l) : nextLength j k ≤ nextLength j l := by
  by_cases hj : j = 0
  · simpa [nextLength, hj] using Nat.add_le_add_left h 1
  · by_cases hk : j ≤ k <;> by_cases hl : j ≤ l <;> simp [nextLength, hj, hk, hl] <;> omega

/-- A first differing length of the surviving original prefix forces a strict
walk-count difference one insertion later. -/
private theorem compare_walks (xs ys : List Nat) (r : Nat) (hr : r < m)
    (hx : ∀ x ∈ xs, x < m) (hy : ∀ y ∈ ys, y < m)
    (hprev : ∀ s < r, live (m - s) xs = live (m - s) ys)
    (hle : live (m - r) xs ≤ live (m - r) ys) :
    walks m (r + 1) xs ≤ walks m (r + 1) ys ∧
      (live (m - r) xs < live (m - r) ys → walks m (r + 1) xs < walks m (r + 1) ys) := by
  induction r generalizing xs ys with
  | zero =>
    simpa [walks_one, live_eq_length xs hx, live_eq_length ys hy] using
      And.intro hle (fun (h : live (m - 0) xs < live (m - 0) ys) => h)
  | succ r ih =>
    have hlen : xs.length = ys.length := by
      simpa [live_eq_length xs hx, live_eq_length ys hy] using hprev 0 (Nat.zero_lt_succ r)
    have child_live (s : Nat) (hs : s ≤ r) (j : Nat) (hj : j < xs.length) :
        live (m - s) (child m j xs) = nextLength j (live (m - (s + 1)) xs) ∧
          live (m - s) (child m j ys) = nextLength j (live (m - (s + 1)) ys) := by
      have he : m - s - 1 = m - (s + 1) := by omega
      exact ⟨by rw [live_child xs (by omega) (by omega) hj, he, nextLength],
        by rw [live_child ys (by omega) (by omega) (by omega), he, nextLength]⟩
    have compare (j : Nat) (hj : j < xs.length) :=
      ih (child m j xs) (child m j ys) (by omega)
        (child_valid xs) (child_valid ys)
        (fun s hs => by
          rw [(child_live s (by omega) j hj).1, (child_live s (by omega) j hj).2,
            hprev (s + 1) (by omega)])
        (by
          rw [(child_live r (Nat.le_refl _) j hj).1, (child_live r (Nat.le_refl _) j hj).2]
          exact nextLength_mono j hle)
    constructor
    · simp only [walks, ← hlen]
      exact sum_map_le _ _ _ (fun j hj => (compare j (List.mem_range.mp hj)).1)
    · intro hlt
      have h0 : 0 < xs.length := by
        have hyes : 0 < ys.length := by
          cases ys with
          | nil => simp [live, trim] at hlt
          | cons _ _ => simp
        omega
      obtain ⟨n, hn⟩ : ∃ n, xs.length = n + 1 := ⟨xs.length - 1, by omega⟩
      have hfront := (compare 0 h0).2 (by
        rw [(child_live r (Nat.le_refl _) 0 h0).1, (child_live r (Nat.le_refl _) 0 h0).2]
        simpa [nextLength] using hlt)
      simp only [walks, ← hlen, hn, List.range_succ_eq_map, List.map_cons, List.sum_cons]
      exact Nat.add_lt_add_of_lt_of_le hfront
        (sum_map_le _ _ _ (fun j hj => (compare j (by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
          have := List.mem_range.mp hk
          omega)).1))

/-- The minimum excluded natural number of the given list. -/
def IsMex (used : List Nat) (x : Nat) : Prop :=
  x ∉ used ∧ ∀ a < x, a ∈ used

/-- Theorem 2 read from left to right. The preceding deficits are stored
in reverse order, so their head is the previous deficit. -/
private def shape (used : List Nat) : List Nat → Prop
  | [] => True
  | [x] => used = [] ∨ used.headD 0 < x ∨
      (x < used.headD 0 ∧ IsMex used x)
  | x :: y :: ys => (used = [] ∨ used.headD 0 < x) ∧ shape (x :: used) (y :: ys)

private def Realizable (m : Nat) (xs : List Nat) : Prop :=
  (∀ x ∈ xs, x < m) ∧ shape [] xs

private theorem mex_unique {used : List Nat} (hx : IsMex used x) (hy : IsMex used y) : x = y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact False.elim (hx.1 (hy.2 _ h))
  · exact h
  · exact False.elim (hy.1 (hx.2 _ h))

private theorem live_cons {xs : List Nat} :
    live b (x :: xs) = if x < b then 1 + live b xs else 0 := by
  by_cases hx : x < b <;> simp [live, trim, hx, Nat.add_comm]

private theorem max_head_eq (xs ys : List Nat)
    (hx : x < m) (hy : y < m) (hb : base < m)
    (h : ∀ b, base < b → b ≤ m → live b (x :: xs) = live b (y :: ys)) :
    max base x = max base y := by
  have reduce (x y : Nat) (xs ys : List Nat) (hy : y < m)
      (hlt : max base x < max base y)
      (h : ∀ b, base < b → b ≤ m → live b (x :: xs) = live b (y :: ys)) : False := by
    have hs : base < max base y := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt
    have hm : max base y ≤ m := Nat.max_le.mpr ⟨Nat.le_of_lt hb, Nat.le_of_lt hy⟩
    have hxy : x < max base y := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hlt
    have hyy : ¬ y < max base y := by omega
    have he := h _ hs hm
    simp [live_cons, hxy, hyy] at he
  rcases Nat.lt_trichotomy (max base x) (max base y) with hlt | he | hgt
  · exact (reduce x y xs ys hy hlt h).elim
  · exact he
  · exact (reduce y x ys xs hx hgt (fun b hb hm => (h b hb hm).symm)).elim

private theorem last_eq (used : List Nat)
    (hx : shape used [x]) (hy : shape used [y])
    (hmax : max (used.headD 0) x = max (used.headD 0) y) : x = y := by
  cases used with
  | nil => simpa using hmax
  | cons p used =>
    simp only [List.headD_cons] at hmax
    simp [shape] at hx hy
    rcases hx with hx | ⟨hx, hmx⟩ <;> rcases hy with hy | ⟨hy, hmy⟩
    · omega
    · omega
    · omega
    · exact mex_unique hmx hmy

private theorem eq_of_live_aux (xs ys used : List Nat)
    (hb : used.headD 0 < m)
    (hx : ∀ x ∈ xs, x < m) (hy : ∀ y ∈ ys, y < m)
    (hxs : shape used xs) (hys : shape used ys)
    (h : ∀ b, used.headD 0 < b → b ≤ m → live b xs = live b ys) : xs = ys := by
  have hlen : xs.length = ys.length := by
    rw [← live_eq_length xs hx, ← live_eq_length ys hy]
    exact h m hb (Nat.le_refl _)
  induction xs generalizing ys used with
  | nil => simpa [eq_comm] using hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hx' : x < m := hx x (by simp)
      have hy' : y < m := hy y (by simp)
      have hm := max_head_eq xs ys hx' hy' hb h
      have htail : xs.length = ys.length := by simpa using hlen
      cases xs with
      | nil =>
        have hy0 : ys = [] := by simpa using htail.symm
        subst ys
        rw [last_eq used hxs hys hm]
      | cons a xs =>
        cases ys with
        | nil => simp at htail
        | cons b ys =>
          have hxp : used.headD 0 ≤ x := by
            rcases hxs.1 with hnil | hlt
            · simp [hnil]
            · exact Nat.le_of_lt hlt
          have hyp : used.headD 0 ≤ y := by
            rcases hys.1 with hnil | hlt
            · simp [hnil]
            · exact Nat.le_of_lt hlt
          have hxy : x = y := by omega
          subst y
          congr 1
          apply ih (b :: ys) (x :: used) hx' (fun z hz => hx z (by simp [hz]))
            (fun z hz => hy z (by simp [hz])) hxs.2 hys.2 _ htail
          intro bound hxb hbm
          have hpb : used.headD 0 < bound := Nat.lt_of_le_of_lt hxp hxb
          have hl := h bound hpb hbm
          simp only [List.headD_cons] at hxb
          simpa [live_cons, hxb] using hl

private theorem eq_of_live (xs ys : List Nat) (hm : 0 < m)
    (hx : Realizable m xs) (hy : Realizable m ys)
    (h : ∀ b, 0 < b → b ≤ m → live b xs = live b ys) : xs = ys :=
  eq_of_live_aux xs ys [] hm hx.1 hy.1 hx.2 hy.2 h

/-- The walk-count prefix and the surviving-prefix lengths determine each other. -/
private theorem walks_prefix_iff (xs ys : List Nat) (k : Nat) (hk : k ≤ m)
    (hx : ∀ x ∈ xs, x < m) (hy : ∀ y ∈ ys, y < m) :
    (∀ t ≤ k, walks m t xs = walks m t ys) ↔
      (∀ s < k, live (m - s) xs = live (m - s) ys) := by
  constructor
  · intro hw
    induction k with
    | zero => simp
    | succ r ih =>
      have hp := ih (by omega) (fun t ht => hw t (by omega))
      intro s hs
      by_cases hsr : s < r
      · exact hp s hsr
      have hsr' : s = r := by omega
      subst s
      rcases Nat.lt_trichotomy (live (m - r) xs) (live (m - r) ys) with hlt | he | hgt
      · have hl := (compare_walks xs ys r (by omega) hx hy hp (Nat.le_of_lt hlt)).2 hlt
        exact False.elim ((Nat.ne_of_lt hl) (hw (r + 1) (Nat.le_refl _)))
      · exact he
      · have hl := (compare_walks ys xs r (by omega) hy hx
          (fun s hs => (hp s hs).symm) (Nat.le_of_lt hgt)).2 hgt
        exact False.elim ((Nat.ne_of_lt hl) (hw (r + 1) (Nat.le_refl _)).symm)
  · intro hl t ht
    cases t with
    | zero => rfl
    | succ r =>
      have hr : r < m := by omega
      have hp s (hs : s < r) := hl s (by omega)
      have he := hl r (by omega)
      exact Nat.le_antisymm (compare_walks xs ys r hr hx hy hp (Nat.le_of_eq he)).1
        (compare_walks ys xs r hr hy hx (fun s hs => (hp s hs).symm) (Nat.le_of_eq he.symm)).1

private def after (used : List Nat) (x : Nat) : Prop :=
  used = [] ∨ used.headD 0 < x

private def terminal (used : List Nat) (x : Nat) : Prop :=
  after used x ∨ (x < used.headD 0 ∧ IsMex used x)

private theorem shape_append (used pre : List Nat) (last : Nat) :
    shape used (pre ++ [last]) ↔
      pre.Pairwise (· < ·) ∧ (∀ x ∈ pre, after used x) ∧
        terminal (pre.reverse ++ used) last := by
  induction pre generalizing used with
  | nil =>
    simp [shape, terminal, after, or_assoc]
  | cons x pre ih =>
    have he : shape used ((x :: pre) ++ [last]) ↔
        after used x ∧ shape (x :: used) (pre ++ [last]) := by
      cases pre <;> rfl
    rw [he, ih, List.pairwise_cons, List.reverse_cons, List.append_assoc]
    change (after used x ∧ pre.Pairwise (· < ·) ∧
        (∀ y ∈ pre, after (x :: used) y) ∧ terminal (pre.reverse ++ x :: used) last) ↔
      ((∀ y ∈ pre, x < y) ∧ pre.Pairwise (· < ·)) ∧
        (∀ y ∈ x :: pre, after used y) ∧ terminal (pre.reverse ++ x :: used) last
    have hx (y : Nat) : after (x :: used) y ↔ x < y := by simp [after]
    constructor
    · rintro ⟨ha, hp, hrest, ht⟩
      have hre y (hy : y ∈ pre) := (hx y).mp (hrest y hy)
      refine ⟨⟨hre, hp⟩, ?_, ht⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ha
      · rcases ha with hnil | hlt
        · exact Or.inl hnil
        · exact Or.inr (Nat.lt_trans hlt (hre y hy))
    · rintro ⟨⟨hle, hp⟩, hall, ht⟩
      refine ⟨hall x (by simp), hp, ?_, ht⟩
      exact fun y hy => (hx y).mpr (hle y hy)

/-- The two nondead alternatives of Theorem 2, together with the dead state. -/
def PaperProfile (m : Nat) (xs : List Nat) : Prop :=
  (∀ x ∈ xs, x < m) ∧
  (xs.Pairwise (· < ·) ∨ ∃ pre p last, xs = (pre ++ [p]) ++ [last] ∧
    (pre ++ [p]).Pairwise (· < ·) ∧ last < p ∧ IsMex (pre ++ [p]) last)

private theorem mex_reverse (xs : List Nat) (a : Nat) :
    IsMex xs.reverse a ↔ IsMex xs a := by simp [IsMex]

private theorem realizable_iff_paperProfile (xs : List Nat) :
    Realizable m xs ↔ PaperProfile m xs := by
  unfold Realizable PaperProfile
  apply and_congr_right
  intro _
  rcases List.eq_nil_or_concat xs with rfl | ⟨pre, last, rfl⟩
  · simp [shape]
  simp only [List.concat_eq_append]
  rw [shape_append]
  simp only [List.append_nil]
  rcases List.eq_nil_or_concat pre with rfl | ⟨pre, p, rfl⟩
  · simp [terminal, after]
  simp only [List.concat_eq_append]
  have hterm : terminal (pre ++ [p]).reverse last ↔
      p < last ∨ (last < p ∧ IsMex (pre ++ [p]) last) := by
    rw [terminal, after, mex_reverse, List.reverse_append]
    simp
  rw [hterm]
  simp only [after, true_or, implies_true, true_and]
  have happ : ((pre ++ [p]) ++ [last]).Pairwise (· < ·) ↔
      (pre ++ [p]).Pairwise (· < ·) ∧ p < last := by
    rw [List.pairwise_append]
    simp only [List.pairwise_singleton, true_and, List.mem_singleton, forall_eq]
    constructor
    · rintro ⟨hp, hall⟩
      exact ⟨hp, hall p (by simp)⟩
    · rintro ⟨hp, hlt⟩
      refine ⟨hp, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · rw [List.pairwise_append] at hp
        exact Nat.lt_trans (hp.2.2 x hx p (by simp)) hlt
      · simpa using (show x = p from List.mem_singleton.mp hx) ▸ hlt
  rw [happ]
  constructor
  · rintro ⟨hp, hlt | ⟨hlt, hm⟩⟩
    · exact Or.inl ⟨hp, hlt⟩
    · exact Or.inr ⟨pre, p, last, rfl, hp, hlt, hm⟩
  · rintro (⟨hp, hlt⟩ | ⟨qs, q, z, he, hp, hlt, hm⟩)
    · exact ⟨hp, Or.inl hlt⟩
    · have hlen : (pre ++ [p]).length = (qs ++ [q]).length := by
        simpa using congrArg List.length he
      have hpq : pre ++ [p] = qs ++ [q] := (List.append_inj he hlen).1
      have hlz : last = z := by simpa using congrArg List.getLast? he
      have hq : p = q := by simpa using congrArg List.getLast? hpq
      subst q z
      rw [hpq]
      exact ⟨hp, Or.inr ⟨hlt, hm⟩⟩

/-- Definition 4 uses trimming at the first deficit equal to m. -/
def paperChild (m j : Nat) (xs : List Nat) : List Nat :=
  (if j = 0 then 0 :: xs.map (· + 1) else (xs.take j).map (· + 1) ++ [0]).takeWhile
    (fun x => x ≠ m)

private theorem trim_eq_paper (xs : List Nat) (h : ∀ x ∈ xs, x ≤ m) :
    trim m xs = xs.takeWhile (fun x => x ≠ m) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≤ m := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    by_cases hxm : x = m
    · subst x
      simp [trim]
    · have hlt : x < m := by omega
      simp [trim, hlt, hxm, show xs.takeWhile (fun x => x < m) =
        xs.takeWhile (fun x => x ≠ m) from ht]

private theorem child_eq_paperChild (xs : List Nat) (h : ∀ x ∈ xs, x < m) :
    child m j xs = paperChild m j xs := by
  apply trim_eq_paper
  intro x hx
  by_cases hj : j = 0
  · simp only [hj, ite_true, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact Nat.zero_le _
    · exact h y hy
  · simp only [hj, ite_false, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · exact h y (List.mem_of_mem_take hy)
    · exact Nat.zero_le _

/-- Counts insertion walks, including one empty walk from every state. -/
def paperWalks (m : Nat) : Nat → List Nat → Nat
  | 0, _ => 1
  | t + 1, xs => ((List.range xs.length).map (fun j => paperWalks m t (paperChild m j xs))).sum

private theorem walks_eq_paperWalks (t : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < m) :
    walks m t xs = paperWalks m t xs := by
  induction t generalizing xs with
  | zero => rfl
  | succ t ih =>
    simp only [walks, paperWalks]
    congr 1
    apply List.map_congr_left
    intro j _
    rw [← child_eq_paperChild xs h]
    exact ih _ (child_valid xs)

theorem paper_walks_prefix_iff (xs ys : List Nat) (k : Nat) (hk : k ≤ m)
    (hx : PaperProfile m xs) (hy : PaperProfile m ys) :
    (∀ t ≤ k, paperWalks m t xs = paperWalks m t ys) ↔
      (∀ s < k, live (m - s) xs = live (m - s) ys) := by
  simpa only [walks_eq_paperWalks _ xs hx.1, walks_eq_paperWalks _ ys hy.1] using
    walks_prefix_iff xs ys k hk hx.1 hy.1

/-- Walk counts through the adjacency radius determine the entire source profile. -/
theorem paper_bounded_equivalence_iff (xs ys : List Nat) (hm : 0 < m)
    (hx : PaperProfile m xs) (hy : PaperProfile m ys) :
    (∀ t ≤ m, paperWalks m t xs = paperWalks m t ys) ↔ xs = ys := by
  constructor
  · intro h
    apply eq_of_live xs ys hm ((realizable_iff_paperProfile xs).mpr hx)
      ((realizable_iff_paperProfile ys).mpr hy)
    intro b hb hbm
    have he := (paper_walks_prefix_iff xs ys m (Nat.le_refl _) hx hy).mp h (m - b) (by omega)
    have hb' : m - (m - b) = b := by omega
    rwa [hb'] at he
  · rintro rfl _ _
    rfl

/-- The horizon m is attained by the singleton deficits 1 and 0 for m ≥ 2. -/
theorem paper_sharp (hm : 1 < m) :
    PaperProfile m [1] ∧ PaperProfile m [0] ∧
    (∀ t < m, paperWalks m t [1] = paperWalks m t [0]) ∧
    paperWalks m m [1] < paperWalks m m [0] := by
  have hm0 : 0 < m := by omega
  have hx : PaperProfile m [1] := by simp [PaperProfile, hm]
  have hy : PaperProfile m [0] := by simp [PaperProfile, hm0]
  have hlive (s : Nat) (hs : s + 1 < m) : live (m - s) [1] = live (m - s) [0] := by
    have h1 : 1 < m - s := by omega
    have h0 : 0 < m - s := by omega
    simp [live, trim, h1, h0]
  refine ⟨hx, hy, ?_, ?_⟩
  · intro t ht
    rw [← walks_eq_paperWalks t [1] hx.1, ← walks_eq_paperWalks t [0] hy.1]
    cases t with
    | zero => rfl
    | succ r =>
      exact Nat.le_antisymm
        (compare_walks [1] [0] r (by omega) hx.1 hy.1
          (fun s hs => hlive s (by omega)) (Nat.le_of_eq (hlive r ht))).1
        (compare_walks [0] [1] r (by omega) hy.1 hx.1
          (fun s hs => (hlive s (by omega)).symm) (Nat.le_of_eq (hlive r ht).symm)).1
  · rw [← walks_eq_paperWalks m [1] hx.1, ← walks_eq_paperWalks m [0] hy.1]
    obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hlt : live (m - r) [1] < live (m - r) [0] := by
      have hs : m - r = 1 := by omega
      simp [hs, live, trim]
    have hw := (compare_walks [1] [0] r (by omega) hx.1 hy.1
      (fun s hs => hlive s (by omega)) (Nat.le_of_lt hlt)).2 hlt
    simpa only [← hr] using hw

end D5.S3.Combinatorics.Nadler.NadlerProfiles
