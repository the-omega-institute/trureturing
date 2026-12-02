/- GID: D5/S3/Combinatorics/BigDescents/SkewAvoidance
   generality: G
   mirror-B: none(waiver:covered-by-big-descent-distribution-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weighted-composition distribution for avoiders of 132 and 213. -/

import D5.S3.Combinatorics.BigDescents.IncBlocksBigDescents
import D5.S3.Combinatorics.Nonnesting.NonnestingBasicRoyalIncConverse
import D5.S3.Combinatorics.BigDescents.WeightedCompositions

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.BigDescents

open D5.S3.Combinatorics.Nonnesting
open NonnestingBasicRoyalIncBlocks

/-- The skew block word is a permutation of the full interval of values. -/
private theorem incBlocks_perm (n : ℕ) (ks : List ℕ) (hsum : ks.sum = n) :
    (incBlocks n ks).Perm (List.range' 1 n) := by
  induction ks generalizing n with
  | nil =>
    have hn : n = 0 := by simpa using hsum.symm
    simp [incBlocks, hn]
  | cons k ks ih =>
    have htail : ks.sum = n - k := by
      simp only [List.sum_cons] at hsum
      omega
    have hsplit : n - k + k = n := by
      simp only [List.sum_cons] at hsum
      omega
    have hrange : List.range' 1 (n - k) ++ List.range' (n - k + 1) k =
        List.range' 1 n := by
      simpa [hsplit, Nat.add_comm] using
        (List.range'_append_1 (s := 1) (m := n - k) (n := k))
    change (List.range' (n - k + 1) k ++ incBlocks (n - k) ks).Perm (List.range' 1 n)
    exact ((ih (n - k) htail).append_left _).trans (hrange ▸ List.perm_append_comm)

/-- The first value determines the first positive part and the tail determines the remaining parts. -/
private theorem incBlocks_unique (n : ℕ) (ks ls : List ℕ)
    (hkpos : ∀ k ∈ ks, 0 < k) (hlpos : ∀ l ∈ ls, 0 < l)
    (hksum : ks.sum = n) (hlsum : ls.sum = n)
    (heq : incBlocks n ks = incBlocks n ls) : ks = ls := by
  induction ks generalizing n ls with
  | nil =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      have hl := hlpos l (by simp)
      simp only [List.sum_nil, List.sum_cons] at hksum hlsum
      omega
  | cons k ks ih =>
    have hk := hkpos k (by simp)
    cases ls with
    | nil =>
      simp only [List.sum_nil, List.sum_cons] at hksum hlsum
      omega
    | cons l ls =>
      have hl := hlpos l (by simp)
      simp only [List.sum_cons] at hksum hlsum
      have hhead := congrArg List.head? heq
      simp only [incBlocks, List.head?_append, List.head?_range', Nat.ne_of_gt hk,
        Nat.ne_of_gt hl, ↓reduceIte, Option.some_or, Option.some.injEq] at hhead
      have hkl : k = l := by omega
      subst l
      change List.range' (n - k + 1) k ++ incBlocks (n - k) ks =
        List.range' (n - k + 1) k ++ incBlocks (n - k) ls at heq
      exact congrArg (k :: ·) (ih (n - k) ls
        (fun j hj => hkpos j (List.mem_cons_of_mem _ hj))
        (fun j hj => hlpos j (List.mem_cons_of_mem _ hj))
        (by omega) (by omega) (List.append_cancel_left heq))

private theorem occurs123_iff_triple (p : List ℕ) :
    NonnestingDefs.Occurs [1, 2, 3] p ↔
      ∃ a b c : ℕ, a < b ∧ b < c ∧ [a, b, c].Sublist p := by
  constructor
  · rintro ⟨x, hx, _, hsub, _⟩
    exact ⟨x 1, x 2, x 3, hx 1 (by decide) (by decide),
      hx 2 (by decide) (by decide), hsub⟩
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    let x : ℕ → ℕ := fun i => if i = 1 then a else if i = 2 then b else c
    refine ⟨x, ?_, ?_, ?_, by simp⟩
    · intro i hi hlt
      have : i = 1 ∨ i = 2 := by
        change i < 3 at hlt
        omega
      rcases this with rfl | rfl
      · simpa [x] using hab
      · simpa [x] using hbc
    · intro i hi hle
      have : i = 1 ∨ i = 2 ∨ i = 3 := by
        change i ≤ 3 at hle
        omega
      rcases this with rfl | rfl | rfl <;> apply hsub.subset <;> simp [x]
    · change [x 1, x 2, x 3].Sublist p
      simpa [x] using hsub

private theorem le_of_mem_incBlocks (n : ℕ) (ks : List ℕ) (hsum : ks.sum = n)
    {v : ℕ} (hv : v ∈ incBlocks n ks) : v ≤ n := by
  induction ks generalizing n with
  | nil => simp [incBlocks] at hv
  | cons k ks ih =>
    have htail : ks.sum = n - k := by
      simp only [List.sum_cons] at hsum
      omega
    rcases List.mem_append.mp hv with hv | hv
    · have hrange := List.mem_range'_1.mp hv
      simp only [List.sum_cons] at hsum
      omega
    · exact (ih (n - k) htail hv).trans (Nat.sub_le n k)

/-- A strictly increasing subsequence cannot meet both sides of a skew cut. -/
private theorem increasing_sublist_skew {xs left right : List ℕ}
    (hxs : xs.Pairwise (· < ·)) (hsub : xs.Sublist (left ++ right))
    (hcut : ∀ a ∈ left, ∀ b ∈ right, b < a) :
    xs.Sublist left ∨ xs.Sublist right := by
  obtain ⟨front, suffix, rfl, hprefix, hsuffix⟩ := List.sublist_append_iff.mp hsub
  cases front with
  | nil => exact Or.inr hsuffix
  | cons a front =>
    cases suffix with
    | nil => exact Or.inl (by simpa using hprefix)
    | cons b suffix =>
      have hab := (List.pairwise_append.mp hxs).2.2 a (by simp) b (by simp)
      have hba := hcut a (hprefix.subset (by simp)) b (hsuffix.subset (by simp))
      exact (Nat.lt_asymm hab hba).elim

/-- A positive composition produces a permutation avoiding 123 exactly when
every part has size at most two. -/
private theorem incBlocks_avoids123_iff (n : ℕ) (ks : List ℕ)
    (hpos : ∀ k ∈ ks, 0 < k) (hsum : ks.sum = n) :
    (¬ NonnestingDefs.Occurs [1, 2, 3] (incBlocks n ks)) ↔ ∀ k ∈ ks, k ≤ 2 := by
  induction ks generalizing n with
  | nil => simp [incBlocks, occurs123_iff_triple]
  | cons k ks ih =>
    have htail : ks.sum = n - k := by
      simp only [List.sum_cons] at hsum
      omega
    have hpos_tail : ∀ l ∈ ks, 0 < l := fun l hl => hpos l (List.mem_cons_of_mem k hl)
    have tail_iff := ih (n - k) hpos_tail htail
    constructor
    · intro havoid
      have hshort : k ≤ 2 := by
        by_contra hlong
        obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
        let start := n - k + 1
        have hprefix : [start, start + 1, start + 2].Sublist (List.range' start k) := by
          rw [hm]
          simpa only [List.range'_succ, Nat.add_assoc, Nat.reduceAdd, List.cons_append, List.nil_append] using
            List.sublist_append_left [start, start + 1, start + 2]
              (List.range' (start + 3) m)
        exact havoid ((occurs123_iff_triple _).mpr
          ⟨start, start + 1, start + 2, by omega, by omega,
            List.sublist_append_of_sublist_left hprefix⟩)
      have htailAvoid : ¬ NonnestingDefs.Occurs [1, 2, 3] (incBlocks (n - k) ks) := by
        intro hocc
        obtain ⟨a, b, c, hab, hbc, hsub⟩ := (occurs123_iff_triple _).mp hocc
        exact havoid ((occurs123_iff_triple _).mpr
          ⟨a, b, c, hab, hbc, List.sublist_append_of_sublist_right hsub⟩)
      simpa only [List.forall_mem_cons] using And.intro hshort (tail_iff.mp htailAvoid)
    · intro hshort hocc
      obtain ⟨a, b, c, hab, hbc, hsub⟩ := (occurs123_iff_triple _).mp hocc
      have hinc : [a, b, c].Pairwise (· < ·) := by
        simp [hab, hbc, hab.trans hbc]
      have hcut : ∀ u ∈ List.range' (n - k + 1) k, ∀ v ∈ incBlocks (n - k) ks, v < u := by
        intro u hu v hv
        have hlo := (List.mem_range'_1.mp hu).1
        have hhi := le_of_mem_incBlocks (n - k) ks htail hv
        omega
      rcases increasing_sublist_skew hinc hsub hcut with hleft | hright
      · have hlen := hleft.length_le
        have hk := hshort k (by simp)
        simp only [List.length_cons, List.length_nil, List.length_range'] at hlen
        omega
      · exact (tail_iff.mpr (fun l hl => hshort l (List.mem_cons_of_mem k hl)))
          ((occurs123_iff_triple _).mpr ⟨a, b, c, hab, hbc, hright⟩)


private theorem tail_sum {n k : ℕ} {ks : List ℕ} (hsum : (k :: ks).sum = n) :
    ks.sum = n - k := by
  simp only [List.sum_cons] at hsum
  omega

private theorem lower_values {n k : ℕ} {ks : List ℕ} (hsum : ks.sum = n - k)
    {a b : ℕ} (ha : a ∈ List.range' (n - k + 1) k) (hb : b ∈ incBlocks (n - k) ks) :
    b < a := by
  have low := (List.mem_range'_1.mp ha).1
  have high := (List.mem_range'_1.mp ((incBlocks_perm _ _ hsum).mem_iff.mp hb)).2
  omega

private theorem mem_incBlocks_of_pos {n k : ℕ} {ks : List ℕ}
    (hk : 0 < k) : n - k + 1 ∈ incBlocks n (k :: ks) := by
  apply List.mem_append_left
  exact List.mem_range'_1.mpr ⟨by omega, by omega⟩

private theorem mem_range_start (start k : ℕ) (hk : 0 < k) :
    start ∈ List.range' start k :=
  List.mem_range'_1.mpr ⟨Nat.le_refl _, by omega⟩

private theorem range_increasing_pair_iff (start k : ℕ) :
    (∃ a b : ℕ, a < b ∧ [a, b].Sublist (List.range' start k)) ↔ 1 < k := by
  constructor
  · rintro ⟨a, b, _, hsub⟩
    have hlen := hsub.length_le
    simp only [List.length_cons, List.length_nil, List.length_range'] at hlen
    omega
  · intro hk
    have hsub : (List.range' start 2).Sublist (List.range' start k) :=
      List.range'_sublist_right.mpr (by omega)
    exact ⟨start, start + 1, by omega, by
      simpa only [List.range'_succ, List.range'_zero] using hsub⟩

private theorem range_pair_increases {a b start k : ℕ}
    (hsub : [a, b].Sublist (List.range' start k)) : a < b := by
  simpa using (List.pairwise_lt_range' 1).sublist hsub

private theorem pair_sublist_append {α : Type*} {a b : α} {left right : List α}
    (hsub : [a, b].Sublist (left ++ right)) :
    [a, b].Sublist left ∨ (a ∈ left ∧ b ∈ right) ∨ [a, b].Sublist right := by
  obtain ⟨front, back, heq, hfront, hback⟩ := List.sublist_append_iff.mp hsub
  rcases List.cons_eq_append_iff.mp heq with ⟨rfl, rfl⟩ | ⟨front, rfl, hrest⟩
  · exact Or.inr (Or.inr hback)
  rcases List.cons_eq_append_iff.mp hrest with ⟨rfl, rfl⟩ | ⟨front, rfl, hnil⟩
  · exact Or.inr (Or.inl ⟨List.singleton_sublist.mp hfront, List.singleton_sublist.mp hback⟩)
  obtain ⟨rfl, rfl⟩ := List.nil_eq_append_iff.mp hnil
  exact Or.inl hfront

private theorem triple_sublist_append {α : Type*} {a b c : α} {left right : List α}
    (hsub : [a, b, c].Sublist (left ++ right)) :
    [a, b, c].Sublist left ∨ ([a, b].Sublist left ∧ c ∈ right) ∨
      (a ∈ left ∧ [b, c].Sublist right) ∨ [a, b, c].Sublist right := by
  obtain ⟨front, back, heq, hfront, hback⟩ := List.sublist_append_iff.mp hsub
  rcases List.cons_eq_append_iff.mp heq with ⟨rfl, rfl⟩ | ⟨front, rfl, hrest⟩
  · exact Or.inr (Or.inr (Or.inr hback))
  rcases List.cons_eq_append_iff.mp hrest with ⟨rfl, rfl⟩ | ⟨front, rfl, hrest'⟩
  · exact Or.inr (Or.inr (Or.inl ⟨List.singleton_sublist.mp hfront, hback⟩))
  rcases List.cons_eq_append_iff.mp hrest' with ⟨rfl, rfl⟩ | ⟨front, rfl, hnil⟩
  · exact Or.inr (Or.inl ⟨hfront, List.singleton_sublist.mp hback⟩)
  obtain ⟨rfl, rfl⟩ := List.nil_eq_append_iff.mp hnil
  exact Or.inl hfront

private theorem incBlocks_ascending_pair_iff (n : ℕ) (ks : List ℕ) (hsum : ks.sum = n) :
    (∃ a b : ℕ, a < b ∧ [a, b].Sublist (incBlocks n ks)) ↔ ∃ k ∈ ks, 1 < k := by
  induction ks generalizing n with
  | nil => simp [incBlocks]
  | cons k ks ih =>
    have htail := tail_sum hsum
    constructor
    · rintro ⟨a, b, hab, hsub⟩
      rcases pair_sublist_append hsub with hleft | ⟨ha, hb⟩ | hright
      · exact ⟨k, by simp, (range_increasing_pair_iff _ _).mp ⟨a, b, hab, hleft⟩⟩
      · exact (Nat.lt_asymm hab (lower_values htail ha hb)).elim
      · obtain ⟨l, hl, hlarge⟩ := (ih _ htail).mp ⟨a, b, hab, hright⟩
        exact ⟨l, List.mem_cons_of_mem _ hl, hlarge⟩
    · rintro ⟨l, hl, hlarge⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · obtain ⟨a, b, hab, hsub⟩ := (range_increasing_pair_iff (n - l + 1) l).mpr hlarge
        exact ⟨a, b, hab, List.sublist_append_of_sublist_left hsub⟩
      · obtain ⟨a, b, hab, hsub⟩ := (ih _ htail).mpr ⟨l, hl, hlarge⟩
        exact ⟨a, b, hab, List.sublist_append_of_sublist_right hsub⟩

private theorem incBlocks_descending_pair_iff (n : ℕ) (ks : List ℕ)
    (hpos : ∀ k ∈ ks, 0 < k) (hsum : ks.sum = n) :
    (∃ a b : ℕ, b < a ∧ [a, b].Sublist (incBlocks n ks)) ↔ 2 ≤ ks.length := by
  cases ks with
  | nil => simp [incBlocks]
  | cons k ks =>
    have htail := tail_sum hsum
    constructor
    · rintro ⟨a, b, hab, hsub⟩
      rcases pair_sublist_append hsub with hleft | ⟨_, hb⟩ | hright
      · exact (Nat.lt_asymm hab (range_pair_increases hleft)).elim
      · cases ks with
        | nil => simp [incBlocks] at hb
        | cons l ls => simp
      · cases ks with
        | nil => simp [incBlocks] at hright
        | cons l ls => simp
    · intro hlength
      cases ks with
      | nil => simp at hlength
      | cons l ls =>
        let a := n - k + 1
        let b := n - k - l + 1
        have ha : a ∈ List.range' (n - k + 1) k :=
          mem_range_start _ _ (hpos k (by simp))
        have hb : b ∈ incBlocks (n - k) (l :: ls) :=
          mem_incBlocks_of_pos (hpos l (by simp))
        exact ⟨a, b, lower_values htail ha hb,
          (List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)⟩

private def rankValues (a b c : ℕ) (i : ℕ) : ℕ :=
  if i = 1 then a else if i = 2 then b else c

private theorem occurs_iff_values (pattern p : List ℕ)
    (hletters : NonnestingDefs.letters pattern = 3)
    (hmem : ∀ i, 1 ≤ i → i ≤ 3 → i ∈ pattern)
    (hbound : ∀ i ∈ pattern, 1 ≤ i ∧ i ≤ 3) :
    NonnestingDefs.Occurs pattern p ↔
      ∃ a b c : ℕ, a < b ∧ b < c ∧ (pattern.map (rankValues a b c)).Sublist p := by
  unfold NonnestingDefs.Occurs D5.S3.Combinatorics.ArrowWilfDefs.Contains
  rw [hletters]
  constructor
  · rintro ⟨x, hlt, _, hsub, _⟩
    refine ⟨x 1, x 2, x 3, hlt 1 (by decide) (by decide), hlt 2 (by decide) (by decide), ?_⟩
    have heq : pattern.map (rankValues (x 1) (x 2) (x 3)) = pattern.map x := by
      apply List.map_congr_left
      intro i hi
      have hi' := hbound i hi
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    rw [heq]
    exact hsub
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    refine ⟨rankValues a b c, ?_, ?_, hsub, by simp⟩
    · intro i hi hlt
      have : i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl
      · exact hab
      · exact hbc
    · intro i hi hle
      exact hsub.subset (List.mem_map.mpr ⟨i, hmem i hi hle, rfl⟩)

private theorem occurs321_iff_triple (p : List ℕ) :
    NonnestingDefs.Occurs [3, 2, 1] p ↔
      ∃ a b c : ℕ, b < a ∧ c < b ∧ [a, b, c].Sublist p := by
  rw [occurs_iff_values _ _ (by decide) (by simp; omega) (by simp)]
  simp only [List.map_cons, List.map_nil, rankValues, Nat.reduceEqDiff, ↓reduceIte]
  constructor
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    exact ⟨c, b, a, hbc, hab, hsub⟩
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    exact ⟨c, b, a, hbc, hab, hsub⟩

private theorem occurs312_iff_triple (p : List ℕ) :
    NonnestingDefs.Occurs [3, 1, 2] p ↔
      ∃ a b c : ℕ, b < c ∧ c < a ∧ [a, b, c].Sublist p := by
  rw [occurs_iff_values _ _ (by decide) (by simp; omega) (by simp)]
  simp only [List.map_cons, List.map_nil, rankValues, Nat.reduceEqDiff, ↓reduceIte]
  constructor
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    exact ⟨c, a, b, hab, hbc, hsub⟩
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    exact ⟨b, c, a, hab, hbc, hsub⟩

private theorem occurs231_iff_triple (p : List ℕ) :
    NonnestingDefs.Occurs [2, 3, 1] p ↔
      ∃ a b c : ℕ, c < a ∧ a < b ∧ [a, b, c].Sublist p := by
  rw [occurs_iff_values _ _ (by decide) (by simp; omega) (by simp)]
  simp only [List.map_cons, List.map_nil, rankValues, Nat.reduceEqDiff, ↓reduceIte]
  constructor
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    exact ⟨b, c, a, hab, hbc, hsub⟩
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    exact ⟨c, a, b, hab, hbc, hsub⟩

private theorem incBlocks_occurs321_iff (n : ℕ) (ks : List ℕ)
    (hpos : ∀ k ∈ ks, 0 < k) (hsum : ks.sum = n) :
    NonnestingDefs.Occurs [3, 2, 1] (incBlocks n ks) ↔ 3 ≤ ks.length := by
  induction ks generalizing n with
  | nil => simp [incBlocks, occurs321_iff_triple]
  | cons k ks ih =>
    have htail := tail_sum hsum
    have hpos_tail : ∀ l ∈ ks, 0 < l := fun l hl => hpos l (List.mem_cons_of_mem _ hl)
    rw [occurs321_iff_triple]
    constructor
    · rintro ⟨a, b, c, hab, hbc, hsub⟩
      rcases triple_sublist_append hsub with hleft | ⟨hleft, _⟩ | ⟨_, hright⟩ | hright
      · have := range_pair_increases ((List.sublist_append_left [a, b] [c]).trans hleft)
        omega
      · have := range_pair_increases hleft
        omega
      · have := (incBlocks_descending_pair_iff _ _ hpos_tail htail).mp ⟨b, c, hbc, hright⟩
        simp only [List.length_cons]
        omega
      · have := (ih _ hpos_tail htail).mp ((occurs321_iff_triple _).mpr
          ⟨a, b, c, hab, hbc, hright⟩)
        simp only [List.length_cons]
        omega
    · intro hlength
      have htwo : 2 ≤ ks.length := by simp only [List.length_cons] at hlength; omega
      obtain ⟨b, c, hbc, hsub⟩ := (incBlocks_descending_pair_iff _ _ hpos_tail htail).mpr htwo
      let a := n - k + 1
      have ha : a ∈ List.range' (n - k + 1) k :=
        mem_range_start _ _ (hpos k (by simp))
      exact ⟨a, b, c, lower_values htail ha (hsub.subset (by simp)), hbc,
        (List.singleton_sublist.mpr ha).append hsub⟩

/-- A decreasing triple needs three distinct blocks. -/
private theorem incBlocks_avoids321_iff (n : ℕ) (ks : List ℕ)
    (hpos : ∀ k ∈ ks, 0 < k) (hsum : ks.sum = n) :
    (¬ NonnestingDefs.Occurs [3, 2, 1] (incBlocks n ks)) ↔ ks.length ≤ 2 := by
  rw [incBlocks_occurs321_iff _ _ hpos hsum]
  omega

/-- A 312 uses a preceding block and two entries from a later block. -/
private theorem incBlocks_avoids312_iff (n : ℕ) (ks : List ℕ)
    (hpos : ∀ k ∈ ks, 0 < k) (hsum : ks.sum = n) :
    (¬ NonnestingDefs.Occurs [3, 1, 2] (incBlocks n ks)) ↔ ∀ k ∈ ks.tail, k = 1 := by
  induction ks generalizing n with
  | nil => simp [incBlocks, occurs312_iff_triple]
  | cons k ks ih =>
    have htail := tail_sum hsum
    have hpos_tail : ∀ l ∈ ks, 0 < l := fun l hl => hpos l (List.mem_cons_of_mem _ hl)
    rw [occurs312_iff_triple]
    change (¬ ∃ a b c : ℕ, b < c ∧ c < a ∧
      [a, b, c].Sublist (incBlocks n (k :: ks))) ↔ ∀ l ∈ ks, l = 1
    constructor
    · intro havoid l hl
      by_contra hne
      have hlpos := hpos_tail l hl
      obtain ⟨b, c, hbc, hsub⟩ := (incBlocks_ascending_pair_iff _ _ htail).mpr
        ⟨l, hl, by omega⟩
      let a := n - k + 1
      have ha : a ∈ List.range' (n - k + 1) k :=
        mem_range_start _ _ (hpos k (by simp))
      exact havoid ⟨a, b, c, hbc, lower_values htail ha (hsub.subset (by simp)),
        (List.singleton_sublist.mpr ha).append hsub⟩
    · rintro hall ⟨a, b, c, hbc, hca, hsub⟩
      rcases triple_sublist_append hsub with hleft | ⟨hleft, hc⟩ | ⟨_, hright⟩ | hright
      · have hac : [a, c].Sublist [a, b, c] := ((List.Sublist.refl [c]).cons b).cons_cons a
        have := range_pair_increases (hac.trans hleft)
        omega
      · have hcb := lower_values htail (hleft.subset (by simp : b ∈ [a, b])) hc
        omega
      · obtain ⟨l, hl, hlarge⟩ := (incBlocks_ascending_pair_iff _ _ htail).mp
          ⟨b, c, hbc, hright⟩
        simp [hall l hl] at hlarge
      · have havoid := (ih _ hpos_tail htail).mpr
          (fun l hl => hall l (List.tail_sublist ks |>.subset hl))
        exact havoid ((occurs312_iff_triple _).mpr ⟨a, b, c, hbc, hca, hright⟩)

/-- A 231 uses two entries from a block that has a successor. -/
private theorem incBlocks_avoids231_iff (n : ℕ) (ks : List ℕ)
    (hpos : ∀ k ∈ ks, 0 < k) (hsum : ks.sum = n) :
    (¬ NonnestingDefs.Occurs [2, 3, 1] (incBlocks n ks)) ↔ ∀ k ∈ ks.dropLast, k = 1 := by
  induction ks generalizing n with
  | nil => simp [incBlocks, occurs231_iff_triple]
  | cons k ks ih =>
    rw [occurs231_iff_triple]
    have htail := tail_sum hsum
    have hpos_tail : ∀ l ∈ ks, 0 < l := fun l hl => hpos l (List.mem_cons_of_mem _ hl)
    constructor
    · intro havoid
      cases ks with
      | nil => simp
      | cons l ls =>
        simp only [List.dropLast_cons_cons, List.forall_mem_cons]
        constructor
        · by_contra hne
          have hk := hpos k (by simp)
          obtain ⟨a, b, hab, hsub⟩ := (range_increasing_pair_iff (n - k + 1) k).mpr (by omega)
          let c := n - k - l + 1
          have hc : c ∈ incBlocks (n - k) (l :: ls) :=
            mem_incBlocks_of_pos (hpos_tail l (by simp))
          exact havoid ⟨a, b, c, lower_values htail (hsub.subset (by simp)) hc, hab,
            hsub.append (List.singleton_sublist.mpr hc)⟩
        · apply (ih _ hpos_tail htail).mp
          rw [occurs231_iff_triple]
          rintro ⟨a, b, c, hca, hab, hsub⟩
          exact havoid ⟨a, b, c, hca, hab, List.sublist_append_of_sublist_right hsub⟩
    · rintro hall ⟨a, b, c, hca, hab, hsub⟩
      rcases triple_sublist_append hsub with hleft | ⟨hleft, hc⟩ | ⟨ha, hright⟩ | hright
      · have := range_pair_increases ((List.sublist_append_right [a] [b, c]).trans hleft)
        omega
      · cases ks with
        | nil => simp [incBlocks] at hc
        | cons l ls =>
          have hk := hall k (by simp)
          have hlarge := (range_increasing_pair_iff _ _).mp ⟨a, b, hab, hleft⟩
          omega
      · have hba := lower_values htail ha (hright.subset (by simp : b ∈ [b, c]))
        omega
      · have havoid := (ih _ hpos_tail htail).mpr
          (fun l hl => hall l (by
            cases ks with
            | nil => simp at hl
            | cons k' ks' => exact List.mem_cons_of_mem _ hl))
        exact havoid ((occurs231_iff_triple _).mpr ⟨a, b, c, hca, hab, hright⟩)

private theorem all_tail_singletons_iff (ks : List ℕ) :
    (∀ k ∈ ks.tail, k = 1) ↔ ∀ i (hi : i < ks.length), 0 < i → ks[i] = 1 := by
  constructor
  · intro h i hi hfirst
    have htail : i - 1 < ks.tail.length := by simp only [List.length_tail]; omega
    have hval := h ks.tail[i - 1] (List.getElem_mem htail)
    simpa only [List.getElem_tail, show i - 1 + 1 = i by omega] using hval
  · intro h k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    have hi' : i + 1 < ks.length := by simp only [List.length_tail] at hi; omega
    simpa only [List.getElem_tail] using h (i + 1) hi' (by omega)

private theorem all_before_last_singletons_iff (ks : List ℕ) :
    (∀ k ∈ ks.dropLast, k = 1) ↔ ∀ i (hi : i < ks.length), i + 1 < ks.length → ks[i] = 1 := by
  constructor
  · intro h i hi hlast
    have hdrop : i < ks.dropLast.length := by simp only [List.length_dropLast]; omega
    exact (List.getElem_dropLast hdrop).symm.trans (h ks.dropLast[i] (List.getElem_mem hdrop))
  · intro h k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    have hi' : i + 1 < ks.length := by simp only [List.length_dropLast] at hi; omega
    simpa only [List.getElem_dropLast] using h i (by omega) hi'

/-- Membership in the permutation fibre is exactly the weighted composition condition. -/
private theorem incBlocks_caseC_mem_iff (n k : ℕ) (patterns : List (List ℕ)) (ks : List ℕ)
    (hpatterns : ∀ p ∈ patterns,
      p ∈ [[1, 3, 2], [2, 1, 3], [3, 2, 1], [1, 2, 3], [3, 1, 2], [2, 3, 1]])
    (hpos : ∀ j ∈ ks, 0 < j) (hsum : ks.sum = n) :
    ((incBlocks n ks).Perm (List.range' 1 n) ∧
      (∀ p ∈ patterns, ¬ NonnestingDefs.Occurs p (incBlocks n ks)) ∧
      (incBlocks n ks).consecutivePairs.countP (fun p => decide (p.2 + 1 < p.1)) = k) ↔
      caseCValid (patterns.contains [3, 2, 1]) (patterns.contains [1, 2, 3])
        (patterns.contains [3, 1, 2]) (patterns.contains [2, 3, 1]) n k ks := by
  have base := NonnestingBasicRoyalIncConverse.incBlocks_avoids n ks hpos hsum
  have h321 := incBlocks_avoids321_iff n ks hpos hsum
  have h123 := incBlocks_avoids123_iff n ks hpos hsum
  have h312 := (incBlocks_avoids312_iff n ks hpos hsum).trans (all_tail_singletons_iff ks)
  have h231 := (incBlocks_avoids231_iff n ks hpos hsum).trans (all_before_last_singletons_iff ks)
  simp only [caseCValid, List.contains_iff_mem]
  rw [← incBlocks_big_descents n ks hpos hsum]
  constructor
  · rintro ⟨_, hav, hstat⟩
    exact ⟨hpos, hsum, fun hm => h321.mp (hav _ hm), fun hm => h123.mp (hav _ hm),
      fun i hi hm => h312.mp (hav _ hm) i hi, fun i hi hm => h231.mp (hav _ hm) i hi,
      hstat⟩
  · rintro ⟨_, _, hv321, hv123, hv312, hv231, hstat⟩
    refine ⟨incBlocks_perm n ks hsum, ?_, hstat⟩
    intro p hp
    have hm := hpatterns p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact base.1
    · exact base.2
    · exact h321.mpr (hv321 hp)
    · exact h123.mpr (hv123 hp)
    · exact h312.mpr (fun i hi => hv312 i hi hp)
    · exact h231.mpr (fun i hi => hv231 i hi hp)

/-- The weighted recurrence gives the exact frequency for every classical case C basis. -/
theorem caseC_frequency_eq_coefficient (n k : ℕ) (patterns : List (List ℕ))
    (hpatterns : ∀ p ∈ patterns,
      p ∈ [[1, 3, 2], [2, 1, 3], [3, 2, 1], [1, 2, 3], [3, 1, 2], [2, 3, 1]])
    (h132 : [1, 3, 2] ∈ patterns) (h213 : [2, 1, 3] ∈ patterns) :
    {p : List ℕ | p.Perm (List.range' 1 n) ∧
      (∀ pattern ∈ patterns, ¬ NonnestingDefs.Occurs pattern p) ∧
      p.consecutivePairs.countP (fun pair => decide (pair.2 + 1 < pair.1)) = k}.ncard =
      caseCCoefficient (patterns.contains [3, 2, 1]) (patterns.contains [1, 2, 3])
        (patterns.contains [3, 1, 2]) (patterns.contains [2, 3, 1]) n k := by
  rw [caseCCoefficient_eq_ncard]
  symm
  refine Set.ncard_congr (fun ks _ => incBlocks n ks) ?_ ?_ ?_
  · intro ks hks
    exact (incBlocks_caseC_mem_iff n k patterns ks hpatterns hks.1 hks.2.1).mpr hks
  · intro ks ls hks hls heq
    exact incBlocks_unique n ks ls hks.1 hls.1 hks.2.1 hls.2.1 heq
  · intro p hp
    obtain ⟨ks, hpos, hsum, rfl⟩ :=
      avoids_has_inc_blocks n p hp.1 (hp.2.1 _ h132) (hp.2.1 _ h213)
    exact ⟨ks, (incBlocks_caseC_mem_iff n k patterns ks hpatterns hpos hsum).mp hp, rfl⟩

end D5.S3.Combinatorics.BigDescents
