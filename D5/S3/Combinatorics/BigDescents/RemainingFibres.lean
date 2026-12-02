/- GID: D5/S3/Combinatorics/BigDescents/RemainingFibres
   generality: G
   mirror-B: none(waiver:covered-by-big-descent-distribution-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fibre counts on parameter intervals and transport by reverse-complement. -/

import D5.S3.Combinatorics.BigDescents.IncBlocksBigDescents
import Mathlib.Order.Interval.Set.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.BigDescents

open D5.S3.Combinatorics.Nonnesting

/-- The exact source fibre for a list of forbidden patterns. -/
def remainingFibre (n k : ℕ) (patterns : List (List ℕ)) : Set (List ℕ) :=
  {w | w.Perm (List.range' 1 n) ∧ (∀ p ∈ patterns, ¬ NonnestingDefs.Occurs p w) ∧
    bigDescents w = k}

theorem perm_mem_bounds {n : ℕ} {w : List ℕ} (hp : w.Perm (List.range' 1 n)) :
    ∀ a ∈ w, 1 ≤ a ∧ a ≤ n := by
  intro a ha
  have := List.mem_range'_1.mp (hp.mem_iff.mp ha)
  omega

/-- Reverse positions and complement values in the interval from 1 to n. -/
def reverseComplement (n : ℕ) (w : List ℕ) : List ℕ :=
  w.reverse.map (fun a => n + 1 - a)

private theorem reverseComplement_bounds (n : ℕ) (w : List ℕ)
    (hw : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) :
    ∀ a ∈ reverseComplement n w, 1 ≤ a ∧ a ≤ n := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have := hw b (List.mem_reverse.mp hb)
  omega

theorem reverseComplement_involutive_on (n : ℕ) (w : List ℕ)
    (hw : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) :
    reverseComplement n (reverseComplement n w) = w := by
  simp only [reverseComplement, ← List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  intro a ha
  have := hw a ha
  change n + 1 - (n + 1 - a) = a
  omega

theorem reverseComplement_perm {n : ℕ} {w : List ℕ} (hp : w.Perm (List.range' 1 n)) :
    (reverseComplement n w).Perm (List.range' 1 n) := by
  have hb := perm_mem_bounds hp
  have hbr := reverseComplement_bounds n w hb
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_range')).mpr
  · intro a
    constructor
    · intro ha
      have := hbr a ha
      exact List.mem_range'_1.mpr (by omega)
    · intro ha
      have har := List.mem_range'_1.mp ha
      have hac : n + 1 - a ∈ w := hp.mem_iff.mpr (List.mem_range'_1.mpr (by omega))
      exact List.mem_map.mpr ⟨n + 1 - a, List.mem_reverse.mpr hac, by omega⟩
  · apply List.pairwise_map.mpr
    apply (hp.nodup_iff.mpr List.nodup_range').reverse.imp_of_mem
    intro a b ha hb' hab
    have ha' := hb a (List.mem_reverse.mp ha)
    have hb'' := hb b (List.mem_reverse.mp hb')
    omega

private theorem pairs_cons_append {α : Type*} (a : α) (w : List α) (b : α) :
    ((a :: w) ++ [b]).consecutivePairs =
      (a :: w).consecutivePairs ++ [((a :: w).getLast (by simp), b)] := by
  simpa [List.consecutivePairs] using
    consecutivePairs_append_cons (a :: w) (by simp) b []

private theorem pairs_reverse_map {α β : Type*} (f : α → β) (w : List α) :
    (w.reverse.map f).consecutivePairs =
      w.consecutivePairs.reverse.map (fun (a, b) => (f b, f a)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have hrev : (b :: w).reverse.map f = w.reverse.map f ++ [f b] := by simp
      have hs : (b :: w).reverse.map f ≠ [] := by simp
      cases he : (b :: w).reverse.map f with
      | nil => exact (hs he).elim
      | cons c cs =>
        have hlast : (c :: cs).getLast (by simp) = f b := by
          have h := congrArg List.getLast? (he.symm.trans hrev)
          rw [List.getLast?_eq_some_getLast (by simp : c :: cs ≠ [])] at h
          rw [List.getLast?_append] at h
          exact Option.some.inj (by simpa using h)
        have hleft : (a :: b :: w).reverse.map f = ((b :: w).reverse.map f) ++ [f a] := by
          rw [List.reverse_cons, List.map_append]
          rfl
        rw [hleft, he, pairs_cons_append, hlast, ← he, ih]
        change _ = ((a, b) :: (b :: w).consecutivePairs).reverse.map _
        simp

private theorem mem_of_mem_pairs {α : Type*} {w : List α} {p : α × α}
    (hp : p ∈ w.consecutivePairs) : p.1 ∈ w ∧ p.2 ∈ w := by
  induction w with
  | nil => simp [List.consecutivePairs] at hp
  | cons a w ih =>
    cases w with
    | nil => simp [List.consecutivePairs] at hp
    | cons b w =>
      change p ∈ (a, b) :: (b :: w).consecutivePairs at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih hp).1, List.mem_cons_of_mem _ (ih hp).2⟩

theorem reverseComplement_bigDescents {n : ℕ} {w : List ℕ}
    (hw : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) :
    bigDescents (reverseComplement n w) = bigDescents w := by
  unfold bigDescents reverseComplement
  rw [pairs_reverse_map, List.countP_map, List.countP_reverse]
  apply List.countP_congr
  intro p hp
  obtain ⟨ha, hb⟩ := mem_of_mem_pairs hp
  have ha' := hw p.1 ha
  have hb' := hw p.2 hb
  simp only [decide_eq_true_eq, Function.comp_apply]
  change (n + 1 - p.1) + 1 < n + 1 - p.2 ↔ p.2 + 1 < p.1
  omega

private theorem occurs_reverseComplement_forward {n : ℕ} {pattern word : List ℕ}
    (hlen : NonnestingDefs.letters pattern = 3)
    (hlen' : NonnestingDefs.letters (reverseComplement 3 pattern) = 3)
    (hpattern : ∀ a ∈ pattern, 1 ≤ a ∧ a ≤ 3)
    (hword : ∀ a ∈ word, 1 ≤ a ∧ a ≤ n)
    (hocc : NonnestingDefs.Occurs pattern word) :
    NonnestingDefs.Occurs (reverseComplement 3 pattern) (reverseComplement n word) := by
  rcases hocc with ⟨x, hstep, hmem, hsub, _⟩
  rw [hlen] at hstep hmem
  let y := fun i : ℕ => n + 1 - x (4 - i)
  refine ⟨y, ?_, ?_, ?_, by simp⟩
  · rw [hlen']
    intro i hi hitop
    have hs := hstep (4 - (i + 1)) (by omega) (by omega)
    have hb := hword _ (hmem (4 - i) (by omega) (by omega))
    have hidx : 4 - (i + 1) + 1 = 4 - i := by omega
    rw [hidx] at hs
    dsimp [y]
    omega
  · rw [hlen']
    intro i hi hitop
    apply List.mem_map.mpr
    exact ⟨x (4 - i), List.mem_reverse.mpr (hmem _ (by omega) (by omega)), rfl⟩
  · have hs := hsub.reverse.map (fun a => n + 1 - a)
    rw [← List.map_reverse, List.map_map] at hs
    unfold reverseComplement
    rw [List.map_map]
    have hm : pattern.reverse.map (y ∘ (fun a => 3 + 1 - a)) =
        pattern.reverse.map ((fun a => n + 1 - a) ∘ x) := by
      apply List.map_congr_left
      intro a ha
      have h := hpattern a (List.mem_reverse.mp ha)
      have he : 4 - (3 + 1 - a) = a := by omega
      simp [y, he]
    rw [hm]
    exact hs

private theorem occurs_reverseComplement_iff {n : ℕ} {pattern word : List ℕ}
    (hlen : NonnestingDefs.letters pattern = 3)
    (hlen' : NonnestingDefs.letters (reverseComplement 3 pattern) = 3)
    (hpattern : ∀ a ∈ pattern, 1 ≤ a ∧ a ≤ 3)
    (hword : ∀ a ∈ word, 1 ≤ a ∧ a ≤ n) :
    NonnestingDefs.Occurs (reverseComplement 3 pattern) (reverseComplement n word) ↔
      NonnestingDefs.Occurs pattern word := by
  refine ⟨?_, occurs_reverseComplement_forward hlen hlen' hpattern hword⟩
  intro h
  have hinv := reverseComplement_involutive_on 3 pattern hpattern
  have hinv' : NonnestingDefs.letters (reverseComplement 3 (reverseComplement 3 pattern)) = 3 :=
    by rw [hinv, hlen]
  have hout := occurs_reverseComplement_forward hlen' hinv'
    (reverseComplement_bounds 3 pattern hpattern) (reverseComplement_bounds n word hword) h
  simpa only [hinv, reverseComplement_involutive_on n word hword] using hout

/-- Reverse-complement preserves exact source frequencies for ternary permutation patterns. -/
theorem remainingFibre_reverseComplement_ncard (n k : ℕ) (patterns : List (List ℕ))
    (hpatterns : ∀ p ∈ patterns, NonnestingDefs.letters p = 3 ∧
      NonnestingDefs.letters (reverseComplement 3 p) = 3 ∧ ∀ a ∈ p, 1 ≤ a ∧ a ≤ 3) :
    (remainingFibre n k patterns).ncard =
      (remainingFibre n k (patterns.map (reverseComplement 3))).ncard := by
  have hmem : ∀ w, w ∈ remainingFibre n k patterns →
      reverseComplement n w ∈ remainingFibre n k (patterns.map (reverseComplement 3)) := by
    rintro w ⟨hp, hav, hstat⟩
    have hb := perm_mem_bounds hp
    refine ⟨reverseComplement_perm hp, ?_, (reverseComplement_bigDescents hb).trans hstat⟩
    intro q hq hocc
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
    obtain ⟨h₁, h₂, h₃⟩ := hpatterns p hp'
    exact hav p hp' ((occurs_reverseComplement_iff h₁ h₂ h₃ hb).mp hocc)
  apply Set.ncard_congr (fun w _ => reverseComplement n w) hmem
  · rintro a b ⟨ha, _, _⟩ ⟨hb, _, _⟩ h
    simpa only [reverseComplement_involutive_on n a (perm_mem_bounds ha),
      reverseComplement_involutive_on n b (perm_mem_bounds hb)] using
      congrArg (reverseComplement n) h
  · rintro w ⟨hp, hav, hstat⟩
    have hb := perm_mem_bounds hp
    refine ⟨reverseComplement n w, ⟨reverseComplement_perm hp, ?_,
      (reverseComplement_bigDescents hb).trans hstat⟩, reverseComplement_involutive_on n w hb⟩
    intro p hp' hocc
    obtain ⟨h₁, h₂, h₃⟩ := hpatterns p hp'
    apply hav (reverseComplement 3 p) (List.mem_map_of_mem hp')
    have hout := (occurs_reverseComplement_iff h₁ h₂ h₃
      (perm_mem_bounds (reverseComplement_perm hp))).mpr hocc
    simpa only [reverseComplement_involutive_on n w hb] using hout

private def rankValues (a b c : ℕ) (i : ℕ) : ℕ :=
  if i = 1 then a else if i = 2 then b else c

private theorem occurs_ranked_iff {pattern w : List ℕ}
    (hlen : NonnestingDefs.letters pattern = 3)
    (hpattern : ∀ i ∈ pattern, 1 ≤ i ∧ i ≤ 3)
    (hfull : ∀ i, 1 ≤ i → i ≤ 3 → i ∈ pattern) :
    NonnestingDefs.Occurs pattern w ↔
      ∃ a b c, a < b ∧ b < c ∧ (pattern.map (rankValues a b c)).Sublist w := by
  constructor
  · rintro ⟨x, hstep, _, hsub, _⟩
    rw [hlen] at hstep
    refine ⟨x 1, x 2, x 3, hstep 1 (by decide) (by decide),
      hstep 2 (by decide) (by decide), ?_⟩
    have heq : pattern.map (rankValues (x 1) (x 2) (x 3)) = pattern.map x := by
      apply List.map_congr_left
      intro i hi
      have hib := hpattern i hi
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    rwa [heq]
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    refine ⟨rankValues a b c, ?_, ?_, hsub, by simp⟩
    · rw [hlen]
      intro i hi hitop
      have : i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl
      · exact hab
      · exact hbc
    · rw [hlen]
      intro i hi hitop
      exact hsub.subset (List.mem_map_of_mem (hfull i hi hitop))

theorem occurs132 {w : List ℕ} : NonnestingDefs.Occurs [1, 3, 2] w ↔
    ∃ a b c, a < b ∧ b < c ∧ [a, c, b].Sublist w := by
  exact occurs_ranked_iff rfl (by decide) (by simp; omega)

theorem occurs231 {w : List ℕ} : NonnestingDefs.Occurs [2, 3, 1] w ↔
    ∃ a b c, a < b ∧ b < c ∧ [b, c, a].Sublist w := by
  exact occurs_ranked_iff rfl (by decide) (by simp; omega)

theorem occurs123 {w : List ℕ} : NonnestingDefs.Occurs [1, 2, 3] w ↔
    ∃ a b c, a < b ∧ b < c ∧ [a, b, c].Sublist w := by
  exact occurs_ranked_iff rfl (by decide) (by simp; omega)

theorem occurs321 {w : List ℕ} : NonnestingDefs.Occurs [3, 2, 1] w ↔
    ∃ a b c, a < b ∧ b < c ∧ [c, b, a].Sublist w := by
  exact occurs_ranked_iff rfl (by decide) (by simp; omega)

theorem occurs312 {w : List ℕ} : NonnestingDefs.Occurs [3, 1, 2] w ↔
    ∃ a b c, a < b ∧ b < c ∧ [c, a, b].Sublist w := by
  exact occurs_ranked_iff rfl (by decide) (by simp; omega)

theorem triple_split {a b c : ℕ} {l r : List ℕ}
    (h : [a, b, c].Sublist (l ++ r)) :
    [a, b, c].Sublist l ∨ ([a, b].Sublist l ∧ [c].Sublist r) ∨
    ([a].Sublist l ∧ [b, c].Sublist r) ∨ [a, b, c].Sublist r := by
  obtain ⟨xs, ys, he, hx, hy⟩ := List.sublist_append_iff.mp h
  cases xs with
  | nil =>
    simp only [List.nil_append] at he
    exact Or.inr (Or.inr (Or.inr (he ▸ hy)))
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    cases xs with
    | nil =>
      simp only [List.nil_append] at he
      exact Or.inr (Or.inr (Or.inl ⟨hx, he ▸ hy⟩))
    | cons y ys' =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      cases ys' with
      | nil =>
        simp only [List.nil_append] at he
        exact Or.inr (Or.inl ⟨hx, he ▸ hy⟩)
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        have hnil : zs = [] := (List.append_eq_nil_iff.mp he.symm).1
        subst zs
        exact Or.inl hx

theorem triple_pair_left {a b c : ℕ} {w : List ℕ}
    (h : [a, b, c].Sublist w) : [a, b].Sublist w :=
  (List.sublist_append_left [a, b] [c]).trans h

theorem triple_pair_right {a b c : ℕ} {w : List ℕ}
    (h : [a, b, c].Sublist w) : [b, c].Sublist w :=
  (List.sublist_cons_self _ _).trans h

theorem bigDescents_append_cons (xs : List ℕ) (hx : xs ≠ []) (y : ℕ) (ys : List ℕ) :
    bigDescents (xs ++ y :: ys) =
      bigDescents xs + (if y + 1 < xs.getLast hx then 1 else 0) + bigDescents (y :: ys) := by
  simp [bigDescents, consecutivePairs_append_cons xs hx, List.countP_cons]
  omega

theorem bigDescents_cons_cons (a b : ℕ) (w : List ℕ) :
    bigDescents (a :: b :: w) = bigDescents (b :: w) + (if b + 1 < a then 1 else 0) := by
  simp [bigDescents, List.consecutivePairs, List.countP_cons]

theorem bigDescents_lt_sorted {w : List ℕ} (hw : w.Pairwise (· < ·)) :
    bigDescents w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have hab := (List.pairwise_cons.mp hw).1 b (by simp)
      rw [bigDescents_cons_cons, ih hw.of_cons, ite_eq_right (by omega)]

private theorem range_pairs_step {s m : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (List.range' s m).consecutivePairs) : p.1 + 1 = p.2 := by
  induction m generalizing s with
  | zero => simp [List.consecutivePairs] at hp
  | succ m ih =>
    cases m with
    | zero => simp [List.consecutivePairs, List.range'_succ] at hp
    | succ m =>
      rw [List.range'_succ] at hp
      change p ∈ (s, s + 1) :: (List.range' (s + 1) (m + 1)).consecutivePairs at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · exact ih hp

theorem bigDescents_range_reverse (s m : ℕ) :
    bigDescents (List.range' s m).reverse = 0 := by
  unfold bigDescents
  have h := pairs_reverse_map id (List.range' s m)
  simp only [List.map_id] at h
  rw [h, List.countP_map, List.countP_reverse, List.countP_eq_zero]
  intro p hp
  have hs := range_pairs_step hp
  change ¬ (decide (p.1 + 1 < p.2) = true)
  simp [hs]

theorem ncard_parametrized_fibre (n k : ℕ) (patterns : List (List ℕ))
    (word : ℕ → List ℕ) (weight : ℕ → ℕ)
    (hperm : ∀ a ∈ Set.Icc 1 n, (word a).Perm (List.range' 1 n))
    (hav : ∀ a ∈ Set.Icc 1 n, ∀ p ∈ patterns, ¬ NonnestingDefs.Occurs p (word a))
    (hweight : ∀ a ∈ Set.Icc 1 n, bigDescents (word a) = weight a)
    (hinj : Set.InjOn word (Set.Icc 1 n))
    (hsurj : ∀ w, w.Perm (List.range' 1 n) →
      (∀ p ∈ patterns, ¬ NonnestingDefs.Occurs p w) → ∃ a ∈ Set.Icc 1 n, word a = w) :
    (remainingFibre n k patterns).ncard = {a ∈ Set.Icc 1 n | weight a = k}.ncard := by
  symm
  apply Set.ncard_congr (fun a _ => word a)
  · rintro a ⟨ha, hstat⟩
    exact ⟨hperm a ha, hav a ha, (hweight a ha).trans hstat⟩
  · exact fun _ _ ha hb h => hinj ha.1 hb.1 h
  · rintro w ⟨hp, hav', hs⟩
    obtain ⟨a, ha, rfl⟩ := hsurj w hp hav'
    exact ⟨a, ⟨ha, (hweight a ha).symm.trans hs⟩, rfl⟩

/-- The case R frequency at lengths at least two. -/
def remainingFrequency (n k : ℕ) : ℕ := if k = 0 then 2 else if k = 1 then n - 2 else 0

theorem ncard_weight_interior {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    {a ∈ Set.Icc (1 : ℕ) n | (if 1 < a ∧ a < n then 1 else 0) = k}.ncard =
      remainingFrequency n k := by
  rcases k with _ | k
  · have hset : {a ∈ Set.Icc (1 : ℕ) n | (if 1 < a ∧ a < n then 1 else 0) = 0} = {1, n} := by
      ext a
      simp
      omega
    rw [hset, Set.ncard_pair (by omega), remainingFrequency, ite_eq_left rfl]
  rcases k with _ | k
  · have hset : {a ∈ Set.Icc (1 : ℕ) n | (if 1 < a ∧ a < n then 1 else 0) = 1} = Set.Ioo 1 n := by
      ext a
      simp
      omega
    rw [hset]
    simp [remainingFrequency]
    omega
  · have hset : {a ∈ Set.Icc (1 : ℕ) n | (if 1 < a ∧ a < n then 1 else 0) = k + 2} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨_, h⟩
      split at h <;> omega
    change {a ∈ Set.Icc 1 n | _ = k + 2}.ncard = _
    rw [hset]
    simp [remainingFrequency]

theorem ncard_weight_above_two {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    {a ∈ Set.Icc (1 : ℕ) n | (if 2 < a then 1 else 0) = k}.ncard =
      remainingFrequency n k := by
  rcases k with _ | k
  · have hset : {a ∈ Set.Icc (1 : ℕ) n | (if 2 < a then 1 else 0) = 0} = {1, 2} := by
      ext a
      simp
      omega
    rw [hset, Set.ncard_pair (by decide), remainingFrequency, ite_eq_left rfl]
  rcases k with _ | k
  · have hset : {a ∈ Set.Icc (1 : ℕ) n | (if 2 < a then 1 else 0) = 1} = Set.Icc 3 n := by
      ext a
      simp
      omega
    rw [hset]
    simp [remainingFrequency]
  · have hset : {a ∈ Set.Icc (1 : ℕ) n | (if 2 < a then 1 else 0) = k + 2} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨_, h⟩
      split at h <;> omega
    change {a ∈ Set.Icc 1 n | _ = k + 2}.ncard = _
    rw [hset]
    simp [remainingFrequency]

theorem remainingFibre_ncard_small {n : ℕ} (hn : n ≤ 1) (k : ℕ)
    (patterns : List (List ℕ)) (hpatterns : ∀ p ∈ patterns, 3 ≤ p.length) :
    (remainingFibre n k patterns).ncard = if k = 0 then 1 else 0 := by
  have hav : ∀ w : List ℕ, w.length ≤ 1 → ∀ p ∈ patterns, ¬ NonnestingDefs.Occurs p w := by
    intro w hlen p hp ⟨x, _, _, hsub, _⟩
    have h := hsub.length_le
    rw [List.length_map] at h
    have := hpatterns p hp
    omega
  have hf : remainingFibre n k patterns =
      if k = 0 then {List.range' 1 n} else ∅ := by
    ext w
    change (w.Perm (List.range' 1 n) ∧ _ ∧ _) ↔ _
    cases n with
    | zero =>
      simp only [List.range'_zero, List.perm_nil]
      constructor
      · rintro ⟨rfl, _, hk⟩
        have : k = 0 := hk.symm
        simp [this]
      · split
        · rename_i hk
          intro hw
          have hw' : w = [] := hw
          subst w
          exact ⟨rfl, hav _ (by simp), by simpa [bigDescents, List.consecutivePairs] using hk.symm⟩
        · simp
    | succ n =>
      have : n = 0 := by omega
      subst n
      change (w.Perm [1] ∧ _ ∧ _) ↔ w ∈ (if k = 0 then {[1]} else ∅)
      rw [List.perm_singleton]
      constructor
      · rintro ⟨rfl, _, hk⟩
        have : k = 0 := hk.symm
        simp [this]
      · split
        · rename_i hk
          intro hw
          have hw' : w = [1] := hw
          subst w
          exact ⟨rfl, hav _ (by simp), by simpa [bigDescents, List.consecutivePairs] using hk.symm⟩
        · simp
  rw [hf]
  split <;> simp

end D5.S3.Combinatorics.BigDescents
