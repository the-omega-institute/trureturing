/- GID: D5/S1/Words/ReturnWords/CassaigneFiveBound
   generality: G
   mirror-B: D5/B/S1/Words/ReturnWords/CassaigneFiveBound
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Three flank labels and predecessor survival force a fivefold return gap. -/
import D5.S1.Words.ReturnWords.CassaigneFiveFlanks
import D5.S1.Words.ReturnWords.CassaigneFiveTransitions

namespace D5.S1.Words.ReturnWords.CassaigneFiveBound

open D5.S1.Words.Complexity D5.S1.Words.ReturnWords.CassaigneReturnGapBound
open D5.S1.Words.ReturnWords.CassaigneFiveFlanks D5.S1.Words.ReturnWords.CassaigneFiveTransitions Filter Set

private def deletionIndex : Deletion → ℕ
  | .first => 1
  | .second => 2
  | .third => 3

private def keptVisits : Deletion → ℕ × ℕ
  | .first => (2, 3)
  | .second => (1, 3)
  | .third => (1, 2)

variable {A : Type*} {u x : ℕ → A} {a b : A} {n m S : ℕ}

/-- Every prefix has a copy with each of the designated left letters. -/
private def LeftPair (u x : ℕ → A) (a b : A) : Prop :=
  ∀ L, (∃ s, u s = a ∧ PrefixVisit u x L s) ∧
       (∃ s, u s = b ∧ PrefixVisit u x L s)

private theorem prefixVisit_of_longer {u x : ℕ → A} {n L s : ℕ} (h : n ≤ L)
    (hs : PrefixVisit u x L s) : PrefixVisit u x n s :=
  prefix_eq h hs

private theorem right_letter_of_context {u x : ℕ → A} {n L s : ℕ} (h : n < L)
    (hs : PrefixVisit u x L s) : (flank u n s).2 = x n := by
  simpa [flank] using block_eq.mp hs n h

private theorem late_pair_indices {u x : ℕ → A} {a b : A} {n S L : ℕ}
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s)
    (hx : LeftPair u x a b) (hL : n ≤ L) (R : ℕ) :
    let v := prefixVisits u x n hu hex S
    (∃ r > R, u (v r) = a ∧ PrefixVisit u x L (v r)) ∧
    (∃ q > R, u (v q) = b ∧ PrefixVisit u x L (v q)) := by
  let v := prefixVisits u x n hu hex S
  have place {c : A} (hc : ∃ s, u s = c ∧ PrefixVisit u x L s) :
      ∃ r > R, u (v r) = c ∧ PrefixVisit u x L (v r) := by
    obtain ⟨s, hs, hleft, hv⟩ := with_left_context_late u x hu hc (v R + 1)
    obtain ⟨r, hr⟩ := prefixVisits_index (hex := hex)
      ((prefixVisits_ge_cut R).trans (show v R ≤ s by omega)) (prefixVisit_of_longer hL hv)
    change v r = s at hr
    have hlt : v R < v r := by omega
    have vm : StrictMono v := prefixVisits_mono
    exact ⟨r, vm.lt_iff_lt.mp hlt, by simpa only [hr] using hleft, by simpa only [hr, PrefixVisit] using hv⟩
  exact ⟨place (hx L).1, place (hx L).2⟩

/-- At a copy with enough right context, every used flank occurs among the first
three positive visits. The comparison uses two late copies with different left letters. -/
private theorem positive_flanks_cover {u x : ℕ → A} {a b : A} {n S r : ℕ}
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s)
    (hab : a ≠ b) (hx : LeftPair u x a b)
    (hcut : ∀ d, UsedFlank u x n d → ∃ t < S, PrefixVisit u x n t ∧ flank u n t = d)
    (hsmall : maxGap u (n + 2) < 5 * minGap u n)
    (hcontext : PrefixVisit u x (n + 3 * maxGap u n + 1) (prefixVisits u x n hu hex S r))
    {d : A × A} (hused : UsedFlank u x n d) :
    ∃ k, 0 < k ∧ k ≤ 3 ∧ flank u n (prefixVisits u x n hu hex S (r + k)) = d := by
  let v := prefixVisits u x n hu hex S
  obtain ⟨⟨i, _, hi, hic⟩, ⟨j, _, hj, hjc⟩⟩ :=
    late_pair_indices (S := S) hu hex hx (L := n + 3 * maxGap u n + 1) (by omega) 0
  change u (v i) = a at hi
  change u (v j) = b at hj
  by_contra! missing
  have force (t : ℕ) (ht : PrefixVisit u x (n + 3 * maxGap u n + 1) (v t)) :
      flank u n (v t) = d := by
    obtain ⟨k, hk, he⟩ := all_flanks_in_four hu hex hcut hsmall t hused
    by_cases hk₀ : k = 0
    · simpa [hk₀] using he
    have halign := (align_prefixVisits hu hex hcontext ht k hk).2 (by omega)
    exact (missing k (by omega) hk (halign.trans he)).elim
  have hf := congrArg Prod.fst ((force i hic).trans (force j hjc).symm)
  change u (v i) = u (v j) at hf
  exact hab (hi.symm.trans (hf.trans hj))

private theorem used_flank_of_right_special {u x : ℕ → A} {n : ℕ}
    (hu : UniformlyRecurrent u) (hs : RightSpecialPrefix u x n) :
    ∃ d, UsedFlank u x n d ∧ d.2 ≠ x n := by
  obtain ⟨p, hp, he⟩ := hs
  obtain ⟨q, hq, hword⟩ := future u hu (n + 1) p 1
  let s := q - 1
  have hs : s + 1 = q := by dsimp [s]; omega
  refine ⟨flank u n s, ⟨s, ?_, rfl⟩, ?_⟩
  · unfold PrefixVisit
    rw [hs]
    exact (prefix_eq (Nat.le_succ n) hword).trans hp
  · change u (s + 1 + n) ≠ x n
    rw [hs, block_eq.mp hword n (by omega)]
    exact he

private theorem ordinary_used_flank {u x : ℕ → A} {n : ℕ} {a : A}
    (h : ∃ s, u s = a ∧ PrefixVisit u x (n + 1) s) :
    UsedFlank u x n (a, x n) := by
  obtain ⟨s, hl, hr⟩ := h
  exact ⟨s, prefixVisit_of_longer (Nat.le_succ n) hr,
    Prod.ext hl (right_letter_of_context (Nat.lt_succ_self n) hr)⟩

/-- At a right-special prefix with small gaps, the first three positive visits
have distinct labels and the used labels are exactly the two ordinary flanks
and a single exceptional flank. -/
private theorem three_flanks_at_prefix {u x : ℕ → A} {a b : A} {n S r : ℕ}
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s)
    (hab : a ≠ b) (hx : LeftPair u x a b) (hs : RightSpecialPrefix u x n)
    (hcut : ∀ d, UsedFlank u x n d → ∃ t < S, PrefixVisit u x n t ∧ flank u n t = d)
    (hsmall : maxGap u (n + 2) < 5 * minGap u n)
    (hcontext : PrefixVisit u x (n + 3 * maxGap u n + 1) (prefixVisits u x n hu hex S r)) :
    let f := fun k => flank u n (prefixVisits u x n hu hex S (r + k))
    ∃ e : A × A, e.2 ≠ x n ∧
      (∀ d, UsedFlank u x n d ↔ d = (a, x n) ∨ d = (b, x n) ∨ d = e) ∧
      f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 2 ≠ f 3 := by
  let v := prefixVisits u x n hu hex S
  let f (k : ℕ) := flank u n (v (r + k))
  let ca := (a, x n)
  let cb := (b, x n)
  have ha : UsedFlank u x n ca := ordinary_used_flank (hx (n + 1)).1
  have hb : UsedFlank u x n cb := ordinary_used_flank (hx (n + 1)).2
  obtain ⟨e, he, hright⟩ := used_flank_of_right_special hu hs
  have ab : ca ≠ cb := fun h => hab (congrArg Prod.fst h)
  have ae : ca ≠ e := fun h => hright (congrArg Prod.snd h).symm
  have be : cb ≠ e := fun h => hright (congrArg Prod.snd h).symm
  have cover {d : A × A} (hd : UsedFlank u x n d) : f 1 = d ∨ f 2 = d ∨ f 3 = d := by
    obtain ⟨k, hk₁, hk₂, hk⟩ :=
      positive_flanks_cover hu hex hab hx hcut hsmall hcontext hd
    change f k = d at hk
    interval_cases k <;> tauto
  have fa := cover ha
  have fb := cover hb
  have fe := cover he
  refine ⟨e, hright, fun d => ⟨fun hd => ?_, ?_⟩, ?_⟩
  · have fd := cover hd
    grind
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact he
  · grind

/-- The return to the selected predecessor label brackets four base gaps. -/
private structure FiveFlankSample (u : ℕ → A) (n : ℕ) (v : ℕ → ℕ) (r : ℕ) : Prop where
  predecessor_label : flank u n (v r) = flank u n (v (r + 4))
  four_gap_bound : v (r + 4) - v r ≤ maxGap u (n + 2)
  future_sum_bound : v (r + 4) - v (r + 1) ≤ 4 * minGap u n
  future_gap_bounds :
    ∀ k, 1 ≤ k → k ≤ 3 →
      minGap u n ≤ v (r + k + 1) - v (r + k) ∧
      v (r + k + 1) - v (r + k) ≤ 2 * minGap u n

/-- If visit zero has a different flank from visit three, the immediate predecessor
has visit three's flank. Here the predecessor, zero and third positive visit are
indexed by `r`, `r+1` and `r+4` in the inclusive enumeration. -/
private theorem selected_predecessor_bound {u x : ℕ → A} {a b : A} {n S r : ℕ}
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s)
    (hab : a ≠ b) (hx : LeftPair u x a b) (hs : RightSpecialPrefix u x n)
    (hcut : ∀ d, UsedFlank u x n d → ∃ t < S, PrefixVisit u x n t ∧ flank u n t = d)
    (hsmall : maxGap u (n + 2) < 5 * minGap u n)
    (hcontext :
      PrefixVisit u x (n + 3 * maxGap u n + 1) (prefixVisits u x n hu hex S (r + 1)))
    (hchosen : flank u n (prefixVisits u x n hu hex S (r + 1)) ≠
      flank u n (prefixVisits u x n hu hex S (r + 4))) :
    FiveFlankSample u n (prefixVisits u x n hu hex S) r := by
  let v := prefixVisits u x n hu hex S
  let f (k : ℕ) := flank u n (v (r + k))
  have vm : StrictMono v := prefixVisits_mono
  obtain ⟨_, _, _, _, h₂, h₃⟩ := three_flanks_at_prefix hu hex hab hx hs hcut hsmall hcontext
  change f 2 ≠ f 4 at h₂
  change f 3 ≠ f 4 at h₃
  have h₁ : f 1 ≠ f 4 := hchosen
  have hv₄ : PrefixVisit u x n (v (r + 4)) := prefixVisits_mem (r + 4)
  obtain ⟨k, hk, hlabel⟩ :=
    all_flanks_in_four hu hex hcut hsmall r (d := f 4) ⟨v (r + 4), hv₄, rfl⟩
  change f k = f 4 at hlabel
  have hzero : flank u n (v r) = f 4 := by
    interval_cases k
    · simpa [f] using hlabel
    · exact (h₁ hlabel).elim
    · exact (h₂ hlabel).elim
    · exact (h₃ hlabel).elim
  have hcon : Consecutive u (n + 2) (v r) (v (r + 4)) := by
    apply consecutive_flank_of (vm (by omega)) (prefixVisits_mem r) hv₄ hzero
    intro z hz₁ hz₂ hzv hzl
    obtain ⟨i, hi⟩ := prefixVisits_index (hex := hex)
      ((prefixVisits_ge_cut r).trans hz₁.le) hzv
    change v i = z at hi
    have hri : r < i := vm.lt_iff_lt.mp (by simpa only [hi] using hz₁)
    have hir : i < r + 4 := vm.lt_iff_lt.mp (by simpa only [hi] using hz₂)
    have he : f (i - r) = f 4 := by
      unfold f
      rw [show r + (i - r) = i by omega, hi, hzl, hzero]
    have hc : i - r = 1 ∨ i - r = 2 ∨ i - r = 3 := by omega
    rcases hc with h | h | h <;> rw [h] at he
    · exact h₁ he
    · exact h₂ he
    · exact h₃ he
  have hmax : v (r + 4) - v r ≤ maxGap u (n + 2) := gap_le_max hu hcon
  have hlower (k : ℕ) : minGap u n ≤ v (r + k + 1) - v (r + k) :=
    min_le_prefixVisit_gap (prefixVisits_mem (r + k)) (prefixVisits_mem (r + k + 1))
      (vm (by omega))
  have h₀ : minGap u n ≤ v (r + 1) - v r := hlower 0
  have h₁ : minGap u n ≤ v (r + 2) - v (r + 1) := hlower 1
  have h₂ : minGap u n ≤ v (r + 3) - v (r + 2) := hlower 2
  have h₃ : minGap u n ≤ v (r + 4) - v (r + 3) := hlower 3
  have hv₀ := vm (show r < r + 1 by omega)
  have hv₁ := vm (show r + 1 < r + 2 by omega)
  have hv₂ := vm (show r + 2 < r + 3 by omega)
  have hv₃ := vm (show r + 3 < r + 4 by omega)
  have hsum : v (r + 4) - v (r + 1) ≤ 4 * minGap u n := by omega
  refine ⟨hzero, hmax, hsum, fun k hk₁ hk₂ => ⟨hlower k, ?_⟩⟩
  change v (r + k + 1) - v (r + k) ≤ 2 * minGap u n
  interval_cases k
  · change v (r + 2) - v (r + 1) ≤ 2 * minGap u n
    omega
  · change v (r + 3) - v (r + 2) ≤ 2 * minGap u n
    omega
  · change v (r + 4) - v (r + 3) ≤ 2 * minGap u n
    omega

/-- A selected copy has an immediate predecessor and can carry any context length
at least the one needed for the first three positive visits. -/
private theorem exists_selected_copy {u x : ℕ → A} {a b : A} {n S L : ℕ}
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s)
    (hab : a ≠ b) (hx : LeftPair u x a b) (hs : RightSpecialPrefix u x n)
    (hcut : ∀ d, UsedFlank u x n d → ∃ t < S, PrefixVisit u x n t ∧ flank u n t = d)
    (hsmall : maxGap u (n + 2) < 5 * minGap u n)
    (hL : n + 3 * maxGap u n + 1 ≤ L) :
    let v := prefixVisits u x n hu hex S
    ∃ r, PrefixVisit u x L (v (r + 1)) ∧ FiveFlankSample u n v r := by
  let v := prefixVisits u x n hu hex S
  obtain ⟨⟨i, hiB, hi, hic⟩, ⟨j, hjB, hj, hjc⟩⟩ :=
    late_pair_indices (S := S) hu hex hx (show n ≤ L by omega) 0
  change u (v i) = a at hi
  change u (v j) = b at hj
  have hi' := prefixVisit_of_longer hL hic
  have hj' := prefixVisit_of_longer hL hjc
  have same := (align_prefixVisits hu hex hi' hj' 3 le_rfl).2 (by omega)
  change flank u n (v (i + 3)) = flank u n (v (j + 3)) at same
  have pick (k : ℕ) (hk : 0 < k) (hc : PrefixVisit u x L (v k))
      (hne : flank u n (v k) ≠ flank u n (v (k + 3))) :
      ∃ r, PrefixVisit u x L (v (r + 1)) ∧ FiveFlankSample u n v r := by
    let r := k - 1
    have h₁ : r + 1 = k := by dsimp [r]; omega
    have h₄ : r + 4 = k + 3 := by dsimp [r]; omega
    have hn : flank u n (v (r + 1)) ≠ flank u n (v (r + 4)) := by rwa [h₁, h₄]
    have hctx : PrefixVisit u x L (v (r + 1)) := by simpa only [h₁] using hc
    exact ⟨r, hctx, selected_predecessor_bound hu hex hab hx hs hcut hsmall
      (prefixVisit_of_longer hL hctx) hn⟩
  by_cases h : flank u n (v i) = flank u n (v (i + 3))
  · apply pick j hjB hjc
    intro h'
    have hleft := congrArg Prod.fst (h.trans (same.trans h'.symm))
    change u (v i) = u (v j) at hleft
    exact hab (hi.symm.trans (hleft.trans hj))
  · exact pick i hiB hic h

/-- Two right-special lengths with no intervening right-special prefix. -/
private def ConsecutiveSpecial (u x : ℕ → A) (n m : ℕ) : Prop :=
  n < m ∧ RightSpecialPrefix u x n ∧ RightSpecialPrefix u x m ∧
    ∀ k, n < k → k < m → ¬ RightSpecialPrefix u x k

private theorem exists_next_special {u x : ℕ → A}
    (hunbounded : ∀ N, ∃ m ≥ N, RightSpecialPrefix u x m) {n : ℕ}
    (hn : RightSpecialPrefix u x n) : ∃ m, ConsecutiveSpecial u x n m := by
  obtain ⟨m, hm, hspecial⟩ := hunbounded (n + 1)
  obtain ⟨j, hj, hs, hno⟩ := exists_consecutive (P := RightSpecialPrefix u x) (i := n) ⟨m, by omega, hspecial⟩
  exact ⟨j, hj, hn, hs, hno⟩

/-- Across consecutive special lengths, an old visit survives precisely when
its right letter agrees with the continuation. This includes `m = n + 1`. -/
private theorem prefixVisit_survives {u x : ℕ → A} {n m s : ℕ}
    (hstep : ConsecutiveSpecial u x n m) (hs : PrefixVisit u x n s) :
    PrefixVisit u x m s ↔ (flank u n s).2 = x n := by
  refine ⟨right_letter_of_context hstep.1, fun hright => ?_⟩
  have hone : PrefixVisit u x (n + 1) s := succ_eq hs (by simpa [flank] using hright)
  have extend (j : ℕ) (hj₁ : n < j) (hj₂ : j ≤ m) : PrefixVisit u x j s := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : j = n
      · simpa [he] using hone
      have hj : PrefixVisit u x j s := ih (by omega) (by omega)
      apply succ_eq hj
      simp only [Nat.zero_add]
      by_contra hdiff
      exact hstep.2.2.2 j (by omega) (by omega) ⟨s + 1, hj, hdiff⟩
  exact extend m hstep.1 le_rfl

/-- If the third positive visit is ordinary, the selected predecessor and
visit zero are consecutive surviving visits in the very same copy. -/
private theorem selected_predecessor_survives {u x : ℕ → A} {n m S r : ℕ}
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s)
    (hstep : ConsecutiveSpecial u x n m)
    (hsmall : maxGap u (n + 2) < 5 * minGap u n)
    (hcontext : PrefixVisit u x m (prefixVisits u x n hu hex S (r + 1)))
    (hsample : FiveFlankSample u n (prefixVisits u x n hu hex S) r)
    (hordinary : (flank u n (prefixVisits u x n hu hex S (r + 4))).2 = x n) :
    let v := prefixVisits u x n hu hex S
    PrefixVisit u x m (v r) ∧ Consecutive u m (v r + 1) (v (r + 1) + 1) ∧
      (v (r + 4) - v (r + 1)) + minGap u m ≤ 5 * minGap u n := by
  let v := prefixVisits u x n hu hex S
  have hright := congrArg Prod.snd hsample.predecessor_label
  have hp : PrefixVisit u x m (v r) :=
    (prefixVisit_survives hstep (prefixVisits_mem r)).mpr (hright.trans hordinary)
  have hn := prefixVisits_next (hu := hu) (hex := hex) (S := S) r
  change v r < v (r + 1) ∧ PrefixVisit u x n (v (r + 1)) ∧
    (∀ t, v r < t → t < v (r + 1) → ¬ PrefixVisit u x n t) at hn
  have hcon : Consecutive u m (v r + 1) (v (r + 1) + 1) := by
    refine ⟨by omega, hp.trans hcontext.symm, ?_⟩
    intro z hz₁ hz₂ hz
    apply hn.2.2 (z - 1) (by omega) (by omega)
    unfold PrefixVisit
    rw [show z - 1 + 1 = z by omega]
    exact prefix_eq hstep.1.le (hz.trans hp)
  have hlo : minGap u m ≤ v (r + 1) - v r := min_le_prefixVisit_gap hp hcontext hn.1
  have hmax : v (r + 4) - v r ≤ maxGap u (n + 2) := hsample.four_gap_bound
  have hmono : StrictMono v := prefixVisits_mono
  have hl₁ : v r < v (r + 1) := hn.1
  have hl₂ : v (r + 1) < v (r + 4) := hmono (by omega)
  refine ⟨hp, hcon, ?_⟩
  change (v (r + 4) - v (r + 1)) + minGap u m ≤ 5 * minGap u n
  omega

private theorem prefixVisits_next_eq {u x : ℕ → A} {n S r t : ℕ}
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s)
    (hlt : prefixVisits u x n hu hex S r < t) (ht : PrefixVisit u x n t)
    (hno : ∀ z, prefixVisits u x n hu hex S r < z → z < t → ¬ PrefixVisit u x n z) :
    prefixVisits u x n hu hex S (r + 1) = t := by
  have h := prefixVisits_next (hu := hu) (hex := hex) (S := S) r
  apply le_antisymm
  · exact le_of_not_gt fun hgt => h.2.2 t hlt hgt ht
  · exact le_of_not_gt fun hlt' => hno _ h.1 hlt' h.2.1

/-- The two ordinary positive starts among the first three old visits are exactly
the first two positive starts at the next special length, at the same copy. -/
private theorem first_two_surviving_visits {u x : ℕ → A} {n m S r i j : ℕ}
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s)
    (hex' : ∃ s, PrefixVisit u x m s) (hstep : ConsecutiveSpecial u x n m)
    (hi : 0 < i) (hij : i < j) (hj : j ≤ 3)
    (hcopy : PrefixVisit u x m (prefixVisits u x n hu hex S r))
    (hkeep₁ : (flank u n (prefixVisits u x n hu hex S (r + i))).2 = x n)
    (hkeep₂ : (flank u n (prefixVisits u x n hu hex S (r + j))).2 = x n)
    (hskip : ∀ k, 0 < k → k ≤ 3 → k ≠ i → k ≠ j →
      (flank u n (prefixVisits u x n hu hex S (r + k))).2 ≠ x n) :
    let v := prefixVisits u x n hu hex S
    let w := prefixVisits u x m hu hex' S
    ∃ q, w q = v r ∧ w (q + 1) = v (r + i) ∧ w (q + 2) = v (r + j) := by
  let v := prefixVisits u x n hu hex S
  let w := prefixVisits u x m hu hex' S
  have vm : StrictMono v := prefixVisits_mono
  obtain ⟨q, hq⟩ := prefixVisits_index (hex := hex') (prefixVisits_ge_cut r) hcopy
  change w q = v r at hq
  have keep₁ : PrefixVisit u x m (v (r + i)) :=
    (prefixVisit_survives hstep (prefixVisits_mem (r + i))).mpr hkeep₁
  have keep₂ : PrefixVisit u x m (v (r + j)) :=
    (prefixVisit_survives hstep (prefixVisits_mem (r + j))).mpr hkeep₂
  have none_between (z : ℕ) (hz₀ : v r < z) (hz₁ : z < v (r + j)) (hne : z ≠ v (r + i)) :
      ¬ PrefixVisit u x m z := by
    intro hz
    obtain ⟨t, ht⟩ := prefixVisits_index (hex := hex)
      ((prefixVisits_ge_cut r).trans hz₀.le) (prefixVisit_of_longer hstep.1.le hz)
    change v t = z at ht
    have hrt : r < t := vm.lt_iff_lt.mp (by simpa only [ht] using hz₀)
    have htj : t < r + j := vm.lt_iff_lt.mp (by simpa only [ht] using hz₁)
    exact hskip (t - r) (by omega) (by omega) (by
      intro he
      apply hne
      rw [← ht, show t = r + i by omega]) (by omega) (by
        change (flank u n (v (r + (t - r)))).2 = x n
        rw [show r + (t - r) = t by omega, ht]
        exact right_letter_of_context hstep.1 hz)
  have ht₁ : w (q + 1) = v (r + i) := by
    have hlt : w q < v (r + i) := by rw [hq]; exact vm (by omega)
    apply prefixVisits_next_eq hu hex' (r := q) hlt keep₁
    intro z hz₀ hz₁
    change w q < z at hz₀
    rw [hq] at hz₀
    exact none_between z hz₀ (hz₁.trans (vm (by omega))) hz₁.ne
  have ht₂ : w (q + 2) = v (r + j) := by
    have hlt : w (q + 1) < v (r + j) := by rw [ht₁]; exact vm (by omega)
    apply prefixVisits_next_eq hu hex' (r := q + 1) hlt keep₂
    intro z hz₀ hz₁
    change w (q + 1) < z at hz₀
    rw [ht₁] at hz₀
    exact none_between z ((vm (show r < r + i by omega)).trans hz₀) hz₁ hz₀.ne'
  exact ⟨q, hq, ht₁, ht₂⟩

private noncomputable abbrev contextLength (u : ℕ → A) (n : ℕ) := n + 3 * maxGap u n + 1

private structure Window (u x : ℕ → A) (n S : ℕ) (hu : UniformlyRecurrent u)
    (hex : ∃ s, PrefixVisit u x n s) where
  origin : ℕ
  context : PrefixVisit u x (contextLength u n) (prefixVisits u x n hu hex S origin)

variable {hu : UniformlyRecurrent u} {hex : ∃ s, PrefixVisit u x n s}
  {hex' : ∃ s, PrefixVisit u x m s}

private noncomputable def Window.pos (w : Window u x n S hu hex) (k : ℕ) :=
  prefixVisits u x n hu hex S (w.origin + k)

private noncomputable def Window.label (w : Window u x n S hu hex) (k : ℕ) :=
  flank u n (w.pos k)

private theorem Window.mono (w : Window u x n S hu hex) : StrictMono w.pos :=
  fun _ _ h => prefixVisits_mono (Nat.add_lt_add_left h _)

private theorem Window.mem (w : Window u x n S hu hex) (k : ℕ) :
    PrefixVisit u x n (w.pos k) := prefixVisits_mem _

private noncomputable def Window.level (w : Window u x n S hu hex) : Level ℤ :=
  ⟨minGap u n, (w.pos 1 : ℤ) - w.pos 0, (w.pos 2 : ℤ) - w.pos 1,
    (w.pos 3 : ℤ) - w.pos 2⟩

private theorem Window.total (w : Window u x n S hu hex) :
    w.level.total = (w.pos 3 : ℤ) - w.pos 0 := by
  change (w.pos 1 : ℤ) - w.pos 0 + (w.pos 2 - (w.pos 1 : ℤ)) +
    (w.pos 3 - (w.pos 2 : ℤ)) = _
  omega

private theorem Window.relocate {T : ℕ} (w : Window u x n S hu hex)
    (z : Window u x n T hu hex) :
    w.level = z.level ∧ ∀ k, 0 < k → k ≤ 3 → w.label k = z.label k := by
  have align := align_prefixVisits hu hex w.context z.context
  have offsets (k : ℕ) (hk : k ≤ 3) :
      w.pos k - w.pos 0 = z.pos k - z.pos 0 := (align k hk).1
  have wle (k : ℕ) : w.pos 0 ≤ w.pos k := w.mono.monotone (Nat.zero_le k)
  have zle (k : ℕ) : z.pos 0 ≤ z.pos k := z.mono.monotone (Nat.zero_le k)
  have h₁ := offsets 1 (by decide)
  have h₂ := offsets 2 (by decide)
  have h₃ := offsets 3 (by decide)
  have w₁ := wle 1
  have w₂ := wle 2
  have w₃ := wle 3
  have z₁ := zle 1
  have z₂ := zle 2
  have z₃ := zle 3
  have eq₁ : (w.pos 1 : ℤ) - w.pos 0 = (z.pos 1 : ℤ) - z.pos 0 := by omega
  have eq₂ : (w.pos 2 : ℤ) - w.pos 1 = (z.pos 2 : ℤ) - z.pos 1 := by omega
  have eq₃ : (w.pos 3 : ℤ) - w.pos 2 = (z.pos 3 : ℤ) - z.pos 2 := by omega
  exact ⟨by simp only [Window.level, eq₁, eq₂, eq₃], fun k hk hk' => (align k hk').2 hk⟩

private structure SpecialLevel (u x : ℕ → A) (a b : A) (n S : ℕ)
    (hu : UniformlyRecurrent u) (hex : ∃ s, PrefixVisit u x n s) where
  window : Window u x n S hu hex
  bounds : window.level.Bounds
  digit : Deletion
  survives : ∀ k, 0 < k → k ≤ 3 → ((window.label k).2 = x n ↔ k ≠ deletionIndex digit)
  ordinaryLeft : ∀ k, 0 < k → k ≤ 3 → (window.label k).2 = x n →
    (window.label k).1 = a ∨ (window.label k).1 = b
  distinct : ∀ i j, 0 < i → i < j → j ≤ 3 → window.label i ≠ window.label j

private theorem SpecialLevel.ordinary (d : SpecialLevel u x a b n S hu hex)
    (w : Window u x n S hu hex) (k : ℕ) (hk : 0 < k) (hk' : k ≤ 3) :
    (w.label k).2 = x n ↔ k ≠ deletionIndex d.digit := by
  rw [(w.relocate d.window).2 k hk hk']
  exact d.survives k hk hk'

private theorem SpecialLevel.ordinary_left (d : SpecialLevel u x a b n S hu hex)
    (w : Window u x n S hu hex) (k : ℕ) (hk : 0 < k) (hk' : k ≤ 3)
    (ho : (w.label k).2 = x n) : (w.label k).1 = a ∨ (w.label k).1 = b := by
  rw [(w.relocate d.window).2 k hk hk'] at ho ⊢
  exact d.ordinaryLeft k hk hk' ho

private theorem SpecialLevel.ordinary_left_ne (d : SpecialLevel u x a b n S hu hex)
    (w : Window u x n S hu hex) {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ 3)
    (oi : (w.label i).2 = x n) (oj : (w.label j).2 = x n) :
    (w.label i).1 ≠ (w.label j).1 := by
  intro h
  have eq := Prod.ext h (oi.trans oj.symm)
  rw [(w.relocate d.window).2 i hi (by omega),
    (w.relocate d.window).2 j (by omega) hj] at eq
  exact d.distinct i j hi hij hj eq

private theorem SpecialLevel.exists_level (hab : a ≠ b) (hx : LeftPair u x a b)
    (hs : RightSpecialPrefix u x n)
    (hcut : ∀ d, UsedFlank u x n d → ∃ t < S, PrefixVisit u x n t ∧ flank u n t = d)
    (hsmall : maxGap u (n + 2) < 5 * minGap u n) :
    Nonempty (SpecialLevel u x a b n S hu hex) := by
  classical
  obtain ⟨r, hc, sample⟩ :=
    exists_selected_copy hu hex hab hx hs hcut hsmall le_rfl
  let w : Window u x n S hu hex := ⟨r + 1, hc⟩
  have classify := three_flanks_at_prefix hu hex hab hx hs hcut hsmall w.context
  obtain ⟨e, he, used, h12, h13, h23⟩ := classify
  change w.label 1 ≠ w.label 2 at h12
  change w.label 1 ≠ w.label 3 at h13
  change w.label 2 ≠ w.label 3 at h23
  have hlabel (k : ℕ) : w.label k = (a, x n) ∨ w.label k = (b, x n) ∨ w.label k = e :=
    (used _).mp ⟨w.pos k, w.mem k, rfl⟩
  have hl (k : ℕ) (hk : (w.label k).2 = x n) :
      (w.label k).1 = a ∨ (w.label k).1 = b := by
    rcases hlabel k with h | h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst h)
    · exact (he ((congrArg Prod.snd h).symm.trans hk)).elim
  have bounds : w.level.Bounds := by
    have g1 : minGap u n ≤ w.pos 1 - w.pos 0 ∧ w.pos 1 - w.pos 0 ≤ 2 * minGap u n :=
      sample.future_gap_bounds 1 (by decide) (by decide)
    have g2 : minGap u n ≤ w.pos 2 - w.pos 1 ∧ w.pos 2 - w.pos 1 ≤ 2 * minGap u n :=
      sample.future_gap_bounds 2 (by decide) (by decide)
    have g3 : minGap u n ≤ w.pos 3 - w.pos 2 ∧ w.pos 3 - w.pos 2 ≤ 2 * minGap u n :=
      sample.future_gap_bounds 3 (by decide) (by decide)
    have gs : w.pos 3 - w.pos 0 ≤ 4 * minGap u n := sample.future_sum_bound
    have p1 := w.mono (show 0 < 1 by decide)
    have p2 := w.mono (show 1 < 2 by decide)
    have p3 := w.mono (show 2 < 3 by decide)
    have total := w.total
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Window.level] at total ⊢ <;> omega
  have digit : ∃ d : Deletion, ∀ k, 0 < k → k ≤ 3 →
      ((w.label k).2 = x n ↔ k ≠ deletionIndex d) := by
    have h1 := hlabel 1
    have h2 := hlabel 2
    have h3 := hlabel 3
    rcases h1 with w1 | w1 | w1 <;> rcases h2 with w2 | w2 | w2 <;>
      rcases h3 with w3 | w3 | w3 <;>
      first
      | exact (h12 (w1.trans w2.symm)).elim
      | exact (h13 (w1.trans w3.symm)).elim
      | exact (h23 (w2.trans w3.symm)).elim
      | refine ⟨.first, ?_⟩
        intro k hk hk'
        interval_cases k <;> simp [deletionIndex, w1, w2, w3, he] <;> done
      | refine ⟨.second, ?_⟩
        intro k hk hk'
        interval_cases k <;> simp [deletionIndex, w1, w2, w3, he] <;> done
      | refine ⟨.third, ?_⟩
        intro k hk hk'
        interval_cases k <;> simp [deletionIndex, w1, w2, w3, he]
  obtain ⟨d, hd⟩ := digit
  exact ⟨⟨w, bounds, d, hd, fun k _ _ => hl k, by
    intro i j hi hij hj
    have hi' : i ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> assumption⟩⟩


private theorem next_window (d : SpecialLevel u x a b n S hu hex)
    (step : ConsecutiveSpecial u x n m) (w : Window u x n S hu hex)
    (hc : PrefixVisit u x (contextLength u m) (w.pos 0)) :
    ∃ z : Window u x m S hu hex',
      z.pos 0 = w.pos 0 ∧ z.pos 1 = w.pos (keptVisits d.digit).1 ∧ z.pos 2 = w.pos (keptVisits d.digit).2 := by
  let i := (keptVisits d.digit).1
  let j := (keptVisits d.digit).2
  have valid : 0 < i ∧ i < j ∧ j ≤ 3 ∧ i ≠ deletionIndex d.digit ∧ j ≠ deletionIndex d.digit := by
    dsimp [i, j]
    cases hd : d.digit <;> decide
  have skip (k : ℕ) (hk : 0 < k) (hk' : k ≤ 3) (hi : k ≠ i) (hj : k ≠ j) :
      (w.label k).2 ≠ x n := by
    have eq : k = deletionIndex d.digit := by
      cases hd : d.digit <;> simp [i, j, hd, keptVisits, deletionIndex] at hi hj ⊢ <;> omega
    exact fun h => (d.ordinary w k hk hk').mp h eq
  obtain ⟨q, h0, h1, h2⟩ := first_two_surviving_visits hu hex hex' step
    valid.1 valid.2.1 valid.2.2.1 (prefixVisit_of_longer (by unfold contextLength; omega) hc)
    ((d.ordinary w i valid.1 (by omega)).mpr valid.2.2.2.1)
    ((d.ordinary w j (by omega) valid.2.2.1).mpr valid.2.2.2.2) skip
  let z : Window u x m S hu hex' := ⟨q, by rw [h0]; exact hc⟩
  exact ⟨z, h0, h1, h2⟩

private theorem minGap_mono_length [Finite A] (u : ℕ → A) {n m : ℕ} (h : n ≤ m) :
    minGap u n ≤ minGap u m := by
  obtain ⟨i, j, hij, he, hm⟩ := minGap_spec u m
  rw [hm]
  exact min_le_gap hij (prefix_eq h he)

private theorem skipped_third_gap (d : SpecialLevel u x a b n S hu hex)
    (step : ConsecutiveSpecial u x n m) (w : Window u x n S hu hex)
    (z : Window u x m S hu hex') (hd : d.digit = .third) (h2 : z.pos 2 = w.pos 2) :
    w.level.third + w.level.scale ≤ z.level.third := by
  have ho : ¬ PrefixVisit u x m (w.pos 3) := by
    intro h
    exact ((d.ordinary w 3 (by decide) (by decide)).mp
      (right_letter_of_context step.1 h)) (by simp [hd, deletionIndex])
  have hz : PrefixVisit u x n (z.pos 3) :=
    prefixVisit_of_longer step.1.le (z.mem 3)
  have hlt : w.pos 2 < z.pos 3 := h2 ▸ z.mono (show 2 < 3 by decide)
  have nxt : w.pos 2 < w.pos 3 ∧ PrefixVisit u x n (w.pos 3) ∧
      ∀ t, w.pos 2 < t → t < w.pos 3 → ¬ PrefixVisit u x n t :=
    prefixVisits_next (w.origin + 2)
  have no_between := nxt.2.2
  have hg : w.pos 3 < z.pos 3 := by
    rcases lt_trichotomy (w.pos 3) (z.pos 3) with h | h | h
    · exact h
    · exact (ho (h ▸ z.mem 3)).elim
    · exact (no_between _ hlt h hz).elim
  have gap := min_le_prefixVisit_gap (w.mem 3) hz hg
  change (w.pos 3 : ℤ) - w.pos 2 + minGap u n ≤ (z.pos 3 : ℤ) - z.pos 2
  omega

private theorem transition [Finite A]
    (d : SpecialLevel u x a b n S hu hex) (e : SpecialLevel u x a b m S hu hex')
    (hab : a ≠ b) (hx : LeftPair u x a b)
    (hcut : ∀ f, UsedFlank u x n f → ∃ t < S, PrefixVisit u x n t ∧ flank u n t = f)
    (hsmall : maxGap u (n + 2) < 5 * minGap u n)
    (step : ConsecutiveSpecial u x n m) :
    Step d.digit d.window.level e.window.level := by
  let L := max (contextLength u n) (contextLength u m)
  obtain ⟨r, hc, hs⟩ :=
    exists_selected_copy hu hex hab hx step.2.1 hcut hsmall (le_max_left _ _) (L := L)
  let w : Window u x n S hu hex := ⟨r + 1, prefixVisit_of_longer (le_max_left _ _) hc⟩
  have hm : PrefixVisit u x (contextLength u m) (w.pos 0) :=
    prefixVisit_of_longer (le_max_right _ _) hc
  obtain ⟨z, h0, h1, h2⟩ := next_window (hex' := hex') d step w hm
  rw [← (w.relocate d.window).1, ← (z.relocate e.window).1]
  have wb : w.level.Bounds := (w.relocate d.window).1 ▸ d.bounds
  have zb : z.level.Bounds := (z.relocate e.window).1 ▸ e.bounds
  have survive (hd : d.digit ≠ .third) : w.level.total + z.level.scale ≤ 5 * w.level.scale := by
    have ho : (w.label 3).2 = x n := (d.ordinary w 3 (by decide) (by decide)).mpr (by
      cases h : d.digit <;> simp [h, deletionIndex] at hd ⊢)
    have hmc : PrefixVisit u x m (w.pos 0) :=
      prefixVisit_of_longer (by unfold contextLength; omega) hm
    have hsum : w.pos 3 - w.pos 0 + minGap u m ≤ 5 * minGap u n :=
      (selected_predecessor_survives hu hex step hsmall hmc hs ho).2.2
    rw [w.total]
    have hp := w.mono (show 0 < 3 by decide)
    change (w.pos 3 : ℤ) - w.pos 0 + minGap u m ≤ 5 * (minGap u n : ℤ)
    omega
  have lower : w.level.scale ≤ z.level.scale := by
    change (minGap u n : ℤ) ≤ (minGap u m : ℤ)
    exact_mod_cast minGap_mono_length u step.1.le
  cases hd : d.digit
  · simp only [hd, keptVisits] at h1 h2
    have eq1 : z.level.first = w.level.first + w.level.second := by
      simp only [Window.level, h0, h1]
      omega
    have eq2 : z.level.second = w.level.third := by simp only [Window.level, h1, h2]
    exact ⟨lower, zb.secondLower.trans (eq2 ▸ wb.thirdUpper),
      eq1, eq2, survive (by simp [hd])⟩
  · simp only [hd, keptVisits] at h1 h2
    have eq1 : z.level.first = w.level.first := by simp only [Window.level, h0, h1]
    have eq2 : z.level.second = w.level.second + w.level.third := by
      simp only [Window.level, h1, h2]
      omega
    exact ⟨lower, zb.firstLower.trans (eq1 ▸ wb.firstUpper), eq1, eq2, survive (by simp [hd])⟩
  · simp only [hd, keptVisits] at h1 h2
    have eq1 : z.level.first = w.level.first := by simp only [Window.level, h0, h1]
    have eq2 : z.level.second = w.level.second := by simp only [Window.level, h1, h2]
    exact ⟨lower, zb.firstLower.trans (eq1 ▸ wb.firstUpper), eq1, eq2,
      skipped_third_gap d step w z hd h2⟩


/-- The last two transitions in 212 already force the same physical predecessor
to survive twice. The intermediate starts use left-letter positions throughout. -/
private theorem same_copy_survival
    {l : ℕ}
    (d : SpecialLevel u x a b n S hu hex) (e : SpecialLevel u x a b m S hu hex')
    (hd : d.digit = .first) (he : e.digit = .second)
    (hab : a ≠ b) (hx : LeftPair u x a b)
    (cutN : ∀ f, UsedFlank u x n f → ∃ t < S, PrefixVisit u x n t ∧ flank u n t = f)
    (cutM : ∀ f, UsedFlank u x m f → ∃ t < S, PrefixVisit u x m t ∧ flank u m t = f)
    (smallN : maxGap u (n + 2) < 5 * minGap u n)
    (smallM : maxGap u (m + 2) < 5 * minGap u m)
    (stepN : ConsecutiveSpecial u x n m) (stepM : ConsecutiveSpecial u x m l) :
    d.window.level.total + (minGap u l : ℤ) ≤ 5 * d.window.level.scale := by
  let v := prefixVisits u x n hu hex S
  let v' := prefixVisits u x m hu hex' S
  let L := max (contextLength u n) (max (contextLength u m) l)
  have firstOrd (w : Window u x n S hu hex) : (w.label 2).2 = x n ∧ (w.label 3).2 = x n :=
    ⟨(d.ordinary w 2 (by decide) (by decide)).mpr (by simp [hd, deletionIndex]),
     (d.ordinary w 3 (by decide) (by decide)).mpr (by simp [hd, deletionIndex])⟩
  have secondOrd (z : Window u x m S hu hex') : (z.label 1).2 = x m ∧ (z.label 3).2 = x m :=
    ⟨(e.ordinary z 1 (by decide) (by decide)).mpr (by simp [he, deletionIndex]),
     (e.ordinary z 3 (by decide) (by decide)).mpr (by simp [he, deletionIndex])⟩
  have hchoose : ∃ s ≥ v 0 + 1, u s ≠ (d.window.label 3).1 ∧ PrefixVisit u x L s := by
    rcases d.ordinary_left d.window 3 (by decide) (by decide) (firstOrd d.window).2 with h | h
    · obtain ⟨s, hs, hl, hc⟩ := with_left_context_late u x hu (hx L).2 (v 0 + 1)
      exact ⟨s, hs, fun eq => hab ((eq.trans h).symm.trans hl), hc⟩
    · obtain ⟨s, hs, hl, hc⟩ := with_left_context_late u x hu (hx L).1 (v 0 + 1)
      exact ⟨s, hs, fun eq => hab (hl.symm.trans (eq.trans h)), hc⟩
  obtain ⟨s, hs, hleft, hc⟩ := hchoose
  have hv0 : S ≤ v 0 := prefixVisits_ge_cut 0
  have hcN : PrefixVisit u x (contextLength u n) s :=
    prefixVisit_of_longer (le_max_left _ _) hc
  have hcM : PrefixVisit u x (contextLength u m) s :=
    prefixVisit_of_longer ((le_max_left _ _).trans (le_max_right _ _)) hc
  have hcL : PrefixVisit u x l s :=
    prefixVisit_of_longer ((le_max_right _ _).trans (le_max_right _ _)) hc
  have visit : PrefixVisit u x n s :=
    prefixVisit_of_longer (by unfold contextLength; omega) hcN
  have atN : ∃ i, v i = s := prefixVisits_index (by omega) visit
  obtain ⟨i, hi⟩ := atN
  obtain ⟨r, hr⟩ : ∃ r, i = r + 1 := by
    have hi' : i ≠ 0 := by intro h; rw [h] at hi; omega
    exact ⟨i - 1, by omega⟩
  let w : Window u x n S hu hex := ⟨r + 1, by change PrefixVisit u x (contextLength u n) (v (r + 1)); rwa [← hr, hi]⟩
  have w0 : w.pos 0 = s := by change v (r + 1) = s; rwa [← hr]
  have hleftN : u s ≠ (w.label 3).1 := by
    rw [(w.relocate d.window).2 3 (by decide) (by decide)]
    exact hleft
  have hm : PrefixVisit u x (contextLength u m) (w.pos 0) := w0 ▸ hcM
  obtain ⟨z, z0, z1, _⟩ := next_window (hex' := hex') d stepN w hm
  simp only [hd, keptVisits] at z1
  have z0s : z.pos 0 = s := z0.trans w0
  have left1 : (z.label 1).1 = (w.label 2).1 := congrArg u z1
  have left3 : (z.label 3).1 = (w.label 3).1 := by
    have hn := d.ordinary_left_ne w (show 0 < 2 by decide) (show 2 < 3 by decide) (by decide)
      (firstOrd w).1 (firstOrd w).2
    have hm := e.ordinary_left_ne z (show 0 < 1 by decide) (show 1 < 3 by decide) (by decide)
      (secondOrd z).1 (secondOrd z).2
    have hn2 := d.ordinary_left w 2 (by decide) (by decide) (firstOrd w).1
    have hn3 := d.ordinary_left w 3 (by decide) (by decide) (firstOrd w).2
    have hm3 := e.ordinary_left z 3 (by decide) (by decide) (secondOrd z).2
    rw [left1] at hm
    grind
  have hchosenN : flank u n (v (r + 1)) ≠ flank u n (v (r + 4)) := by
    intro h
    apply hleftN
    rw [← w0]
    exact congrArg Prod.fst h
  have sampleN := selected_predecessor_bound hu hex hab hx stepN.2.1 cutN smallN w.context hchosenN
  have copyM : PrefixVisit u x m (w.pos 0) :=
    prefixVisit_of_longer (by unfold contextLength; omega) hm
  obtain ⟨predM, conM, _⟩ :=
    selected_predecessor_survives hu hex stepN smallN copyM sampleN (firstOrd w).2
  let p := v r
  have pCut : S ≤ p := prefixVisits_ge_cut r
  have predM' : PrefixVisit u x m p := predM
  have conM' : Consecutive u m (p + 1) (s + 1) := by
    simpa only [p, w0] using (show Consecutive u m (p + 1) (w.pos 0 + 1) from conM)
  have atM : ∃ q, v' q = p := prefixVisits_index pCut predM'
  obtain ⟨q, hq⟩ := atM
  have nextM : v' (q + 1) = s := by
    have lt : v' q < s := by rw [hq]; have := conM'.1; omega
    apply prefixVisits_next_eq hu hex' lt (w0 ▸ copyM)
    intro t hqt hts ht
    change v' q < t at hqt
    rw [hq] at hqt
    exact conM'.2.2 (t + 1) (by omega) (by omega) (ht.trans predM'.symm)
  have zOrigin : z.origin = q + 1 := by
    have monoM : StrictMono v' := prefixVisits_mono
    apply monoM.injective
    exact z0s.trans nextM.symm
  have hchosenM : flank u m (v' (q + 1)) ≠ flank u m (v' (q + 4)) := by
    intro h
    apply hleftN
    rw [← left3, ← nextM]
    exact congrArg Prod.fst (show flank u m (v' (q + 1)) = z.label 3 from by
      simpa only [Window.label, Window.pos, zOrigin] using h)
  have contextM : PrefixVisit u x (contextLength u m) (v' (q + 1)) := nextM ▸ hcM
  have sampleM := selected_predecessor_bound hu hex' hab hx stepM.2.1 cutM smallM contextM hchosenM
  have copyL : PrefixVisit u x l (v' (q + 1)) := nextM ▸ hcL
  have ordinaryM : (flank u m (v' (q + 4))).2 = x m := by
    simpa only [Window.label, Window.pos, zOrigin] using (secondOrd z).2
  obtain ⟨predL, _, _⟩ :=
    selected_predecessor_survives hu hex' stepM smallM copyL sampleM ordinaryM
  change PrefixVisit u x l (v' q) at predL
  rw [hq] at predL
  have hps : p < s := by
    have h := prefixVisits_next (S := S) (hu := hu) (hex := hex) r
    have hlt : p < v (r + 1) := h.1
    exact w0 ▸ hlt
  have hbound : minGap u l ≤ s - p := min_le_prefixVisit_gap predL hcL hps
  have four : w.pos 3 - p ≤ maxGap u (n + 2) := sampleN.four_gap_bound
  have hsw : s < w.pos 3 := w0 ▸ w.mono (show 0 < 3 by decide)
  rw [← (w.relocate d.window).1, w.total, w0]
  change (w.pos 3 : ℤ) - s + minGap u l ≤ 5 * (minGap u n : ℤ)
  omega


private def FlankCut (u x : ℕ → A) (n S : ℕ) : Prop :=
  ∀ d, UsedFlank u x n d → ∃ t < S, PrefixVisit u x n t ∧ flank u n t = d

private theorem common_flank_cut (hu : UniformlyRecurrent u) (lengths : ℕ → ℕ) (k : ℕ) :
    ∃ S, ∀ i ≤ k, FlankCut u x (lengths i) S := by
  induction k with
  | zero =>
    obtain ⟨S, hS⟩ := exists_flank_cut (x := x) hu (lengths 0)
    exact ⟨S, fun i hi => Nat.eq_zero_of_le_zero hi ▸ hS⟩
  | succ k ih =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨T, hT⟩ := exists_flank_cut (x := x) hu (lengths (k + 1))
    refine ⟨max S T, fun i hi f hf => ?_⟩
    by_cases h : i ≤ k
    · obtain ⟨t, ht, hv, he⟩ := hS i h f hf
      exact ⟨t, ht.trans_le (le_max_left _ _), hv, he⟩
    · have eq : i = k + 1 := by omega
      rw [eq] at hf ⊢
      obtain ⟨t, ht, hv, he⟩ := hT f hf
      exact ⟨t, ht.trans_le (le_max_right _ _), hv, he⟩

/-- Nine consecutive transitions under the strict hypothesis supply all the finite
obstruction rows, with the scale given by the minimum gap of each actual length. -/
private theorem rows_of_nine_special_steps [Finite A] (hu : UniformlyRecurrent u)
    (hab : a ≠ b) (hx : LeftPair u x a b) (lengths : ℕ → ℕ)
    (steps : ∀ i < 9, ConsecutiveSpecial u x (lengths i) (lengths (i + 1)))
    (small : ∀ i ≤ 9, maxGap u (lengths i + 2) < 5 * minGap u (lengths i)) :
    ∃ (word : List Deletion) (level : ℕ → Level ℤ), word.length = 9 ∧ Rows word level ∧
      ∀ i ≤ 9, (level i).scale = (minGap u (lengths i) : ℤ) := by
  classical
  obtain ⟨S, hS⟩ := common_flank_cut (x := x) hu lengths 9
  have ex (i : ℕ) : ∃ s, PrefixVisit u x (lengths i) s := by
    obtain ⟨s, _, hs⟩ := (hx (lengths i)).1
    exact ⟨s, hs⟩
  have special (i : ℕ) (hi : i ≤ 9) : RightSpecialPrefix u x (lengths i) := by
    by_cases h : i < 9
    · exact (steps i h).2.1
    · rw [show i = 8 + 1 by omega]
      exact (steps 8 (by decide)).2.2.1
  let data (i : ℕ) (hi : i ≤ 9) : SpecialLevel u x a b (lengths i) S hu (ex i) :=
    Classical.choice (SpecialLevel.exists_level hab hx (special i hi) (hS i hi) (small i hi))
  let level (i : ℕ) : Level ℤ :=
    if h : i ≤ 9 then (data i h).window.level else ⟨0, 0, 0, 0⟩
  let word := List.ofFn (fun i : Fin 9 => (data i (by omega)).digit)
  have length : word.length = 9 := List.length_ofFn
  have read_digit {i : ℕ} {digit : Deletion} (h : word[i]? = some digit) :
      ∃ hi : i < 9, (data i hi.le).digit = digit := by
    rw [List.getElem?_ofFn] at h
    split at h
    · exact ⟨‹i < 9›, Option.some.inj h⟩
    · contradiction
  refine ⟨word, level, length, ?_, fun i hi => ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      have h : i ≤ 9 := by omega
      simpa only [level, dite_eq_left h] using (data i h).bounds
    · intro i digit hd
      obtain ⟨hi, hd'⟩ := read_digit hd
      have hj : i + 1 ≤ 9 := by omega
      simpa only [level, dite_eq_left hi.le, dite_eq_left hj, hd'] using
        transition (data i hi.le) (data (i + 1) hj) hab hx (hS i hi.le) (small i hi.le) (steps i hi)
    · intro i _ h1 h2
      obtain ⟨hi, h1'⟩ := read_digit h1
      obtain ⟨hj, h2'⟩ := read_digit h2
      have hrow :=
        same_copy_survival (data (i + 1) hi.le) (data (i + 2) hj.le) h1' h2' hab hx
          (hS _ hi.le) (hS _ hj.le) (small _ hi.le) (small _ hj.le) (steps _ hi) (steps _ hj)
      have hk : i + 3 ≤ 9 := by omega
      simpa only [level, dite_eq_left hi.le, dite_eq_left hk, Window.level] using hrow
  · simp only [level, dite_eq_left hi, Window.level]

/-- Every sufficiently far search can find a positive length with a fivefold
gap at the two-letter extension. The conclusion supplies an arbitrarily large witness. -/
theorem unbounded_five_mul_minGap_le_maxGap [Finite A] (u : ℕ → A)
    (hu : UniformlyRecurrent u) (ha : ¬ EventuallyPeriodicWord u) :
    ∀ N, ∃ n, N ≤ n ∧ 0 < n ∧ 5 * minGap u n ≤ maxGap u (n + 2) := by
  classical
  intro N
  by_contra h
  have small (n : ℕ) (hn : N ≤ n) (hp : 0 < n) :
      maxGap u (n + 2) < 5 * minGap u n := lt_of_not_ge (fun hg => h ⟨n, hn, hp, hg⟩)
  obtain ⟨x, a, b, hab, hpair⟩ := common_continuation u hu ha
  have hx : LeftPair u x a b := hpair
  have unbounded (N : ℕ) : ∃ n ≥ N, RightSpecialPrefix u x n := by
    apply right_special_unbounded u x hu ha _ N
    intro n
    obtain ⟨s, _, hs⟩ := (hx n).1
    exact ⟨s + 1, hs⟩
  obtain ⟨n₀, hn₀, hs₀⟩ := unbounded (max N 1)
  let next (n : {n // RightSpecialPrefix u x n}) : {n // RightSpecialPrefix u x n} :=
    let h := exists_next_special unbounded n.2
    ⟨Classical.choose h, (Classical.choose_spec h).2.2.1⟩
  let chain : ℕ → {n // RightSpecialPrefix u x n} :=
    Nat.rec ⟨n₀, hs₀⟩ (fun _ n => next n)
  let lengths (i : ℕ) := (chain i).val
  have steps (i : ℕ) : ConsecutiveSpecial u x (lengths i) (lengths (i + 1)) :=
    Classical.choose_spec (exists_next_special unbounded (chain i).2)
  have mono : Monotone lengths := (strictMono_nat_of_lt_succ fun i => (steps i).1).monotone
  have small' (i : ℕ) : maxGap u (lengths i + 2) < 5 * minGap u (lengths i) := by
    have hlo : n₀ ≤ lengths i := mono (Nat.zero_le i)
    exact small _ (by omega) (by omega)
  obtain ⟨word, level, hl, hr, scale⟩ :=
    rows_of_nine_special_steps hu hab hx lengths (fun i _ => steps i) (fun i _ => small' i)
  apply nine_impossible hl hr
  obtain ⟨i, j, hij, _, hm⟩ := minGap_spec u (lengths 0)
  rw [scale 0 (by decide), hm]
  omega

open scoped ENNReal Topology

/-- The finite-invariant class in Cassaigne's infimum question has product at least five. -/
theorem five_le_source_product [Finite A] (u : ℕ → A)
    (hi : indStar u < ⊤) (hr : rhoStar u < ⊤) :
    (5 : ℝ) ≤ ((indStar u).toReal - 1) * ((rhoStar u).toReal - 1) := by
  have hu := uniform_of_rhoStar_lt_top hr
  have ha := not_periodic_of_indStar_lt_top hi
  let I := (indStar u).toReal - 1
  let P := (rhoStar u).toReal - 1
  have hI : 0 ≤ I := sub_nonneg.mpr (by simpa using ENNReal.toReal_mono hi.ne (ind_one_le u))
  have hP : 0 ≤ P := sub_nonneg.mpr (by simpa using ENNReal.toReal_mono hr.ne (rho_one_le u hu))
  have upper (e : ℝ) (he : 0 < e) : 5 ≤ (I + e) * ((P + e) * (1 + 2 * e) + e) := by
    obtain ⟨NI, hIdx⟩ := eventually_le_real hi he
    obtain ⟨NR, hRec⟩ := eventually_le_real hr he
    obtain ⟨K, hK⟩ := exists_nat_gt e⁻¹
    obtain ⟨n, hn, hpos, hg⟩ := unbounded_five_mul_minGap_le_maxGap u hu ha (max NI (max NR K))
    obtain ⟨i, j, hij, hrep, hm⟩ := minGap_spec u n
    have hmpos : (0 : ℝ) < minGap u n := by exact_mod_cast (show 0 < minGap u n by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hpos
    have repeatBound := (index_lower_at_repeat hij hrep).trans
      ((le_iSup (fun s => exponent u s (n + (j - i))) i).trans (hIdx _ (by omega)))
    have idx := ENNReal.toReal_mono ENNReal.ofReal_ne_top repeatBound
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← hm,
      Nat.cast_add, ENNReal.toReal_ofReal (by positivity)] at idx
    have hnI : (n : ℝ) ≤ (I + e) * (minGap u n : ℝ) := by
      change ((n : ℝ) + minGap u n) / minGap u n ≤ (indStar u).toReal + e at idx
      have scaled := (div_le_iff₀ hmpos).mp idx
      dsimp [I]
      nlinarith only [scaled]
    have recBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRec (n + 2) (by omega))
    have hcast : n + 2 + maxGap u (n + 2) - 1 = n + 1 + maxGap u (n + 2) := by omega
    rw [recurrenceRatio, ite_eq_right (by omega), recurrenceFunction_eq u hu, hcast,
      ENat.toENNReal_coe, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at recBound
    push_cast at recBound
    have hM : (maxGap u (n + 2) : ℝ) ≤ (P + e) * ((n : ℝ) + 2) + 1 := by
      change ((n : ℝ) + 1 + maxGap u (n + 2)) / ((n : ℝ) + 2) ≤
        (rhoStar u).toReal + e at recBound
      have scaled := (div_le_iff₀ (show 0 < (n : ℝ) + 2 by positivity)).mp recBound
      dsimp [P]
      nlinarith only [scaled]
    have hKn : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    have hnE : 1 < (n : ℝ) * e :=
      (div_lt_iff₀ he).mp (by simpa [one_div] using hK.trans_le hKn)
    have hshift : (n : ℝ) + 2 ≤ (1 + 2 * e) * n := by nlinarith only [hnE]
    apply le_of_mul_le_mul_right _ hmpos
    calc
      5 * (minGap u n : ℝ) ≤ maxGap u (n + 2) := by exact_mod_cast hg
      _ ≤ (P + e) * ((n : ℝ) + 2) + 1 := hM
      _ ≤ ((P + e) * (1 + 2 * e) + e) * n := by
        have scaled := mul_le_mul_of_nonneg_left hshift (show 0 ≤ P + e by positivity)
        nlinarith only [scaled, hnE]
      _ ≤ ((P + e) * (1 + 2 * e) + e) * ((I + e) * (minGap u n : ℝ)) :=
        mul_le_mul_of_nonneg_left hnI (by positivity)
      _ = (I + e) * ((P + e) * (1 + 2 * e) + e) * (minGap u n : ℝ) := by ring
  have continuous : Continuous (fun e : ℝ => (I + e) * ((P + e) * (1 + 2 * e) + e)) := by fun_prop
  have limit : Tendsto (fun e : ℝ => (I + e) * ((P + e) * (1 + 2 * e) + e))
      (𝓝[>] 0) (𝓝 (I * P)) := by
    simpa [ContinuousWithinAt] using continuous.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds limit
    (Filter.Eventually.mono (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) upper)

end D5.S1.Words.ReturnWords.CassaigneFiveBound
