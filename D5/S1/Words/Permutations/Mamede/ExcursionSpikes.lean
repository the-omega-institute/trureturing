/- GID: D5/S1/Words/Permutations/Mamede/ExcursionSpikes
   generality: G
   mirror-B: D5/B/S1/Words/Permutations/Mamede/ExcursionSpikes
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: An interior excursion with three runs is nonoscillating. -/

import D5.S1.Words.Permutations.MamedeAdjacentWords

/-! The three runs of the source excursion force a strict peak in the segment lengths. -/

namespace D5.S1.Words.Permutations.Mamede.ExcursionSpikes

open MamedeAdjacentWords

theorem consecutive_chain (w : List Nat) :
    consecutive w ↔ w.IsChain (fun x y => x + 1 = y ∨ y + 1 = x) := by
  induction w using List.twoStepInduction with
  | nil => simp [consecutive]
  | singleton k => simp [consecutive]
  | cons_cons a b w _ ih => simp only [consecutive, List.isChain_cons_cons, ← ih b]

private theorem ascent (a b : Nat) : (ascending a b).IsChain (· < ·) := by
  rw [ascending, List.isChain_map, List.isChain_range]
  intro k _
  omega

private theorem descent (a b : Nat) (h : a ≤ b) :
    (descending b a).IsChain (· > ·) := by
  rw [descending, List.isChain_map, List.isChain_range]
  intro k hk
  omega

private theorem first_last_form (w : List Nat) (x y : Nat) (hxy : x ≠ y)
    (hx : w.head? = some x) (hy : w.getLast? = some y) :
    ∃ t, w = x :: (t ++ [y]) := by
  cases w with
  | nil => simp at hx
  | cons k w =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst k
    have h : w ≠ [] := by
      rintro rfl
      exact hxy (by simpa using hy)
    have hl : w.getLast h = y := by
      rw [List.getLast?_cons_of_ne_nil h, List.getLast?_eq_some_getLast h] at hy
      exact Option.some.inj hy
    exact ⟨w.dropLast, by rw [← hl, List.dropLast_append_getLast h]⟩

private theorem ascending_form (a b : Nat) (h : a < b) :
    ∃ t, ascending a b = a :: (t ++ [b]) := by
  apply first_last_form _ _ _ h.ne
  · simp [ascending, List.head?_range]
  · simp [ascending, List.getLast?_range]
    omega

private theorem descending_form (a b : Nat) (h : a < b) :
    ∃ t, descending b a = b :: (t ++ [a]) := by
  apply first_last_form _ _ _ h.ne'
  · simp [descending, List.head?_range]
  · simp [descending, List.getLast?_range]
    omega

private theorem change_incoming {a x b : Nat} (w : List Nat)
    (h₁ : a < b ↔ x < b) (h₂ : b < a ↔ b < x) :
    internalSpikes (a :: b :: w) = internalSpikes (x :: b :: w) := by
  cases w with
  | nil => rfl
  | cons c w => simp only [internalSpikes, h₁, h₂]

private theorem skip_monotone (a b : Nat) (s w : List Nat)
    (h : (a :: (s ++ [b])).IsChain (· < ·) ∨ (a :: (s ++ [b])).IsChain (· > ·)) :
    internalSpikes (a :: (s ++ b :: w)) = internalSpikes (a :: b :: w) := by
  induction s generalizing a with
  | nil => rfl
  | cons x s ih =>
    have shift (h : (a :: x :: (s ++ [b])).IsChain (· < ·) ∨
        (a :: x :: (s ++ [b])).IsChain (· > ·)) :
        internalSpikes (a :: x :: (s ++ b :: w)) = internalSpikes (x :: (s ++ b :: w)) ∧
        ((x :: (s ++ [b])).IsChain (· < ·) ∨ (x :: (s ++ [b])).IsChain (· > ·)) ∧
        (a < b ↔ x < b) ∧ (b < a ↔ b < x) := by
      rcases h with h | h
      · have h' := h.pairwise
        have hab := (List.pairwise_cons.mp h').1 b (by simp)
        have hxb := (List.pairwise_cons.mp (List.pairwise_cons.mp h').2).1 b (by simp)
        refine ⟨?_, Or.inl (by
          exact (List.pairwise_cons.mp h').2.isChain), by omega, by omega⟩
        cases s with
        | nil =>
          have hax := (List.pairwise_cons.mp h').1 x (by simp)
          simp [internalSpikes, show ¬ x < a by omega, show ¬ b < x by omega]
        | cons y s =>
          have hax := (List.pairwise_cons.mp h').1 x (by simp)
          have hxy := (List.pairwise_cons.mp (List.pairwise_cons.mp h').2).1 y (by simp)
          simp [internalSpikes, show ¬ x < a by omega, show ¬ y < x by omega]
      · have h' := h.pairwise
        have hab := (List.pairwise_cons.mp h').1 b (by simp)
        have hxb := (List.pairwise_cons.mp (List.pairwise_cons.mp h').2).1 b (by simp)
        refine ⟨?_, Or.inr (by
          exact (List.pairwise_cons.mp h').2.isChain), by omega, by omega⟩
        cases s with
        | nil =>
          have hax := (List.pairwise_cons.mp h').1 x (by simp)
          simp [internalSpikes, show ¬ a < x by omega, show ¬ x < b by omega]
        | cons y s =>
          have hax := (List.pairwise_cons.mp h').1 x (by simp)
          have hxy := (List.pairwise_cons.mp (List.pairwise_cons.mp h').2).1 y (by simp)
          simp [internalSpikes, show ¬ a < x by omega, show ¬ x < y by omega]
    obtain ⟨he, htail, h₁, h₂⟩ := shift h
    simpa only [List.cons_append] using (he.trans ((ih x htail).trans
      (change_incoming w h₁ h₂).symm))

private theorem cons_prefix {α : Type} (x : α) {u v : List α} (h : u <+: v) :
    x :: u <+: x :: v := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q, rfl⟩

private theorem scan_cons (a b c : Nat) (w : List Nat) :
    internalSpikes (a :: b :: c :: w) =
      if (a < b ∧ c < b) ∨ (b < a ∧ b < c) then b :: internalSpikes (b :: c :: w)
      else internalSpikes (b :: c :: w) := by rw [internalSpikes]

private theorem spikes_prefix (u r : List Nat) :
    internalSpikes u <+: internalSpikes (u ++ r) := by
  induction u using List.twoStepInduction with
  | nil => simp [internalSpikes]
  | singleton a => simp [internalSpikes]
  | cons_cons a b u _ ih =>
    cases u with
    | nil => simp [internalSpikes]
    | cons c u =>
      simp only [List.cons_append, internalSpikes]
      split
      · exact cons_prefix b (ih b)
      · exact ih b

private theorem spikes_suffix (p u : List Nat) :
    internalSpikes u <:+ internalSpikes (p ++ u) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases h : p ++ u with
    | nil =>
      rw [h] at ih
      simpa [List.cons_append, h, internalSpikes] using ih
    | cons b v =>
      cases v with
      | nil =>
        rw [h] at ih
        simpa [List.cons_append, h, internalSpikes] using ih
      | cons c v =>
        rw [h] at ih
        simp only [List.cons_append, h, internalSpikes]
        split
        · exact ih.trans (List.suffix_cons _ _)
        · exact ih

private theorem last_spike (p : List Nat) (a b z : Nat) :
    internalSpikes (p ++ [a, b, z]) = internalSpikes (p ++ [a, b]) ++
      (if (a < b ∧ z < b) ∨ (b < a ∧ b < z) then [b] else []) := by
  induction p using List.twoStepInduction with
  | nil => simp [internalSpikes]
  | singleton x =>
    simp only [List.singleton_append, internalSpikes]
    split <;> split <;> simp
  | cons_cons x y p _ ih =>
    cases p with
    | nil =>
      have he : internalSpikes [y, a, b, z] = internalSpikes [y, a, b] ++
          (if (a < b ∧ z < b) ∨ (b < a ∧ b < z) then [b] else []) :=
        ih y
      simp only [List.cons_append, List.nil_append]
      rw [scan_cons x y a [b, z], scan_cons x y a [b], he]
      split <;> rfl
    | cons c p =>
      simp only [List.cons_append, internalSpikes]
      split
      · simpa only [List.cons_append] using congrArg (List.cons y) (ih y)
      · exact ih y

private theorem lengths_infix (l w r : List Nat) :
    segmentLengths w <:+: segmentLengths (l ++ w ++ r) := by
  have hprefix (w r : List Nat) : segmentLengths w <+: segmentLengths (w ++ r) := by
    induction w using List.twoStepInduction with
    | nil => simp [segmentLengths]
    | singleton a => simp [segmentLengths]
    | cons_cons a b w _ ih =>
      simp only [List.cons_append, segmentLengths]
      exact cons_prefix _ (ih b)
  have hsuffix (l w : List Nat) : segmentLengths w <:+ segmentLengths (l ++ w) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      cases hl : l ++ w with
      | nil =>
        rw [hl] at ih
        simpa [List.cons_append, hl, segmentLengths] using ih
      | cons b r =>
        rw [hl] at ih
        simp only [List.cons_append, hl, segmentLengths]
        exact ih.trans (List.suffix_cons _ _)
  exact (hprefix w r).isInfix.trans (by
    rw [List.append_assoc]
    exact (hsuffix l (w ++ r)).isInfix)

private theorem weak_chain (w : List Nat) : weakIncreasing w ↔ w.IsChain (· ≤ ·) := by
  induction w using List.twoStepInduction with
  | nil => simp [weakIncreasing]
  | singleton a => simp [weakIncreasing]
  | cons_cons a b w _ ih => simp only [weakIncreasing, List.isChain_cons_cons, ← ih b]

private theorem weak_of_infix {u v : List Nat}
    (h : u <:+: v) (hv : weakIncreasing v) : weakIncreasing u := by
  obtain ⟨p, q, h⟩ := h
  rw [← h, weak_chain, List.isChain_append, List.isChain_append] at hv
  exact (weak_chain _).mpr hv.1.2.1

private theorem mark_turn (x a b : Nat) (s w : List Nat)
    (h : (a < x ∧ (a :: (s ++ [b])).IsChain (· < ·)) ∨
      (x < a ∧ (a :: (s ++ [b])).IsChain (· > ·))) :
    internalSpikes (x :: a :: (s ++ b :: w)) = a :: internalSpikes (a :: b :: w) := by
  have hchain := h.imp And.right And.right
  have hstep : internalSpikes (x :: a :: (s ++ b :: w)) =
      a :: internalSpikes (a :: (s ++ b :: w)) := by
    rcases h with ⟨hx, h⟩ | ⟨hx, h⟩
    · cases s with
      | nil =>
        have hb := (List.isChain_cons_cons.mp h).1
        rw [List.nil_append, scan_cons, ite_eq_left (Or.inr ⟨hx, hb⟩)]
      | cons c s =>
        have hc := (List.isChain_cons_cons.mp h).1
        rw [List.cons_append, scan_cons, ite_eq_left (Or.inr ⟨hx, hc⟩)]
    · cases s with
      | nil =>
        have hb := (List.isChain_cons_cons.mp h).1
        rw [List.nil_append, scan_cons, ite_eq_left (Or.inl ⟨hx, hb⟩)]
      | cons c s =>
        have hc := (List.isChain_cons_cons.mp h).1
        rw [List.cons_append, scan_cons, ite_eq_left (Or.inl ⟨hx, hc⟩)]
  rw [hstep, skip_monotone a b s w hchain]

private theorem padded_spikes (w : List Nat) (a b c d : Nat) (u v : List Nat)
    (hl : w = a :: b :: u) (hr : w = v ++ [c, d]) :
    internalSpikes (b :: w ++ [c]) <:+: spikes w := by
  have hlast : internalSpikes (w ++ [c]) = internalSpikes w ++
      (if c ≠ d then [d] else []) := by
    rw [hr, List.append_assoc]
    change internalSpikes (v ++ [c, d, c]) = internalSpikes (v ++ [c, d]) ++
      (if c ≠ d then [d] else [])
    rw [last_spike]
    by_cases h : c = d
    · simp [h]
    · simp [h, Ne.symm h]
  have hfirst : internalSpikes (b :: w ++ [c]) =
      (if a ≠ b then [a] else []) ++ internalSpikes (w ++ [c]) := by
    conv_lhs => rw [hl, List.cons_append, List.cons_append, List.cons_append, scan_cons]
    rw [hl]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hfirst, hlast]
  have hright : w.getLast! = d := by rw [hr]; simp
  rw [hl] at hright ⊢
  simp only [spikes, hright, List.cons_append]
  refine ⟨if a ≠ b then [] else [a], if c ≠ d then [] else [d], ?_⟩
  by_cases hab : a ≠ b <;> by_cases hcd : c ≠ d <;> simp [hab, hcd]

private theorem ascending_step (a b : Nat) (h : a < b) :
    ascending a b = a :: ascending (a + 1) b := by
  unfold ascending
  rw [show b - a + 1 = (b - (a + 1) + 1) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  simp [Nat.add_assoc, Nat.add_comm 1]

private theorem descending_step (a b : Nat) (h : a < b) :
    descending b a = b :: descending (b - 1) a := by
  unfold descending
  rw [show b - a + 1 = (b - 1 - a + 1) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.sub_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  omega

private theorem end_pair_of_length (w : List Nat) (h : 2 ≤ w.length) :
    ∃ v c d, w = v ++ [c,d] := by
  have hr : 2 ≤ w.reverse.length := by simpa using h
  cases he : w.reverse with
  | nil => simp [he] at hr
  | cons d t =>
    cases t with
    | nil => simp [he] at hr
    | cons c t =>
      exact ⟨t.reverse, c, d, by
        simpa [List.reverse_cons, List.append_assoc] using congrArg List.reverse he⟩

private theorem interior_length_block (m M i j : Nat) (w p q : List Nat)
    (hmi : m < i) (hiM : i < M) (hmj : m < j)
    (hshape : sourceShape m M i j w p q) :
    [j - m, M - m, M - i] <:+: segmentLengths (spikes w) := by
  obtain ⟨l, hl⟩ := descending_form m j hmj
  obtain ⟨t, ht⟩ := ascending_form m M (by omega)
  obtain ⟨r, hr⟩ := descending_form i M hiM
  have hd1 := descent m j hmj.le
  have ha := ascent m M
  have hd2 := descent i M hiM.le
  rw [hl] at hd1
  rw [ht] at ha
  rw [hr] at hd2
  have hat : ascending (m + 1) M = t ++ [M] := by
    rw [ascending_step m M (by omega)] at ht
    exact List.cons.inj ht |>.2
  have hrt : descending (M - 1) i = r ++ [i] := by
    rw [descending_step i M hiM] at hr
    exact List.cons.inj hr |>.2
  let W := j :: (l ++ m :: (t ++ M :: (r ++ [i])))
  have hw : w = p ++ W ++ q := by
    rw [hshape.1]
    simp [fullExcursion, hl, hat, hrt, W, List.append_assoc]
  have hwlen : 2 ≤ w.length := by
    simp only [hw, W, List.length_append, List.length_cons, List.length_nil]
    omega
  obtain ⟨v, c, d, hright⟩ := end_pair_of_length w hwlen
  obtain ⟨a, b, u, hleft⟩ : ∃ a b u, w = a :: b :: u := by
    cases w with
    | nil => simp at hwlen
    | cons a t =>
      cases t with
      | nil => simp at hwlen
      | cons b u => exact ⟨a,b,u,rfl⟩
  have hpad := padded_spikes w a b c d u v hleft hright
  have hstart : ∃ P x, b :: p = P ++ [x] ∧ x < j := by
    by_cases hp : p = []
    · subst p
      refine ⟨[], b, rfl, ?_⟩
      cases l with
      | nil =>
        have hl' := congrArg List.head? (List.cons.inj (hleft.symm.trans hw)).2
        have hb : b = m := by simpa [W] using hl'
        omega
      | cons k l =>
        have hl' := congrArg List.head? (List.cons.inj (hleft.symm.trans hw)).2
        have hb : b = k := by simpa [W] using hl'
        have hk := (List.isChain_cons_cons.mp hd1).1
        omega
    · let x := p.getLast hp
      have he : p.dropLast ++ [x] = p := List.dropLast_append_getLast hp
      refine ⟨b :: p.dropLast, x, by simp [he], ?_⟩
      exact (hshape.2.1 x (by rw [← he]; simp)).2
  have hend : ∃ y Q, q ++ [c] = y :: Q ∧ i < y := by
    cases q with
    | nil =>
      refine ⟨c, [], rfl, ?_⟩
      have hcR : (w.reverse).head? = some i := by
        rw [hw, List.append_nil]
        simp [W, List.reverse_append]
      have hcR2 : w.reverse = d :: c :: v.reverse := by simp [hright, List.reverse_append]
      have htwo : w.reverse = (W.reverse ++ p.reverse) := by
        rw [hw, List.append_nil, List.reverse_append]
      cases r with
      | nil =>
        have he := congrArg (fun w : List Nat => w.tail.head?) (hcR2.symm.trans htwo)
        have hci : c = M := by simpa [W, List.reverse_append] using he
        omega
      | cons k r =>
        let z := (k :: r).getLast (by simp)
        have hrev : (k :: r).reverse = z :: ((k :: r).dropLast).reverse := by
          have h := congrArg List.reverse (List.dropLast_append_getLast (List.cons_ne_nil k r))
          simpa [z, List.reverse_append] using h.symm
        have he := congrArg (fun w : List Nat => w.tail.head?) (hcR2.symm.trans htwo)
        have hcz : c = z := by
          have hzrev : r.reverse ++ [k] = z :: ((k :: r).dropLast).reverse := by
            simpa only [List.reverse_cons] using hrev
          simp only [W, List.reverse_append, List.reverse_cons, List.append_assoc,
            List.reverse_nil, List.nil_append, List.cons_append, List.tail_cons,
            List.head?_cons] at he
          have hhead (s : List Nat) : (r.reverse ++ k :: s).head? = some z := by
            rw [show r.reverse ++ k :: s = (r.reverse ++ [k]) ++ s by simp, hzrev]
            rfl
          rw [hhead] at he
          exact Option.some.inj he
        have hz : z ∈ k :: r := List.getLast_mem _
        have hpair := hd2.pairwise
        have hlast := (List.pairwise_append.mp (List.pairwise_cons.mp hpair).2).2.2
          z hz i (by simp)
        omega
    | cons y Q => exact ⟨y, Q ++ [c], rfl, (hshape.2.2 y (by simp)).1⟩
  obtain ⟨P, x, hP, hx⟩ := hstart
  obtain ⟨y, Q, hQ, hy⟩ := hend
  have hform : b :: w ++ [c] = P ++ (x :: (W ++ [y])) ++ Q := by
    rw [hw]
    have he : b :: (p ++ W ++ q) ++ [c] = (b :: p) ++ W ++ (q ++ [c]) := by
      simp only [List.cons_append, List.append_assoc]
    rw [he, hP, hQ]
    simp [List.append_assoc]
  have hscan : internalSpikes (x :: (W ++ [y])) = [j,m,M,i] := by
    simp only [W, List.cons_append, List.append_assoc, List.nil_append]
    rw [mark_turn x j m l (t ++ M :: (r ++ i :: [y])) (Or.inr ⟨hx, hd1⟩),
      mark_turn j m M t (r ++ i :: [y]) (Or.inl ⟨hmj, ha⟩),
      mark_turn m M i r [y] (Or.inr ⟨by omega, hd2⟩)]
    rw [scan_cons M i y []]
    simp [show (M < i ∧ y < i) ∨ (i < M ∧ i < y) by omega, internalSpikes]
  have hInfP : [j,m,M,i] <:+: internalSpikes (b :: w ++ [c]) := by
    rw [hform, ← hscan]
    exact (spikes_prefix _ _).isInfix.trans (by
      rw [List.append_assoc]
      exact (spikes_suffix P _).isInfix)
  have hInf := hInfP.trans hpad
  obtain ⟨L,R,hLR⟩ := hInf
  have h := lengths_infix L [j,m,M,i] R
  rw [hLR] at h
  simpa [segmentLengths, Nat.sub_eq_zero_of_le (show m ≤ j by omega),
    Nat.sub_eq_zero_of_le (show m ≤ M by omega),
    Nat.sub_eq_zero_of_le (show i ≤ M by omega)] using h

/-- The prescribed excursion forces a contiguous strict-peak length block.
The final descending run truncates at `M - 1` when `i ≥ M`. -/
theorem shaped_word_nonoscillating (m M i j : Nat) (w p q : List Nat)
    (hmi : m < i) (hmj : m < j) (hjM : j < M)
    (hshape : sourceShape m M i j w p q) :
    let lengths := segmentLengths (spikes w)
    [j - m, M - m, M - min i (M - 1)] <:+: lengths ∧
      ¬ (weakIncreasing lengths ∨ weakIncreasing lengths.reverse) := by
  let k := min i (M - 1)
  have hmk : m < k := by dsimp [k]; omega
  have hkM : k < M := by dsimp [k]; omega
  have hshape' : sourceShape m M k j w p q := by
    by_cases hiM : i < M
    · simpa [k, Nat.min_eq_left (show i ≤ M - 1 by omega)] using hshape
    · have hq : q = [] := by
        cases q with
        | nil => rfl
        | cons a t =>
          have h := hshape.2.2 a (by simp)
          omega
      subst q
      have hk : k = M - 1 := by dsimp [k]; omega
      have hdesc : descending (M - 1) i = descending (M - 1) k := by
        rw [hk]
        simp [descending, Nat.sub_eq_zero_of_le (show M - 1 ≤ i by omega)]
      refine ⟨?_, hshape.2.1, by simp⟩
      rw [hshape.1]
      simp only [fullExcursion, hdesc]
  have hseg := interior_length_block m M k j w p q hmk hkM hmj hshape'
  change [j - m, M - m, M - k] <:+: segmentLengths (spikes w) ∧
    ¬ (weakIncreasing (segmentLengths (spikes w)) ∨
      weakIncreasing (segmentLengths (spikes w)).reverse)
  refine ⟨hseg, ?_⟩
  intro ho
  rcases ho with hi | hd
  · have h := weak_of_infix hseg hi
    simp [weakIncreasing] at h
    omega
  · have hrev : [M - k, M - m, j - m] <:+: (segmentLengths (spikes w)).reverse := by
      obtain ⟨p,q,he⟩ := hseg
      exact ⟨q.reverse, p.reverse, by
        simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse he⟩
    have h := weak_of_infix hrev hd
    simp [weakIncreasing] at h
    omega

end D5.S1.Words.Permutations.Mamede.ExcursionSpikes
