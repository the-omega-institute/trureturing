/- GID: D5/S1/Words/Permutations/Mamede/SingletonCount
   generality: G
   mirror-B: D5/B/S1/Words/Permutations/Mamede/SingletonCount
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The finite singleton commutation-class count belongs to zero, one, two, and four. -/

import Batteries.Tactic.OpenPrivate
import D5.S1.Words.Permutations.Mamede.CommutationClasses
import D5.S1.Words.Permutations.MamedeDeletionEquiv
import D5.S1.Words.Permutations.Mamede.ExcursionSpikes
import D5.S1.Words.Permutations.Mamede.ExtremeTurns

/-! The finite singleton commutation-class count belongs to zero, one, two, and four. -/

namespace D5.S1.Words.Permutations.Mamede.SingletonCount

open MamedeAdjacentWords MamedeCrossing MamedeGuardedWalk
open ExcursionSpikes (consecutive_chain)

/-! The remaining first-orientation endpoint configurations. -/

open private product_append position_val position_val_add_one product_fixed upper_fixed
  upper_endpoint_run lower_endpoint_run ascending_bounds descending_bounds
  ascending_left descending_left descending_right ascending_right nonempty_of_head reduced_suffix
  transfer_generator_bounds extremes_of_same_product consecutive_suffix next_after equal_length
  extreme_starter_unique ascending_split_last descending_split_first ascending_reverse
  from D5.S1.Words.Permutations.Mamede.ExtremeRuns
open private first_marker ascending_split_first reduced_prefix compare_before_extremes Words
  reverseEquiv same_left same_right exchanged_extremes_count
  from D5.S1.Words.Permutations.Mamede.ExtremeTurns

private theorem nonempty_head_form {w : List Nat} {k : Nat} (h : w.head? = some k) :
    w = k :: w.tail := by cases w <;> simp_all

private theorem extreme_direction (n m M : Nat) (w : List Nat)
    (hr : reducedWord n w) (hc : consecutive w)
    (hm : m ∈ w) (hM : M ∈ w) (hb : ∀ k ∈ w, m ≤ k ∧ k ≤ M) :
    wordProduct n w (position n (M + 1)) = position n m ∨
      wordProduct n w (position n m) = position n (M + 1) := by
  obtain ⟨j, p, q, hmj, hjn, hp, hep, hbp, hbq⟩ :=
    lower_endpoint_run n m w hr hc hm (fun k hk => (hb k hk).1)
  obtain ⟨i, t, v, hi, hiM, ht, het, hbt, hbv⟩ :=
    upper_endpoint_run n M w hr hc hM (fun k hk => (hb k hk).2)
  have hp' : w = p ++ m :: ((ascending m j).tail ++ q) := by
    exact hp.trans (congrArg (fun s => p ++ s ++ q) (nonempty_head_form (ascending_left m j)))
      |>.trans (by simp only [List.append_assoc, List.cons_append])
  have ht' : w = t ++ M :: ((descending M i).tail ++ v) := by
    exact ht.trans (congrArg (fun s => t ++ s ++ v) (nonempty_head_form (descending_left i M)))
      |>.trans (by simp only [List.append_assoc, List.cons_append])
  rcases compare_before_extremes w p _ t _ m M hp' ht'
    (fun hh => (Nat.lt_irrefl m) (hbp m hh))
    (fun hh => (Nat.lt_irrefl M) (hbt M hh)) with hno | hno
  · have hMj : M ≤ j := by
      rw [hp, List.mem_append, List.mem_append] at hM
      rcases hM with (h | h) | h
      · exact (hno h).elim
      · exact (ascending_bounds hmj h).2
      · exact (hbq M h).le
    have hj : j ∈ w := hp ▸ List.mem_append_left q
      (List.mem_append_right p (List.mem_of_getLast? (ascending_right m j hmj)))
    have he : j = M := (hb j hj).2.antisymm hMj
    exact Or.inl (he ▸ hep)
  · have him : i ≤ m := by
      rw [ht, List.mem_append, List.mem_append] at hm
      rcases hm with (h | h) | h
      · exact (hno h).elim
      · exact (descending_bounds hiM h).1
      · exact (hbv m h).le
    have hii : i ∈ w := ht ▸ List.mem_append_left v
      (List.mem_append_right t (List.mem_of_getLast? (descending_right i M hiM)))
    have he : i = m := him.antisymm (hb i hii).1
    exact Or.inr (he ▸ het)

private theorem last_min_run (n m : Nat) (σ : Equiv.Perm (Fin (n + 1)))
    (u : Words n σ) (hm : m ∈ u.val) (h : ∀ k ∈ u.val, m ≤ k) :
    ∃ j p q, m ≤ j ∧ j ≤ n ∧ u.val = p ++ descending j m ++ q ∧
      σ (position n m) = position n (j + 1) ∧
      (∀ k ∈ p, k < j) ∧ (∀ k ∈ q, m < k) := by
  let v := reverseEquiv n σ u
  obtain ⟨j, p, q, hmj, hjn, hv, hend, hp, hq⟩ :=
    lower_endpoint_run n m v.val v.property.1 v.property.2.1
      (List.mem_reverse.mpr hm) (fun k hk => h k (List.mem_reverse.mp hk))
  refine ⟨j, q.reverse, p.reverse, hmj, hjn, ?_, ?_, ?_, ?_⟩
  · have he := congrArg List.reverse hv
    simpa [v, reverseEquiv, List.reverse_append, List.append_assoc,
      ascending_reverse m j hmj] using he
  · rw [v.property.2.2] at hend
    simpa using (congrArg σ hend).symm
  · exact fun k hk => hq k (List.mem_reverse.mp hk)
  · exact fun k hk => hp k (List.mem_reverse.mp hk)

private theorem lower_fixed (n m : Nat) (w : List Nat) (hw : validWord n w)
    (hb : ∀ k ∈ w, m ≤ k) (x : Fin (n + 1)) (hx : x.val + 1 < m) :
    wordProduct n w x = x := by
  apply product_fixed
  intro k hk
  have hvalid := hw k hk
  have hbound := hb k hk
  constructor <;> intro heq <;> have hv := congrArg Fin.val heq
  · rw [position_val n k ⟨hvalid.1, by omega⟩] at hv
    omega
  · rw [position_val n (k + 1) ⟨by omega, by omega⟩] at hv
    omega

private theorem inverse_apply_equal {n : Nat} {σ : Equiv.Perm (Fin (n + 1))}
    {a b : Fin (n + 1)} (h : σ a = b) : σ⁻¹ b = a := by
  rw [← h]
  simp

private theorem oriented_bounds (n m M : Nat) (σ : Equiv.Perm (Fin (n + 1)))
    (u : Words n σ) (hm : m ∈ u.val) (hM : M ∈ u.val)
    (hb : ∀ k ∈ u.val, m ≤ k ∧ k ≤ M)
    (hy : σ (position n m) ≠ position n (M + 1)) :
    (Nat.card (Words n σ) ≤ 1) ∨
      ∃ i j, 1 ≤ m ∧ m < i ∧ i < M ∧ m < j ∧ j < M ∧ M ≤ n ∧
      σ (position n m) = position n (j + 1) ∧ σ (position n i) = position n (M + 1) ∧
      (∀ k : Fin (n + 1), k.val + 1 < m ∨ M + 1 < k.val + 1 → σ k = k) := by
  have hmpos := (u.property.1.1 m hm).1
  have hMn := (u.property.1.1 M hM).2
  obtain ⟨i, t, v, hi, hiM, ht, het, _, _⟩ :=
    upper_endpoint_run n M u.val u.property.1 u.property.2.1 hM (fun k hk => (hb k hk).2)
  rw [u.property.2.2] at het
  obtain ⟨j, p, q, hmj, hjn, hp, hep, _, _⟩ :=
    last_min_run n m σ u hm (fun k hk => (hb k hk).1)
  have hmi : m ≤ i := (hb i (ht ▸ List.mem_append_left v
    (List.mem_append_right t (List.mem_of_getLast? (descending_right i M hiM))))).1
  have hjM : j ≤ M := (hb j (hp ▸ List.mem_append_left q
    (List.mem_append_right p (List.mem_of_head? (descending_left m j))))).2
  have hmi' : m < i := by
    by_contra! h
    have he : i = m := by omega
    exact hy (he ▸ het)
  have hjM' : j < M := by
    by_contra! h
    have he : j = M := by omega
    exact hy (he ▸ hep)
  have bounds (w : Words n σ) : ∀ k ∈ w.val, m ≤ k ∧ k ≤ M :=
    transfer_generator_bounds n m M u.val w.val u.property.1 w.property.1
      (u.property.2.2.trans w.property.2.2.symm) hb
  have extremes (w : Words n σ) : m ∈ w.val ∧ M ∈ w.val :=
    extremes_of_same_product n m M u.val w.val u.property.1 w.property.1
      (u.property.2.2.trans w.property.2.2.symm) hm hM hb
  by_cases hjm : j = m
  · subst j
    left
    have head_eq (w : Words n σ) : w.val.head? = some m := by
      obtain ⟨k, s, t, hmk, hkn, hw, hwσ, hs, _⟩ :=
        last_min_run n m σ w (extremes w).1 (fun l hl => (bounds w l hl).1)
      have heq := congrArg Fin.val (hwσ.symm.trans hep)
      rw [position_val n (k + 1) ⟨by omega, by omega⟩,
        position_val n (m + 1) ⟨by omega, by omega⟩] at heq
      have hk : k = m := by omega
      subst k
      have hs0 : s = [] := by
        cases s with
        | nil => rfl
        | cons l s =>
          have hlt := hs l (by simp)
          have hl := bounds w l (hw ▸ List.mem_append_left t (List.mem_append_left _ (by simp)))
          omega
      simp [hw, hs0, descending_left]
    let : Subsingleton (Words n σ) := ⟨fun a b =>
      same_left n m M a b (bounds a) m (Or.inl rfl) (head_eq a) (head_eq b)⟩
    exact (Nat.card_of_subsingleton u).le
  · by_cases hiM' : i = M
    · subst i
      left
      have last_eq (w : Words n σ) : w.val.getLast? = some M := by
        obtain ⟨k, s, t, hk, hkM, hw, hwσ, _, htail⟩ :=
          upper_endpoint_run n M w.val w.property.1 w.property.2.1
            (extremes w).2 (fun l hl => (bounds w l hl).2)
        rw [w.property.2.2] at hwσ
        have hval := congrArg Fin.val (σ.injective (hwσ.trans het.symm))
        rw [position_val n k ⟨hk, by omega⟩, position_val n M ⟨by omega, by omega⟩] at hval
        have hk' : k = M := by omega
        subst k
        have ht0 : t = [] := by
          cases t with
          | nil => rfl
          | cons l t =>
            have hlt := htail l (by simp)
            have hl := bounds w l (hw ▸ List.mem_append_right _ (by simp))
            omega
        rw [hw, ht0, List.append_nil,
          List.getLast?_append_of_ne_nil _ (nonempty_of_head (descending_left M M))]
        exact descending_right M M (Nat.le_refl M)
      let : Subsingleton (Words n σ) := ⟨fun a b =>
        same_right n m M a b (bounds a) M (Or.inr rfl) (last_eq a) (last_eq b)⟩
      exact (Nat.card_of_subsingleton u).le
    · right
      refine ⟨i, j, hmpos, hmi', by omega, by omega, hjM', hMn, hep, het, ?_⟩
      rintro k (hk | hk)
      · rw [← u.property.2.2]
        exact lower_fixed n m u.val u.property.1.1 (fun l hl => (hb l hl).1) k hk
      · rw [← u.property.2.2]
        exact upper_fixed n M u.val u.property.1.1 (fun l hl => (hb l hl).2) k (by omega)

private theorem descending_split_last (m j : Nat) (h : m < j) :
    descending j m = descending j (m + 1) ++ [m] := by
  rw [← ascending_reverse m j h.le, ascending_split_first m j h, List.reverse_cons,
    ascending_reverse (m + 1) j (by omega)]

private theorem ascending_middle (m M : Nat) (h : m + 1 < M) :
    ascending m M = m :: (ascending (m + 1) (M - 1) ++ [M]) := by
  rw [ascending_split_first m M (by omega), ascending_split_last (m + 1) M h]

private theorem take_before_marker (k : Nat) (p q : List Nat) (hp : k ∉ p) :
    (p ++ k :: q).takeWhile (· != k) = p := by
  have ht : ∀ j ∈ p, (j != k) = true := by
    intro j hj
    simp only [bne_iff_ne]
    exact fun he => hp (he ▸ hj)
  simp [List.takeWhile_append_of_pos ht]

private theorem oriented_shape (n m M i j : Nat) (σ : Equiv.Perm (Fin (n + 1)))
    (w : Words n σ) (hm : m ∈ w.val) (hM : M ∈ w.val)
    (hb : ∀ k ∈ w.val, m ≤ k ∧ k ≤ M)
    (hmi : m < i) (hiM : i < M) (hmj : m < j) (hjM : j < M)
    (hx : σ (position n (M + 1)) = position n m)
    (hy : σ (position n m) = position n (j + 1))
    (hz : σ (position n i) = position n (M + 1)) :
    ∃ p q, sourceShape m M i j w.val p q := by
  have hmp := (w.property.1.1 m hm).1
  have hMn := (w.property.1.1 M hM).2
  obtain ⟨a, p, s, hma, han, hfirst, hfp, hbp, hbs⟩ :=
    last_min_run n m σ w hm (fun k hk => (hb k hk).1)
  obtain ⟨b, t, u, hmb, hbn, hmiddle, hmp', hbt, hbu⟩ :=
    lower_endpoint_run n m w.val w.property.1 w.property.2.1 hm (fun k hk => (hb k hk).1)
  obtain ⟨c, v, q, hc, hcM, hlast, hlp, hbv, hbq⟩ :=
    upper_endpoint_run n M w.val w.property.1 w.property.2.1 hM (fun k hk => (hb k hk).2)
  rw [w.property.2.2] at hmp' hlp
  have ha := congrArg Fin.val (hfp.symm.trans hy)
  have hh := congrArg Fin.val (σ.injective (hmp'.trans hx.symm))
  have hc' := congrArg Fin.val (σ.injective (hlp.trans hz.symm))
  rw [position_val n (a + 1) ⟨by omega, by omega⟩,
    position_val n (j + 1) ⟨by omega, by omega⟩] at ha
  rw [position_val n (b + 1) ⟨by omega, by omega⟩,
    position_val n (M + 1) ⟨by omega, by omega⟩] at hh
  rw [position_val n c ⟨hc, by omega⟩, position_val n i ⟨by omega, by omega⟩] at hc'
  have ea : a = j := by omega
  have eb : b = M := by omega
  have ec : c = i := by omega
  subst a b c
  let P := p ++ descending j (m + 1)
  let A := ascending (m + 1) (M - 1)
  have hfst : w.val = P ++ m :: s := by
    simpa [P, descending_split_last m j hmj, List.append_assoc] using hfirst
  have hmid : w.val = t ++ m :: (A ++ M :: u) := by
    simpa [A, ascending_middle m M (by omega), List.append_assoc] using hmiddle
  have hnoPM : M ∉ P ++ [m] := by
    simp only [P, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨?_, ?_⟩, by omega⟩
    · exact fun h => (by have := hbp M h; omega : False)
    · exact fun h => (by have := descending_bounds (by omega : m + 1 ≤ j) h; omega : False)
  have htM : M ∉ t := by
    have hh : w.val = v ++ M :: (descending (M - 1) i ++ q) := by
      simpa [descending_split_first i M hiM, List.append_assoc] using hlast
    have hv : m ∈ v := by
      rw [hlast, List.mem_append, List.mem_append] at hm
      rcases hm with (h | h) | h
      · exact h
      · have := descending_bounds hcM h
        omega
      · have := hbq m h
        omega
    exact (compare_before_extremes w.val t _ v _ m M hmid hh
      (fun hk => (Nat.lt_irrefl m) (hbt m hk))
      (fun hk => (Nat.lt_irrefl M) (hbv M hk))).resolve_right (fun h => h hv)
  have hpreM : M ∉ (t ++ m :: A) := by
    intro h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact htM h
    · omega
    · have := ascending_bounds (by omega : m + 1 ≤ M - 1) h
      omega
  have hcut₁ : w.val.takeWhile (· != M) = (P ++ [m]) ++ s.takeWhile (· != M) := by
    have h₁ : ∀ k ∈ P ++ [m], (k != M) = true := fun k hk => by
      simp only [bne_iff_ne]
      exact fun he => hnoPM (he ▸ hk)
    rw [show w.val = (P ++ [m]) ++ s by simpa [List.append_assoc] using hfst,
      List.takeWhile_append_of_pos h₁]
  have hcut₂ : w.val.takeWhile (· != M) = t ++ m :: A := by
    rw [show w.val = (t ++ m :: A) ++ M :: u by simpa [List.append_assoc] using hmid]
    exact take_before_marker M _ _ hpreM
  have hpre : P = t := by
    have he : P ++ m :: s.takeWhile (· != M) = t ++ m :: A := by
      simpa [List.append_assoc] using hcut₁.symm.trans hcut₂
    have hpnot : m ∉ t := fun hk => (Nat.lt_irrefl m) (hbt m hk)
    have ha : m ∉ A := fun hk => by
      have := ascending_bounds (by omega : m + 1 ≤ M - 1) hk
      omega
    have hpnot' : m ∉ P := by
      intro hk
      have h1 : (P ++ m :: s.takeWhile (· != M)).count m ≥ 2 := by
        simp only [List.count_append, List.count_cons_self]
        have := List.count_pos_iff.mpr hk
        omega
      rw [he] at h1
      simp [List.count_eq_zero_of_not_mem hpnot, List.count_eq_zero_of_not_mem ha] at h1
    exact ((List.append_cons_inj_of_notMem hpnot' (fun hk => by
      have := hbs m ((List.takeWhile_sublist (p := (· != M))).subset hk)
      omega)).mp he).1
  have hboundp : ∀ k ∈ p, m < k ∧ k < j := fun k hk =>
    ⟨hbt k (hpre ▸ List.mem_append_left _ hk), hbp k hk⟩
  have hvM : w.val = v ++ M :: (descending (M - 1) i ++ q) := by
    simpa [descending_split_first i M hiM, List.append_assoc] using hlast
  have hmid' : w.val = (t ++ m :: A) ++ M :: u := by
    simpa [List.append_assoc] using hmid
  have hu : u = descending (M - 1) i ++ q :=
    first_marker hpreM (fun hk => (Nat.lt_irrefl M) (hbv M hk)) (hmid'.symm.trans hvM)
  refine ⟨p, q, ?_, hboundp, fun k hk =>
    ⟨hbq k hk, hbu k (hu ▸ List.mem_append_right _ hk)⟩⟩
  rw [hmiddle, ← hpre, hu, ascending_split_first m M (by omega)]
  simp [P, fullExcursion, descending_split_last m j hmj, List.append_assoc]

private theorem descending_split (lo mid hi : Nat) (h : lo < mid ∧ mid ≤ hi) :
    descending hi lo = descending hi mid ++ descending (mid - 1) lo := by
  unfold descending
  rw [show hi - lo + 1 = (hi - mid + 1) + (mid - 1 - lo + 1) by omega,
    List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply]
  omega

private theorem product_fixed_outside (n l r : Nat) (w : List Nat)
    (hw : validWord n w) (hb : ∀ k ∈ w, l ≤ k ∧ k ≤ r)
    (x : Fin (n + 1)) (hx : x.val + 1 < l ∨ r < x.val) :
    wordProduct n w x = x := by
  rcases hx with hx | hx
  · exact lower_fixed n l w hw (fun k hk => (hb k hk).1) x hx
  · exact upper_fixed n r w hw (fun k hk => (hb k hk).2) x hx

private theorem short_excursion_fixed (n m M i j : Nat) (x : Fin (n + 1))
    (hm : 1 ≤ m) (hmj : m < j) (hji : j < i) (hiM : i < M) (hMn : M ≤ n)
    (hx : m < x.val + 1 ∧ x.val + 1 ≤ j) :
    wordProduct n (fullExcursion m M i j) x = x := by
  have hfix : wordProduct n (deletedExcursion m M (j + 1)) x = x := by
    let t := x.val + 1
    have ht : 1 ≤ t ∧ t ≤ n + 1 := ⟨by dsimp [t]; omega, x.isLt⟩
    have h := MamedeSourceAction.deletedExcursion_action n m M (j + 1) t hm
      (by omega) (by omega) hMn ht
    have he : (if t = m then j + 1 else if t = j + 1 then M + 1 else
        if t = M + 1 then m else t) = t := by
      dsimp [t]
      split_ifs <;> omega
    simpa only [he, t, position_val_add_one] using h
  by_cases he : i = j + 1
  · subst i
    simpa [deletedExcursion, fullExcursion] using hfix
  · let q := descending (i - 1) (j + 1)
    have hqvalid : validWord n q := fun k hk => by
      have := descending_bounds (by omega : j + 1 ≤ i - 1) hk
      omega
    have hqfix := lower_fixed n (j + 1) q hqvalid
      (fun k hk => (descending_bounds (by omega : j + 1 ≤ i - 1) hk).1) x (by omega)
    have hw : deletedExcursion m M (j + 1) = fullExcursion m M i j ++ q := by
      simp only [deletedExcursion, fullExcursion, Nat.add_sub_cancel]
      rw [descending_split (j + 1) i (M - 1) ⟨by omega, by omega⟩]
      simp [q, List.append_assoc]
    rwa [hw, product_append, Equiv.Perm.mul_apply, hqfix] at hfix

private theorem consecutive_prefix {p q : List Nat} (h : consecutive (p ++ q)) :
    consecutive p := by
  rw [consecutive_chain, List.isChain_append] at h
  exact (consecutive_chain _).mpr h.1

private theorem disjoint_shape_unique (n m M i j : Nat) (σ : Equiv.Perm (Fin (n + 1)))
    (hm : 1 ≤ m) (hmj : m < j) (hji : j < i) (hiM : i < M) (hMn : M ≤ n)
    (a b : Words n σ) (p q p' q' : List Nat)
    (ha : sourceShape m M i j a.val p q) (hb : sourceShape m M i j b.val p' q') :
    a = b := by
  let E := fullExcursion m M i j
  have hap : a.val = p ++ E ++ q := ha.1
  have hbp : b.val = p' ++ E ++ q' := hb.1
  have hvalp : validWord n p := fun k hk =>
    a.property.1.1 k (hap ▸ List.mem_append_left _ (List.mem_append_left _ hk))
  have hvalp' : validWord n p' := fun k hk =>
    b.property.1.1 k (hbp ▸ List.mem_append_left _ (List.mem_append_left _ hk))
  have hvalq : validWord n q := fun k hk => a.property.1.1 k (hap ▸ List.mem_append_right _ hk)
  have hvalq' : validWord n q' := fun k hk => b.property.1.1 k (hbp ▸ List.mem_append_right _ hk)
  have hpq : wordProduct n p * wordProduct n E * wordProduct n q =
      wordProduct n p' * wordProduct n E * wordProduct n q' := by
    rw [← product_append n p E, ← product_append n p' E,
      ← product_append n (p ++ E) q, ← product_append n (p' ++ E) q', ← hap, ← hbp,
      a.property.2.2, b.property.2.2]
  have heq : wordProduct n p = wordProduct n p' := by
    ext x
    by_cases hx : m < x.val + 1 ∧ x.val + 1 ≤ j
    · have hf := short_excursion_fixed n m M i j x hm hmj hji hiM hMn hx
      have hq := lower_fixed n (i + 1) q hvalq (fun k hk => (ha.2.2 k hk).1) x (by omega)
      have hq' := lower_fixed n (i + 1) q' hvalq' (fun k hk => (hb.2.2 k hk).1) x (by omega)
      have h := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => f x) hpq
      exact congrArg Fin.val (by
        simpa only [Equiv.Perm.mul_apply, hq, hq', E, hf] using h)
    · have hxo : x.val + 1 < m + 1 ∨ j - 1 < x.val := by omega
      rw [product_fixed_outside n (m + 1) (j - 1) p hvalp
        (fun k hk => by have := ha.2.1 k hk; omega) x hxo,
        product_fixed_outside n (m + 1) (j - 1) p' hvalp'
        (fun k hk => by have := hb.2.1 k hk; omega) x hxo]
  have heq' : wordProduct n q = wordProduct n q' := by
    rw [heq] at hpq
    exact mul_left_cancel hpq
  have hcast : E.head? = some j := by
    dsimp [E, fullExcursion]
    simp [descending_left, List.head?_append]
  have hend : E.getLast? = some i := by
    dsimp [E, fullExcursion]
    rw [List.getLast?_append_of_ne_nil _ (nonempty_of_head (descending_left _ _))]
    exact descending_right i (M - 1) (by omega)
  have hP (v w : List Nat) (h : consecutive (w ++ E ++ v))
      (hs : ∀ k ∈ w, m < k ∧ k < j) (hn : w ≠ []) :
      w.getLast? = some (j - 1) := by
    let k := w.getLast hn
    have hk : w.getLast? = some k := List.getLast?_eq_some_getLast hn
    have hk' := hs k (List.mem_of_getLast? hk)
    have hc : consecutive (w ++ (E ++ v)) := by simpa only [List.append_assoc] using h
    have hstep := next_after (l := j) hc hk (by simp [List.head?_append, hcast])
    rw [hk]
    congr 1
    omega
  have hQ (v w : List Nat) (h : consecutive (v ++ E ++ w))
      (hs : ∀ k ∈ w, i < k ∧ k < M) (hn : w ≠ []) :
      w.head? = some (i + 1) := by
    let k := w.head hn
    have hk : w.head? = some k := List.head?_eq_some_head hn
    have hk' := hs k (List.mem_of_head? hk)
    have hstep := next_after (k := i) h
      (by simpa only [List.getLast?_append_of_ne_nil _ (nonempty_of_head hcast)] using hend) hk
    rw [hk]
    congr 1
    omega
  have check (u v : List Nat) (hu : reducedWord n u) (hv : reducedWord n v)
      (hcu : consecutive u) (hcv : consecutive v) (he : wordProduct n u = wordProduct n v)
      (h : u ≠ [] → v ≠ [] → u.head? = v.head? ∧
        ∃ k, u.head? = some k ∧ ((∀ j ∈ u, k ≤ j) ∨ (∀ j ∈ u, j ≤ k))) : u = v := by
    have hlen := equal_length n u v hu hv he
    by_cases hn : u = []
    · rw [hn]
      exact (List.eq_nil_of_length_eq_zero (by simpa [hn] using hlen.symm)).symm
    · have hv' : v ≠ [] := fun he' =>
        hn (List.eq_nil_of_length_eq_zero (by simpa [he'] using hlen))
      exact extreme_starter_unique n u v hu hv hcu hcv he (h hn hv').1 (h hn hv').2
  have hpre : p = p' := by
    let u := reverseEquiv n (wordProduct n p)
      (⟨p, reduced_prefix (p := p) (q := E ++ q) (by
        simpa only [List.append_assoc] using
          (show reducedWord n (p ++ E ++ q) from hap ▸ a.property.1)),
        consecutive_prefix (p := p) (q := E ++ q) (by
        simpa only [List.append_assoc] using
          (show consecutive (p ++ E ++ q) from hap ▸ a.property.2.1)), rfl⟩)
    let v := reverseEquiv n (wordProduct n p')
      (⟨p', reduced_prefix (p := p') (q := E ++ q') (by
        simpa only [List.append_assoc] using
          (show reducedWord n (p' ++ E ++ q') from hbp ▸ b.property.1)),
        consecutive_prefix (p := p') (q := E ++ q') (by
        simpa only [List.append_assoc] using
          (show consecutive (p' ++ E ++ q') from hbp ▸ b.property.2.1)), rfl⟩)
    have h := check u.val v.val u.property.1 v.property.1 u.property.2.1 v.property.2.1
      (by rw [u.property.2.2, v.property.2.2, heq]) (by
        intro hu hv
        have hs := hP q p (hap ▸ a.property.2.1) ha.2.1 (by simpa [u, reverseEquiv] using hu)
        have ht := hP q' p' (hbp ▸ b.property.2.1) hb.2.1 (by simpa [v, reverseEquiv] using hv)
        refine ⟨by simpa [u, v, reverseEquiv] using hs.trans ht.symm, ⟨j - 1, ?_, ?_⟩⟩
        · simpa [u, reverseEquiv] using hs
        · right
          intro k hk
          have hx := (ha.2.1 k (List.mem_reverse.mp hk)).2
          omega)
    exact List.reverse_inj.mp h
  have hpost : q = q' := by
    apply check q q' (reduced_suffix (hap ▸ a.property.1)) (reduced_suffix (hbp ▸ b.property.1))
      (consecutive_suffix (hap ▸ a.property.2.1)) (consecutive_suffix (hbp ▸ b.property.2.1)) heq'
    intro hn hn'
    have hs := hQ p q (hap ▸ a.property.2.1) ha.2.2 hn
    have ht := hQ p' q' (hbp ▸ b.property.2.1) hb.2.2 hn'
    exact ⟨hs.trans ht.symm, i + 1, hs, Or.inl (fun k hk => (ha.2.2 k hk).1)⟩
  apply Subtype.ext
  rw [hap, hbp, hpre, hpost]

/-! Induction on a reduced representative. -/

private def allowed (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) : Prop :=
  Nat.card (Words n σ) ≤ 4 ∧ Nat.card (Words n σ) ≠ 3

private theorem allowed_of_small (n : Nat) (σ : Equiv.Perm (Fin (n + 1)))
    (h : Nat.card (Words n σ) ≤ 1) : allowed n σ := by
  unfold allowed
  omega

private theorem allowed_congr {n : Nat} {σ τ : Equiv.Perm (Fin (n + 1))}
    (e : Words n σ ≃ Words n τ) : allowed n τ → allowed n σ := by
  unfold allowed
  rw [Nat.card_congr e]
  exact id

private theorem oriented_case (n m M : Nat) (σ : Equiv.Perm (Fin (n + 1)))
    (u : Words n σ) (hm : m ∈ u.val) (hM : M ∈ u.val)
    (hb : ∀ k ∈ u.val, m ≤ k ∧ k ≤ M) (hlt : m < M)
    (hx : σ (position n (M + 1)) = position n m) :
    allowed n σ ∨ ∃ τ, ∃ e : Words n σ ≃ Words n τ, (e u).val.length < u.val.length := by
  by_cases hy : σ (position n m) = position n (M + 1)
  · exact Or.inl (exchanged_extremes_count n m M σ u hlt hm hM hb hy hx)
  rcases oriented_bounds n m M σ u hm hM hb hy with hs | hs
  · exact Or.inl (allowed_of_small n σ hs)
  obtain ⟨i, j, hm0, hmi, hiM, hmj, hjM, hMn, hj, hi, hfixed⟩ := hs
  have bounds (w : Words n σ) : ∀ k ∈ w.val, m ≤ k ∧ k ≤ M :=
    transfer_generator_bounds n m M u.val w.val u.property.1 w.property.1
      (u.property.2.2.trans w.property.2.2.symm) hb
  have extremes (w : Words n σ) : m ∈ w.val ∧ M ∈ w.val :=
    extremes_of_same_product n m M u.val w.val u.property.1 w.property.1
      (u.property.2.2.trans w.property.2.2.symm) hm hM hb
  have shapes (w : Words n σ) : ∃ p q, sourceShape m M i j w.val p q :=
    oriented_shape n m M i j σ w (extremes w).1 (extremes w).2 (bounds w)
      hmi hiM hmj hjM hx hj hi
  by_cases hji : j < i
  · left
    have : Subsingleton (Words n σ) := ⟨fun a b => by
      obtain ⟨p, q, ha⟩ := shapes a
      obtain ⟨p', q', hb⟩ := shapes b
      exact disjoint_shape_unique n m M i j σ hm0 hmj hji hiM hMn a b p q p' q' ha hb⟩
    exact allowed_of_small n σ (Nat.card_of_subsingleton u).le
  · right
    obtain ⟨p, q, hshape⟩ := shapes u
    have hnonosc := ExcursionSpikes.shaped_word_nonoscillating m M i j u.val p q
      hmi hiM hmj hjM hshape u.property.2.1
    have hnm : σ (position n m) ≠ position n m := by
      rw [hj]
      intro h
      have he := congrArg Fin.val h
      rw [position_val n (j + 1) ⟨by omega, by omega⟩,
        position_val n m ⟨hm0, by omega⟩] at he
      omega
    have hnM : σ (position n (M + 1)) ≠ position n (M + 1) := by
      rw [hx]
      intro h
      have he := congrArg Fin.val h
      rw [position_val n (M + 1) ⟨by omega, by omega⟩,
        position_val n m ⟨hm0, by omega⟩] at he
      omega
    have hs : exactSourceHypotheses n m M i j σ :=
      ⟨hm0, hmi, by omega, hjM, hMn, hx, hj, hi, hnm, hnM, hfixed, u.val, u.property, hnonosc⟩
    obtain ⟨e, h⟩ := MamedeDeletionEquiv.source_deletion_equiv n m M i j σ hs
    have hsource := MamedeShapeExtraction.source_shape_for_every_singleton n m M i j σ u.val
      ⟨hm0, hmi, by omega, hjM, hMn, hx, hj, hi, hfixed⟩ u.property
    obtain ⟨p', q', hshape'⟩ := hsource
    have ⟨_, hlen, hpos⟩ := h u p' q' hshape'
    exact ⟨_, e, by omega⟩

private theorem allowed_from_word (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) (u : Words n σ) :
    allowed n σ := by
  by_cases h0 : u.val = []
  · have : Subsingleton (Words n σ) := ⟨fun a b => by
      have he₁ := equal_length n a.val u.val a.property.1 u.property.1
        (a.property.2.2.trans u.property.2.2.symm)
      have he₂ := equal_length n b.val u.val b.property.1 u.property.1
        (b.property.2.2.trans u.property.2.2.symm)
      apply Subtype.ext
      have ea : a.val = [] := List.eq_nil_of_length_eq_zero (by simpa [h0] using he₁)
      have eb : b.val = [] := List.eq_nil_of_length_eq_zero (by simpa [h0] using he₂)
      exact ea.trans eb.symm⟩
    exact allowed_of_small n σ (Nat.card_of_subsingleton u).le
  let m := u.val.min h0
  let M := u.val.max h0
  have hm : m ∈ u.val := List.min_mem _
  have hM : M ∈ u.val := List.max_mem _
  have hb : ∀ k ∈ u.val, m ≤ k ∧ k ≤ M := fun k hk =>
    ⟨List.min_le_of_mem hk, List.le_max_of_mem hk⟩
  by_cases he : m = M
  · have : Subsingleton (Words n σ) := ⟨fun a b => by
      have single (w : Words n σ) : w.val.head? = some m ∧
          ∀ k ∈ w.val, m ≤ k ∧ k ≤ M := by
        have hw := transfer_generator_bounds n m M u.val w.val u.property.1 w.property.1
          (u.property.2.2.trans w.property.2.2.symm) hb
        have hm' := (extremes_of_same_product n m M u.val w.val u.property.1 w.property.1
          (u.property.2.2.trans w.property.2.2.symm) hm hM hb).1
        refine ⟨?_, hw⟩
        cases hh : w.val with
        | nil => simp [hh] at hm'
        | cons k t =>
          have hk := hw k (by rw [hh]; simp)
          simp [show k = m by omega]
      exact same_left n m M a b (single a).2 m (Or.inl rfl) (single a).1 (single b).1⟩
    exact allowed_of_small n σ (Nat.card_of_subsingleton u).le
  have hlt : m < M := by have := (hb m hm).2; omega
  have hstep : allowed n σ ∨ ∃ τ, ∃ e : Words n σ ≃ Words n τ,
      (e u).val.length < u.val.length := by
    have hd := extreme_direction n m M u.val u.property.1 u.property.2.1 hm hM hb
    rw [u.property.2.2] at hd
    rcases hd with hd | hd
    · exact oriented_case n m M σ u hm hM hb hlt hd
    · let r := reverseEquiv n σ
      rcases oriented_case n m M σ⁻¹ (r u) (List.mem_reverse.mpr hm) (List.mem_reverse.mpr hM)
        (fun k hk => hb k (List.mem_reverse.mp hk)) hlt (inverse_apply_equal hd) with h | h
      · exact Or.inl (allowed_congr r h)
      · obtain ⟨τ, e, ht⟩ := h
        exact Or.inr ⟨τ, r.trans e, by simpa [r, reverseEquiv] using ht⟩
  rcases hstep with h | ⟨τ, e, ht⟩
  · exact h
  · exact allowed_congr e (allowed_from_word n τ (e u))
termination_by u.val.length
decreasing_by exact ht

/-- Mamede–Santos–Soares Conjecture 5.1 for every positive rank and every
permutation, counted on the quotient of reduced words by commutations. -/
theorem singleton_commutation_class_count (n : Nat) (_hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    Nat.card (CommutationClasses.SingletonClasses n σ) ∈ ({0, 1, 2, 4} : Finset Nat) := by
  classical
  have hcard := Nat.card_congr (CommutationClasses.singletonClassEquiv n σ)
  rw [← hcard]
  by_cases h : Nonempty (Words n σ)
  · have ⟨hupper, hthree⟩ := allowed_from_word n σ h.some
    simp only [Finset.mem_insert, Finset.mem_singleton]
    change Nat.card (Words n σ) = 0 ∨ Nat.card (Words n σ) = 1 ∨
      Nat.card (Words n σ) = 2 ∨ Nat.card (Words n σ) = 4
    omega
  · have : IsEmpty (Words n σ) := not_nonempty_iff.mp h
    change Nat.card (Words n σ) ∈ _
    simp

#print axioms singleton_commutation_class_count

end D5.S1.Words.Permutations.Mamede.SingletonCount
