/- GID: D5/S1/Words/Permutations/Mamede/ExtremeTurns
   generality: G
   mirror-B: none(waiver:internal-singleton-count-proof)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exchanged extreme positions constrain the count through four endpoint slots. -/

module

import all D5.S1.Words.Permutations.Mamede.ExtremeRuns
import D5.S1.Words.Permutations.Mamede.CommutationClasses

/-! Exchanged extreme positions constrain the count through four endpoint slots. -/

namespace D5.S1.Words.Permutations.Mamede.SingletonCount

open MamedeAdjacentWords MamedeCrossing MamedeGuardedWalk

private theorem ascending_split_last (m M : Nat) (h : m < M) :
    ascending m M = ascending m (M - 1) ++ [M] := by
  unfold ascending
  rw [show M - m + 1 = (M - 1 - m + 1) + 1 by omega,
    List.range_succ, List.map_append]
  simp
  omega

private theorem descending_split_first (m M : Nat) (h : m < M) :
    descending M m = M :: descending (M - 1) m := by
  unfold descending
  rw [show M - m + 1 = (M - 1 - m + 1) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.sub_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  omega

private theorem ascending_reverse (m M : Nat) (h : m ≤ M) :
    (ascending m M).reverse = descending M m := by
  unfold ascending descending
  apply List.ext_getElem
  · simp
  · intro k hk _
    have hlen : k < M - m + 1 := by simpa using hk
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range]
    omega

private theorem ascending_moves_top (n m M : Nat) (hm : 1 ≤ m) (h : m ≤ M ∧ M ≤ n) :
    wordProduct n (ascending m M) (position n (M + 1)) = position n m := by
  by_cases he : m = M
  · subst M
    simp [ascending, wordProduct, adjacent_position]
  · rw [ascending_split_last m M (by omega), product_append, Equiv.Perm.mul_apply]
    have hs : wordProduct n [M] (position n (M + 1)) = position n M := by
      simp [wordProduct, adjacent_position]
    rw [hs]
    have hrec := ascending_moves_top n m (M - 1) hm ⟨by omega, by omega⟩
    simpa only [show M - 1 + 1 = M by omega] using hrec
termination_by M
decreasing_by omega

private theorem full_turn_product (n m M : Nat) (hm : 1 ≤ m) (h : m < M ∧ M ≤ n) :
    wordProduct n (ascending m M ++ descending (M - 1) m) =
      Equiv.swap (position n m) (position n (M + 1)) := by
  let U := wordProduct n (ascending m (M - 1))
  have hmove : U (position n M) = position n m := by
    simpa only [U, show M - 1 + 1 = M by omega] using
      ascending_moves_top n m (M - 1) hm ⟨by omega, by omega⟩
  have hfix : U (position n (M + 1)) = position n (M + 1) := by
    apply upper_fixed n (M - 1)
    · exact fun k hk => by have := ascending_bounds (by omega : m ≤ M - 1) hk; omega
    · exact fun k hk => (ascending_bounds (by omega : m ≤ M - 1) hk).2
    · rw [position_val n _ ⟨by omega, by omega⟩]; omega
  rw [← ascending_reverse m (M - 1) (by omega), product_append, product_reverse,
    ascending_split_last m M h.1, product_append]
  change (U * adjacent n M) * U⁻¹ = _
  rw [adjacent_position, Equiv.mul_swap_eq_swap_mul, hmove, hfix, mul_assoc,
    mul_inv_cancel, mul_one]

private theorem first_marker {p q u v : List Nat} {k : Nat}
    (hp : k ∉ p) (hu : k ∉ u) (h : p ++ k :: q = u ++ k :: v) : q = v := by
  have cut (p q : List Nat) (hp : k ∉ p) :
      (p ++ k :: q).dropWhile (· != k) = k :: q := by
    rw [List.dropWhile_append_of_pos]
    · simp
    · intro a ha
      simp only [bne_iff_ne]
      exact fun he => hp (he ▸ ha)
  have he := congrArg (fun w => List.dropWhile (· != k) w) h
  rw [cut p q hp, cut u v hu] at he
  exact (List.cons.inj he).2

/-! Removing a turn through both extreme generators. -/

private theorem smallest_full_turn (n m M : Nat) (w : List Nat)
    (hw : reducedWord n w) (hc : consecutive w) (h : m < M)
    (hstart : w.head? = some m) (hM : M ∈ w)
    (hbound : ∀ k ∈ w, m ≤ k ∧ k ≤ M)
    (hend : wordProduct n w (position n m) = position n (M + 1)) :
    ∃ p q, w = p ++ q ∧ p ≠ [] ∧
      wordProduct n p = Equiv.swap (position n m) (position n (M + 1)) ∧
      (∀ k ∈ q, m < k ∧ k < M) ∧ (q = [] ∨ q.head? = some (m + 1)) ∧
      p.reverse = p := by
  have hm := (hw.1 m (List.mem_of_head? hstart)).1
  have hMn := (hw.1 M hM).2
  obtain ⟨u, hu, _, hbu⟩ := smallest_start_run n m M w hw hc hstart hM hbound
  obtain ⟨i, t, q, hi, hiM, ht, hit, hbt, hbq⟩ :=
    upper_endpoint_run n M w hw hc hM (fun k hk => (hbound k hk).2)
  have heim := congrArg Fin.val ((wordProduct n w).injective (hit.trans hend.symm))
  rw [position_val n i ⟨hi, by omega⟩, position_val n m ⟨hm, by omega⟩] at heim
  have he : i = m := by omega
  subst i
  have hcut : u = descending (M - 1) m ++ q := by
    apply first_marker (p := ascending m (M - 1)) (u := t) (k := M)
    · intro hh
      have := ascending_bounds (by omega : m ≤ M - 1) hh
      omega
    · intro hh
      have := hbt M hh
      omega
    · simpa [ascending_split_last m M h, descending_split_first m M h, List.append_assoc]
        using hu.symm.trans ht
  let p := ascending m M ++ descending (M - 1) m
  have hw' : w = p ++ q := by rw [hu, hcut]; simp [p, List.append_assoc]
  refine ⟨p, q, hw', ?_, full_turn_product n m M hm ⟨h, hMn⟩, ?_, ?_, ?_⟩
  · simp [p, ascending]
  · exact fun k hk => ⟨hbq k hk, hbu k (hcut ▸ List.mem_append_right _ hk)⟩
  · cases q with
    | nil => exact Or.inl rfl
    | cons k q =>
      right
      have hp' : p.getLast? = some m := by
        rw [List.getLast?_append_of_ne_nil _ (nonempty_of_head (descending_left m (M - 1)))]
        exact descending_right m (M - 1) (by omega)
      have hn := next_after (hw' ▸ hc) hp' (show (k :: q).head? = some k by rfl)
      have hmk := hbq k (by simp)
      simp
      omega
  · dsimp [p]
    rw [ascending_split_last m M h, ← ascending_reverse m (M - 1) (by omega)]
    simp [List.reverse_append, List.append_assoc]

private theorem largest_full_turn (n m M : Nat) (w : List Nat)
    (hw : reducedWord n w) (hc : consecutive w) (h : m < M)
    (hstart : w.head? = some M) (hm : m ∈ w)
    (hbound : ∀ k ∈ w, m ≤ k ∧ k ≤ M)
    (hend : wordProduct n w (position n (M + 1)) = position n m) :
    ∃ p q, w = p ++ q ∧ p ≠ [] ∧
      wordProduct n p = Equiv.swap (position n m) (position n (M + 1)) ∧
      (∀ k ∈ q, m < k ∧ k < M) ∧ (q = [] ∨ q.head? = some (M - 1)) ∧
      p.reverse = p := by
  have Hm := hw.1 m hm
  have HM := hw.1 M (List.mem_of_head? hstart)
  let l := n + 1 - M
  let r := n + 1 - m
  have hrev (u v : List Nat) : reflect n (u ++ v) = reflect n u ++ reflect n v :=
    List.map_append
  have hw' := reduced_reflect n w hw
  have hh : (reflect n w).head? = some l := by simp [reflect, hstart, l]
  have hb : ∀ k ∈ reflect n w, l ≤ k ∧ k ≤ r := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    have := hbound j hj
    dsimp [l, r]
    omega
  have hlpos : (position n l).rev = position n (M + 1) := by
    rw [rev_position n l ⟨by dsimp [l]; omega, by dsimp [l]; omega⟩]
    congr 1
    dsimp [l]
    omega
  have hrpos : (position n (r + 1)).rev = position n m := by
    rw [rev_position n (r + 1) ⟨by dsimp [r]; omega, by dsimp [r]; omega⟩]
    congr 1
    dsimp [r]
    omega
  have h' : wordProduct n (reflect n w) (position n l) = position n (r + 1) := by
    rw [product_reflect n w hw.1]
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, hlpos, hend, ← hrpos, Fin.rev_rev]
  obtain ⟨p, q, hword, hp, hprod, hq, hhead, hpal⟩ :=
    smallest_full_turn n l r (reflect n w) hw'
      (consecutive_reflect n w hw.1 hc) (by dsimp [l, r]; omega) hh
      (List.mem_map.mpr ⟨m, hm, rfl⟩) hb h'
  have hword' := congrArg (reflect n) hword
  rw [reflect_reflect n w hw.1, hrev] at hword'
  have hvalid : validWord n p := fun k hk =>
    hw'.1 k (hword ▸ List.mem_append_left q hk)
  have hqupper : ∀ k ∈ q, k ≤ n := fun k hk => (hw'.1 k (hword ▸ List.mem_append_right p hk)).2
  refine ⟨reflect n p, reflect n q, hword', by simpa [reflect] using hp, ?_, ?_, ?_, ?_⟩
  · let R : Equiv.Perm (Fin (n + 1)) := Fin.revPerm
    have hR : R * R = 1 := by ext x; simp [R, Equiv.Perm.mul_apply]
    rw [product_reflect n p hvalid, hprod]
    change R * Equiv.swap (position n l) (position n (r + 1)) * R = _
    rw [Equiv.mul_swap_eq_swap_mul, mul_assoc, hR, mul_one]
    change Equiv.swap (position n l).rev (position n (r + 1)).rev = _
    rw [hlpos, hrpos, Equiv.swap_comm]
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    have := hq j hj
    have := hqupper j hj
    dsimp [l, r] at *
    omega
  · rcases hhead with rfl | hhead
    · exact Or.inl rfl
    · right
      simp [reflect, hhead, l]
      omega
  · rw [reflect, ← List.map_reverse, hpal]

private theorem inner_product_commutes (n m M : Nat) (w : List Nat)
    (hw : validWord n w) (hb : ∀ k ∈ w, m < k ∧ k < M)
    (hm : 1 ≤ m) (hmM : m ≤ M) (hM : M ≤ n) :
    Commute (wordProduct n w) (Equiv.swap (position n m) (position n (M + 1))) := by
  have hfix (t : Nat) (ht : t = m ∨ t = M + 1) (hval : 1 ≤ t ∧ t ≤ n + 1) :
      wordProduct n w (position n t) = position n t := by
    apply product_fixed
    intro k hk
    have hv := hw k hk
    have hs := hb k hk
    constructor <;> intro he <;> have hv' := congrArg Fin.val he
    · rw [position_val n t hval, position_val n k ⟨hv.1, by omega⟩] at hv'
      omega
    · rw [position_val n t hval, position_val n (k + 1) ⟨by omega, by omega⟩] at hv'
      omega
  change wordProduct n w * _ = _ * wordProduct n w
  rw [Equiv.mul_swap_eq_swap_mul, hfix m (Or.inl rfl) ⟨hm, by omega⟩,
    hfix (M + 1) (Or.inr rfl) ⟨by omega, by omega⟩]

/-- Representatives starting at the two opposite generator extremes force
the underlying permutation to be an involution. -/
private theorem two_extreme_starters_involution (n m M : Nat) (a b : List Nat)
    (ha : reducedWord n a) (hb : reducedWord n b)
    (hca : consecutive a) (hcb : consecutive b)
    (he : wordProduct n a = wordProduct n b)
    (hmina : a.head? = some m) (hmaxb : b.head? = some M)
    (hab : ∀ k ∈ a, m ≤ k ∧ k ≤ M) (hbb : ∀ k ∈ b, m ≤ k ∧ k ≤ M) :
    wordProduct n a * wordProduct n a = 1 := by
  have hm := List.mem_of_head? hmina
  have hM := List.mem_of_head? hmaxb
  have hMm := (hab m hm).2
  have ⟨hm', hM'⟩ : m ∈ b ∧ M ∈ a := by
    constructor
    · by_contra hbad
      apply (show ¬ m + 1 ≤ m by omega)
      exact lower_bound_of_same_product n (m + 1) b a hb ha he.symm
        (fun k hk => by have := (hbb k hk).1; have : m ≠ k := fun e => hbad (e ▸ hk); omega) m hm
    · by_contra hbad
      have hpos := (hb.1 M hM).1
      apply (show ¬ M ≤ M - 1 by omega)
      exact upper_bound_of_same_product n (M - 1) a b ha hb he
        (fun k hk => by have := (hab k hk).2; have : M ≠ k := fun e => hbad (e ▸ hk); omega) M hM
  obtain ⟨s, hs, hlow, hsb⟩ := smallest_start_run n m M a ha hca hmina hM' hab
  by_cases hsame : m = M
  · subst M
    have hs0 : s = [] := by
      cases s with
      | nil => rfl
      | cons k s =>
        have h1 := hsb k (by simp)
        have h2 := hab k (hs ▸ List.mem_append_right _ (by simp))
        omega
    simp [hs, hs0, ascending, wordProduct, adjacent]
  · have hlt : m < M := by omega
    have ⟨_, _, hhigh, _⟩ := largest_start_run n m M b hb hcb hmaxb hm' hbb
    rw [← he] at hhigh
    obtain ⟨p, u, hau, hp, hprod, hu, hheadu, _⟩ :=
      smallest_full_turn n m M a ha hca hlt hmina hM' hab hhigh
    obtain ⟨q, v, hbv, _, hprod', hv, hheadv, _⟩ :=
      largest_full_turn n m M b hb hcb hlt hmaxb hm' hbb (he ▸ hlow)
    let T := Equiv.swap (position n m) (position n (M + 1))
    have hT : T * T = 1 := by simp [T]
    have htail : wordProduct n u = wordProduct n v := by
      rw [hau, hbv, product_append, product_append, hprod, hprod'] at he
      exact mul_left_cancel he
    have hru := reduced_suffix (hau ▸ ha)
    have hrv := reduced_suffix (hbv ▸ hb)
    have hlen := equal_length n u v hru hrv htail
    have ht : wordProduct n u * wordProduct n u = 1 := by
      rcases hheadu with hnil | hheadu
      · simp [hnil, wordProduct]
      · have hheadv' := hheadv.resolve_left (fun hnil =>
          nonempty_of_head hheadu (List.eq_nil_of_length_eq_zero (by simpa [hnil] using hlen)))
        exact two_extreme_starters_involution n (m + 1) (M - 1) u v hru hrv
          (consecutive_suffix (hau ▸ hca)) (consecutive_suffix (hbv ▸ hcb)) htail
          hheadu hheadv'
          (fun k hk => by have := hu k hk; omega) (fun k hk => by have := hv k hk; omega)
    have hcomm := inner_product_commutes n m M u hru.1 hu (ha.1 m hm).1 hMm (hb.1 M hM).2
    change Commute (wordProduct n u) T at hcomm
    rw [hau, product_append, hprod]
    change (T * wordProduct n u) * (T * wordProduct n u) = 1
    calc
      _ = T * (wordProduct n u * T) * wordProduct n u := by group
      _ = (T * T) * (wordProduct n u * wordProduct n u) := by rw [hcomm.eq]; group
      _ = 1 := by rw [hT, ht, one_mul]
termination_by a.length
decreasing_by
  rw [hau, List.length_append]
  have := List.length_pos_iff.mpr hp
  omega

private theorem ascending_split_first (m M : Nat) (h : m < M) :
    ascending m M = m :: ascending (m + 1) M := by
  unfold ascending
  rw [show M - m + 1 = (M - (m + 1) + 1) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  omega

private theorem reflect_ascending (n m M : Nat) (h : m ≤ M ∧ M ≤ n) :
    reflect n (ascending m M) = descending (n + 1 - m) (n + 1 - M) := by
  have he : M - m + 1 = n + 1 - m - (n + 1 - M) + 1 := by omega
  unfold reflect ascending descending
  rw [List.map_map, ← he]
  apply List.map_congr_left
  intro k hk
  have := List.mem_range.mp hk
  simp only [Function.comp_apply]
  omega

private theorem reduced_prefix {n : Nat} {p q : List Nat} (hw : reducedWord n (p ++ q)) :
    reducedWord n p := by
  refine ⟨fun k hk => hw.1 k (List.mem_append_left q hk), ?_⟩
  intro w hv he
  have hvalid : validWord n (w ++ q) := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hv k hk
    · exact hw.1 k (List.mem_append_right p hk)
  have hl := hw.2 (w ++ q) hvalid (by rw [product_append, product_append, he])
  simpa only [List.length_append, Nat.add_le_add_iff_right] using hl

private theorem reduced_adjacent_repeat {n : Nat} {p q : List Nat} {k : Nat}
    (hw : reducedWord n (p ++ k :: k :: q)) : False := by
  have hvalid : validWord n (p ++ q) := by
    intro i hi
    apply hw.1 i
    simp only [List.mem_append, List.mem_cons] at hi ⊢
    tauto
  have hprod : wordProduct n (p ++ q) = wordProduct n (p ++ k :: k :: q) := by
    rw [product_append, product_append, product_cons, product_cons, ← mul_assoc (adjacent n k)]
    simp [adjacent]
  have hle := hw.2 _ hvalid hprod
  simp at hle

private theorem full_turn_at_boundary (n m M : Nat) (p q : List Nat)
    (hm : 1 ≤ m) (hmM : m < M) (hMn : M ≤ n)
    (hp : ∀ k ∈ p, m < k ∧ k < M) (hq : ∀ k ∈ q, m < k ∧ k < M)
    (hr : reducedWord n (p ++ (ascending m M ++ descending (M - 1) m) ++ q))
    (hc : consecutive (p ++ (ascending m M ++ descending (M - 1) m) ++ q)) :
    p = [] ∨ q = [] := by
  let P := ascending m M ++ descending (M - 1) m
  change reducedWord n (p ++ P ++ q) at hr
  change consecutive (p ++ P ++ q) at hc
  by_contra! hn
  have hps : ∃ p' l, p = p' ++ [l] :=
    ⟨p.dropLast, p.getLast hn.1, (List.dropLast_append_getLast hn.1).symm⟩
  obtain ⟨p', l, rfl⟩ := hps
  obtain ⟨k, q', rfl⟩ := List.exists_cons_of_ne_nil hn.2
  have hc' : consecutive ((p' ++ [l]) ++ (P ++ (k :: q'))) := by
    simpa [List.append_assoc] using hc
  have hPa : P.head? = some m := by
    exact (List.head?_append_of_ne_nil _ (nonempty_of_head (ascending_left m M))).trans
      (ascending_left m M)
  have hPz : P.getLast? = some m := by
    rw [List.getLast?_append_of_ne_nil _ (nonempty_of_head (descending_left _ _))]
    exact descending_right m (M - 1) (by omega)
  have hl := next_after (k := l) (l := m) hc' (by simp) (by simp [List.head?_append, hPa])
  have hk := next_after (consecutive_suffix hc') hPz (show (k :: q').head? = some k by rfl)
  have hlm := (hp l (by simp)).1
  have hkm := (hq k (by simp)).1
  have he : l = k := by omega
  subst l
  have hpvalid : validWord n (p' ++ [k]) := fun j hj =>
    hr.1 j (by simp only [List.mem_append] at hj ⊢; tauto)
  have hf := inner_product_commutes n m M (p' ++ [k]) hpvalid hp hm hmM.le hMn
  have hP : wordProduct n P = Equiv.swap (position n m) (position n (M + 1)) :=
    full_turn_product n m M hm ⟨hmM, hMn⟩
  have he : wordProduct n (P ++ (p' ++ k :: k :: q')) =
      wordProduct n ((p' ++ [k]) ++ P ++ k :: q') := by
    let U := p' ++ [k]
    let V := k :: q'
    change wordProduct n (P ++ (p' ++ k :: k :: q')) = wordProduct n (U ++ P ++ V)
    have hUV : p' ++ k :: k :: q' = U ++ V := by simp [U, V]
    calc
      _ = wordProduct n P * (wordProduct n U * wordProduct n V) := by
        rw [hUV, product_append n P, product_append n U V]
      _ = (wordProduct n U * wordProduct n P) * wordProduct n V := by
        rw [hP, ← mul_assoc, hf.eq]
      _ = _ := by rw [product_append n (U ++ P) V, product_append n U P]
  have hv : validWord n (P ++ (p' ++ k :: k :: q')) := by
    intro j hj
    apply hr.1 j
    simp only [List.mem_append, List.mem_cons] at hj ⊢
    tauto
  have hs : reducedWord n (P ++ (p' ++ k :: k :: q')) := by
    refine ⟨hv, ?_⟩
    intro w hw h
    have hl := hr.2 w hw (h.trans he)
    simp only [List.length_append, List.length_cons] at hl ⊢
    omega
  exact reduced_adjacent_repeat (p := P ++ p') (q := q') (k := k)
    (by simpa [List.append_assoc] using hs)

private theorem first_turn_implies_end (n m M : Nat) (w p q : List Nat)
    (hm : 1 ≤ m) (hmM : m < M) (hMn : M ≤ n)
    (hr : reducedWord n w) (hc : consecutive w)
    (hmax : M ∈ w) (hbound : ∀ k ∈ w, m ≤ k ∧ k ≤ M)
    (hend : wordProduct n w (position n m) = position n (M + 1))
    (hform : w = p ++ ascending m M ++ q)
    (hp : ∀ k ∈ p, m < k ∧ k < M) (hq : ∀ k ∈ q, k < M) :
    w.head? = some m ∨ w.getLast? = some m := by
  obtain ⟨i, t, v, hi, hiM, ht, hit, hbt, hbv⟩ :=
    upper_endpoint_run n M w hr hc hmax (fun k hk => (hbound k hk).2)
  have hav := congrArg Fin.val ((wordProduct n w).injective (hit.trans hend.symm))
  rw [position_val n i ⟨hi, by omega⟩, position_val n m ⟨hm, by omega⟩] at hav
  have he : i = m := by omega
  subst i
  have hcut : q = descending (M - 1) m ++ v := by
    apply first_marker (p := p ++ ascending m (M - 1)) (u := t) (k := M)
    · intro hh
      rcases List.mem_append.mp hh with hh | hh
      · have := (hp M hh).2; omega
      · have := ascending_bounds (by omega : m ≤ M - 1) hh; omega
    · intro hh
      have := hbt M hh
      omega
    · simpa [ascending_split_last m M hmM, descending_split_first m M hmM, List.append_assoc]
        using hform.symm.trans ht
  have hw' : w = p ++ (ascending m M ++ descending (M - 1) m) ++ v := by
    rw [hform, hcut]
    simp [List.append_assoc]
  have hv : ∀ k ∈ v, m < k ∧ k < M := fun k hk =>
    ⟨hbv k hk, hq k (hcut ▸ List.mem_append_right _ hk)⟩
  rcases full_turn_at_boundary n m M p v hm hmM hMn hp hv (hw' ▸ hr) (hw' ▸ hc) with hnil | hnil
  · left
    simp [hw', hnil, List.head?_append, ascending_left]
  · right
    rw [hw', hnil]
    simp only [List.append_nil]
    rw [List.getLast?_append_of_ne_nil _
      (nonempty_of_head (by simp [List.head?_append, ascending_left] :
        (ascending m M ++ descending (M - 1) m).head? = some m)),
      List.getLast?_append_of_ne_nil _ (nonempty_of_head (descending_left _ _))]
    exact descending_right m (M - 1) (by omega)

private theorem compare_before_extremes (w p q t v : List Nat) (m M : Nat)
    (hp : w = p ++ m :: q) (ht : w = t ++ M :: v)
    (hm : m ∉ p) (hM : M ∉ t) :
    M ∉ p ∨ m ∉ t := by
  rcases List.append_eq_append_iff.mp (hp.symm.trans ht) with
      ⟨u, he, _⟩ | ⟨u, he, _⟩
  · left
    exact fun h => hM (he ▸ List.mem_append_left u h)
  · right
    exact fun h => hm (he ▸ List.mem_append_left u h)

/-- If the permutation exchanges the extreme positions, every consecutive
reduced representative has an extreme generator at one of its ends. -/
private theorem swapped_extremes_have_endpoint (n m M : Nat) (w : List Nat)
    (hr : reducedWord n w) (hc : consecutive w) (hlt : m < M)
    (hm : m ∈ w) (hM : M ∈ w) (hbound : ∀ k ∈ w, m ≤ k ∧ k ≤ M)
    (hleft : wordProduct n w (position n m) = position n (M + 1))
    (hright : wordProduct n w (position n (M + 1)) = position n m) :
    w.head? = some m ∨ w.getLast? = some m ∨
      w.head? = some M ∨ w.getLast? = some M := by
  have hmpos := (hr.1 m hm).1
  have hMn := (hr.1 M hM).2
  obtain ⟨j, p, q, hmj, hjn, hp, hep, hbp, hbq⟩ :=
    lower_endpoint_run n m w hr hc hm (fun k hk => (hbound k hk).1)
  obtain ⟨i, t, v, hi, hiM, ht, het, hbt, hbv⟩ :=
    upper_endpoint_run n M w hr hc hM (fun k hk => (hbound k hk).2)
  have hj := congrArg Fin.val ((wordProduct n w).injective (hep.trans hright.symm))
  have hii := congrArg Fin.val ((wordProduct n w).injective (het.trans hleft.symm))
  rw [position_val n (j + 1) ⟨by omega, by omega⟩,
    position_val n (M + 1) ⟨by omega, by omega⟩] at hj
  rw [position_val n i ⟨hi, by omega⟩, position_val n m ⟨hmpos, by omega⟩] at hii
  have ej : j = M := by omega
  have ei : i = m := by omega
  subst j i
  have hpm : m ∉ p := fun hk => (Nat.lt_irrefl m) (hbp m hk)
  have htM : M ∉ t := fun hk => (Nat.lt_irrefl M) (hbt M hk)
  have hp' : w = p ++ m :: (ascending (m + 1) M ++ q) := by
    simpa [ascending_split_first m M hlt, List.append_assoc] using hp
  have ht' : w = t ++ M :: (descending (M - 1) m ++ v) := by
    simpa [descending_split_first m M hlt, List.append_assoc] using ht
  rcases compare_before_extremes w p _ t _ m M hp' ht' hpm htM with hno | hno
  · rcases first_turn_implies_end n m M w p q hmpos hlt hMn hr hc hM hbound hleft hp
      (fun k hk => ⟨hbp k hk, by
        have hx := (hbound k (hp ▸ List.mem_append_left _ (List.mem_append_left _ hk))).2
        have hn : k ≠ M := fun he => hno (he ▸ hk)
        omega⟩) hbq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · let l := n + 1 - M
    let r := n + 1 - m
    have hreflect := congrArg (reflect n) ht
    simp only [reflect, List.map_append] at hreflect
    change reflect n w = reflect n t ++ reflect n (descending M m) ++ reflect n v at hreflect
    rw [reflect_descending n M m ⟨hlt.le, hMn⟩] at hreflect
    have hvb : ∀ k ∈ reflect n v, k < r := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      have := hbv j hj
      have hvn := (hr.1 j (ht ▸ List.mem_append_right _ hj)).2
      dsimp [r]
      omega
    have htb' : ∀ k ∈ reflect n t, l < k ∧ k < r := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      have htj := hbt j hj
      have hbj := hbound j (ht ▸ List.mem_append_left _ (List.mem_append_left _ hj))
      have hnj : j ≠ m := fun he => hno (he ▸ hj)
      dsimp [l, r]
      omega
    have hbr : ∀ k ∈ reflect n w, l ≤ k ∧ k ≤ r := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      have := hbound j hj
      dsimp [l, r]
      omega
    have hlpos : (position n l).rev = position n (M + 1) := by
      rw [rev_position n l ⟨by dsimp [l]; omega, by dsimp [l]; omega⟩]
      congr 1
      dsimp [l]
      omega
    have hrpos : (position n (r + 1)).rev = position n m := by
      rw [rev_position n (r + 1) ⟨by dsimp [r]; omega, by dsimp [r]; omega⟩]
      congr 1
      dsimp [r]
      omega
    have hend : wordProduct n (reflect n w) (position n l) = position n (r + 1) := by
      rw [product_reflect n w hr.1]
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, hlpos, hright, ← hrpos, Fin.rev_rev]
    have hh := first_turn_implies_end n l r (reflect n w) _ _
      (by dsimp [l]; omega) (by dsimp [l, r]; omega) (by dsimp [r]; omega)
      (reduced_reflect n w hr) (consecutive_reflect n w hr.1 hc)
      (List.mem_map.mpr ⟨m, hm, rfl⟩) hbr hend hreflect htb' hvb
    right
    right
    rcases hh with hh | hh
    · left
      rw [reflect, List.head?_map] at hh
      cases he : w.head? with
      | none => simp [he] at hh
      | some k =>
        simp only [he, Option.map_some, Option.some.injEq] at hh
        have hk := hr.1 k (List.mem_of_head? he)
        dsimp [l] at hh
        congr 1
        omega
    · right
      rw [reflect, List.getLast?_map] at hh
      cases he : w.getLast? with
      | none => simp [he] at hh
      | some k =>
        simp only [he, Option.map_some, Option.some.injEq] at hh
        have hk := hr.1 k (List.mem_of_getLast? he)
        dsimp [l] at hh
        congr 1
        omega

private abbrev Words (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) :=
  {w : List Nat // singletonWord n σ w}

private noncomputable def reverseEquiv (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) :
    Words n σ ≃ Words n σ⁻¹ where
  toFun w := ⟨w.val.reverse, singleton_reverse n σ w.val w.property⟩
  invFun w := ⟨w.val.reverse, by
    simpa only [inv_inv] using singleton_reverse n σ⁻¹ w.val w.property⟩
  left_inv w := Subtype.ext (List.reverse_reverse w.val)
  right_inv w := Subtype.ext (List.reverse_reverse w.val)

private theorem same_left (n m M : Nat) {σ : Equiv.Perm (Fin (n + 1))}
    (a b : Words n σ) (ha : ∀ k ∈ a.val, m ≤ k ∧ k ≤ M)
    (k : Nat) (hk : k = m ∨ k = M)
    (ha' : a.val.head? = some k) (hb' : b.val.head? = some k) :
    a = b := by
  apply Subtype.ext
  apply extreme_starter_unique n _ _ a.property.1 b.property.1
    a.property.2.1 b.property.2.1 (a.property.2.2.trans b.property.2.2.symm)
    (ha'.trans hb'.symm)
  refine ⟨k, ha', ?_⟩
  rcases hk with rfl | rfl
  · exact Or.inl (fun j hj => (ha j hj).1)
  · exact Or.inr (fun j hj => (ha j hj).2)

private theorem same_right (n m M : Nat) {σ : Equiv.Perm (Fin (n + 1))}
    (a b : Words n σ) (ha : ∀ k ∈ a.val, m ≤ k ∧ k ≤ M)
    (k : Nat) (hk : k = m ∨ k = M)
    (ha' : a.val.getLast? = some k) (hb' : b.val.getLast? = some k) :
    a = b := by
  apply (reverseEquiv n σ).injective
  apply same_left n m M _ _ (fun j hj => ha j (List.mem_reverse.mp hj)) k hk
  · simpa only [reverseEquiv, Equiv.coe_fn_mk, List.head?_reverse] using ha'
  · simpa only [reverseEquiv, Equiv.coe_fn_mk, List.head?_reverse] using hb'

/-! Counting the four endpoint slots. -/

private def occupies (m M : Nat) (w : List Nat) (s : Fin 4) : Prop :=
  if s.val = 0 then w.head? = some m else
  if s.val = 1 then w.head? = some M else
  if s.val = 2 then w.getLast? = some m else w.getLast? = some M

private theorem complete_slots (m M : Nat) (w : List Nat)
    (h : w.head? = some m ∨ w.getLast? = some m ∨
      w.head? = some M ∨ w.getLast? = some M) :
    ∃ s, occupies m M w s := by
  rcases h with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨2, h⟩
  · exact ⟨1, h⟩
  · exact ⟨3, h⟩

private theorem slot_injective (n m M : Nat) (σ : Equiv.Perm (Fin (n + 1)))
    (bounds : ∀ w : Words n σ, ∀ k ∈ w.val, m ≤ k ∧ k ≤ M)
    (slot : Words n σ → Fin 4) (hslot : ∀ w, occupies m M w.val (slot w)) :
    Function.Injective slot := by
  intro a b he
  have ha := hslot a
  have hb := hslot b
  rw [← he] at hb
  revert ha hb
  generalize slot a = s
  intro ha hb
  fin_cases s
  · exact same_left n m M a b (bounds a) m (Or.inl rfl) ha hb
  · exact same_left n m M a b (bounds a) M (Or.inr rfl) ha hb
  · exact same_right n m M a b (bounds a) m (Or.inl rfl) ha hb
  · exact same_right n m M a b (bounds a) M (Or.inr rfl) ha hb

private theorem first_two_or_last_two (f : Fin 3 → Fin 4) (hf : Function.Injective f) :
    (∃ x y, f x = 0 ∧ f y = 1) ∨ (∃ x y, f x = 2 ∧ f y = 3) := by
  revert f
  decide

private theorem fixed_of_involution_three (f : Fin 3 → Fin 3)
    (hf : Function.Involutive f) : ∃ x, f x = x := by
  revert f
  change ∀ f : Fin 3 → Fin 3, (∀ i, f (f i) = i) → ∃ x, f x = x
  decide

private theorem inv_of_two_slots (n m M : Nat) (σ : Equiv.Perm (Fin (n + 1)))
    (bounds : ∀ w : Words n σ, ∀ k ∈ w.val, m ≤ k ∧ k ≤ M)
    (a b : Words n σ)
    (hab : (a.val.head? = some m ∧ b.val.head? = some M) ∨
      (a.val.getLast? = some m ∧ b.val.getLast? = some M)) :
    σ⁻¹ = σ := by
  have inv_left (τ : Equiv.Perm (Fin (n + 1))) (u v : Words n τ)
      (hu : ∀ k ∈ u.val, m ≤ k ∧ k ≤ M) (hv : ∀ k ∈ v.val, m ≤ k ∧ k ≤ M)
      (hu' : u.val.head? = some m) (hv' : v.val.head? = some M) : τ⁻¹ = τ := by
    have h := two_extreme_starters_involution n m M u.val v.val u.property.1 v.property.1
      u.property.2.1 v.property.2.1 (u.property.2.2.trans v.property.2.2.symm) hu' hv' hu hv
    rw [u.property.2.2] at h
    apply mul_left_cancel (a := τ)
    simp [h]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact inv_left σ a b (bounds a) (bounds b) ha hb
  · let r := reverseEquiv n σ
    have h := inv_left σ⁻¹ (r a) (r b)
      (fun k hk => bounds a k (List.mem_reverse.mp hk))
      (fun k hk => bounds b k (List.mem_reverse.mp hk))
      (by simpa [r, reverseEquiv] using ha) (by simpa [r, reverseEquiv] using hb)
    simpa using h.symm

private theorem extreme_head_turn (n m M : Nat) (σ : Equiv.Perm (Fin (n + 1)))
    (w : Words n σ) (hmM : m < M) (hm : m ∈ w.val) (hM : M ∈ w.val)
    (hb : ∀ k ∈ w.val, m ≤ k ∧ k ≤ M)
    (hx : σ (position n m) = position n (M + 1))
    (hy : σ (position n (M + 1)) = position n m)
    (k : Nat) (hk : k = m ∨ k = M) (hh : w.val.head? = some k) :
    ∃ p q, w.val = p ++ q ∧
      wordProduct n p = Equiv.swap (position n m) (position n (M + 1)) ∧
      (∀ j ∈ q, m < j ∧ j < M) ∧ p.reverse = p := by
  rcases hk with hel | her
  · subst k
    obtain ⟨p, q, he, _, hp, hq, _, hpal⟩ :=
      smallest_full_turn n m M w.val w.property.1 w.property.2.1 hmM hh hM hb
        (by simpa only [w.property.2.2] using hx)
    exact ⟨p, q, he, hp, hq, hpal⟩
  · subst k
    obtain ⟨p, q, he, _, hp, hq, _, hpal⟩ :=
      largest_full_turn n m M w.val w.property.1 w.property.2.1 hmM hh hm hb
        (by simpa only [w.property.2.2] using hy)
    exact ⟨p, q, he, hp, hq, hpal⟩

/-- On a nondegenerate support interval whose end positions are exchanged,
the actual finite singleton-word fibre has at most four elements and never three. -/
private theorem exchanged_extremes_count (n m M : Nat) (σ : Equiv.Perm (Fin (n + 1)))
    (u : {w : List Nat // singletonWord n σ w}) (hmM : m < M)
    (hm : m ∈ u.val) (hM : M ∈ u.val) (hb : ∀ k ∈ u.val, m ≤ k ∧ k ≤ M)
    (hx : σ (position n m) = position n (M + 1))
    (hy : σ (position n (M + 1)) = position n m) :
    Nat.card {w : List Nat // singletonWord n σ w} ≤ 4 ∧
      Nat.card {w : List Nat // singletonWord n σ w} ≠ 3 := by
  classical
  have : Finite (Words n σ) :=
    Finite.of_equiv _ (CommutationClasses.singletonClassEquiv n σ).symm
  have hb' (w : Words n σ) : ∀ k ∈ w.val, m ≤ k ∧ k ≤ M :=
    transfer_generator_bounds n m M u.val w.val u.property.1 w.property.1
      (u.property.2.2.trans w.property.2.2.symm) hb
  have hex (w : Words n σ) : m ∈ w.val ∧ M ∈ w.val :=
    extremes_of_same_product n m M u.val w.val u.property.1 w.property.1
      (u.property.2.2.trans w.property.2.2.symm) hm hM hb
  have hs (w : Words n σ) : ∃ s, occupies m M w.val s :=
    complete_slots m M w.val
      (swapped_extremes_have_endpoint n m M w.val w.property.1 w.property.2.1 hmM
        (hex w).1 (hex w).2 (hb' w) (by simpa only [w.property.2.2] using hx)
        (by simpa only [w.property.2.2] using hy))
  choose slot hslot using hs
  have hinj := slot_injective n m M σ hb' slot hslot
  refine ⟨(Nat.card_le_card_of_injective slot hinj).trans_eq (Nat.card_fin 4), ?_⟩
  intro hthree
  let e : Words n σ ≃ Fin 3 := Finite.equivFinOfCardEq hthree
  have hf := hinj.comp e.symm.injective
  have hinv : σ⁻¹ = σ := by
    rcases first_two_or_last_two (slot ∘ e.symm) hf with h | h
    · obtain ⟨a, b, ha, hb⟩ := h
      refine inv_of_two_slots n m M σ hb' (e.symm a) (e.symm b) (Or.inl ⟨?_, ?_⟩)
      · have hs := hslot (e.symm a)
        change slot _ = 0 at ha
        rw [ha] at hs
        exact hs
      · have hs := hslot (e.symm b)
        change slot _ = 1 at hb
        rw [hb] at hs
        exact hs
    · obtain ⟨a, b, ha, hb⟩ := h
      refine inv_of_two_slots n m M σ hb' (e.symm a) (e.symm b) (Or.inr ⟨?_, ?_⟩)
      · have hs := hslot (e.symm a)
        change slot _ = 2 at ha
        rw [ha] at hs
        exact hs
      · have hs := hslot (e.symm b)
        change slot _ = 3 at hb
        rw [hb] at hs
        exact hs
  let r (w : Words n σ) : Words n σ := ⟨w.val.reverse,
    by simpa only [hinv] using singleton_reverse n σ w.val w.property⟩
  have hr : Function.Involutive r := fun w => Subtype.ext (List.reverse_reverse w.val)
  let f := e ∘ r ∘ e.symm
  have hf' : Function.Involutive f := by intro j; simp [f, Function.comp_def, hr _]
  obtain ⟨j, hj⟩ := fixed_of_involution_three f hf'
  let w := e.symm j
  have hw : w.val.reverse = w.val := by
    have hh := congrArg e.symm hj
    simpa [f, w, Function.comp_def, r] using congrArg Subtype.val hh
  have hs' := hslot w
  have hhead (k : Nat) (h : w.val.getLast? = some k) : w.val.head? = some k := by
    simpa only [← List.head?_reverse, hw] using h
  have hstart : ∃ k, (k = m ∨ k = M) ∧ w.val.head? = some k := by
    revert hs'
    generalize slot w = s
    intro hs'
    fin_cases s
    · exact ⟨m, Or.inl rfl, hs'⟩
    · exact ⟨M, Or.inr rfl, hs'⟩
    · exact ⟨m, Or.inl rfl, hhead m hs'⟩
    · exact ⟨M, Or.inr rfl, hhead M hs'⟩
  obtain ⟨k, hk, hkw⟩ := hstart
  obtain ⟨p, q, he, hp, hq, hpal⟩ :=
    extreme_head_turn n m M σ w hmM (hex w).1 (hex w).2 (hb' w) hx hy k hk hkw
  have hq0 : q = [] := by
    by_contra hn
    have ht : q.getLast? = some k := by
      rw [← List.getLast?_append_of_ne_nil p hn, ← he, ← List.head?_reverse, hw, hkw]
    have hkk := hq k (List.mem_of_getLast? ht)
    rcases hk with rfl | rfl <;> omega
  have ht : σ = Equiv.swap (position n m) (position n (M + 1)) := by
    rw [hq0, List.append_nil] at he
    rw [← w.property.2.2, he, hp]
  have palindrome (a : Words n σ) (x : Nat) (hx' : x = m ∨ x = M)
      (hh : a.val.head? = some x) : a.val.reverse = a.val := by
    obtain ⟨p, q, he, hp, hq, hpal⟩ :=
      extreme_head_turn n m M σ a hmM (hex a).1 (hex a).2 (hb' a) hx hy x hx' hh
    have hp' : reducedWord n p := reduced_prefix (he ▸ a.property.1)
    have hlen := equal_length n a.val p a.property.1 hp' (a.property.2.2.trans (ht.trans hp.symm))
    have hq0 : q = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [he, List.length_append] at hlen
      omega
    simpa [he, hq0] using hpal
  have left_end (a : Words n σ) : a.val.head? = some m ∨ a.val.head? = some M := by
    have h (x : Nat) (hx' : x = m ∨ x = M)
        (hz : a.val.getLast? = some x) : a.val.head? = some x := by
      have hr' : (r a).val.head? = some x := by simpa [r] using hz
      have hpal := palindrome (r a) x hx' hr'
      have he' : a.val = (r a).val := by simpa [r] using hpal
      rw [he']
      exact hr'
    have hs' := hslot a
    revert hs'
    generalize slot a = s
    intro hs'
    fin_cases s
    · exact Or.inl hs'
    · exact Or.inr hs'
    · exact Or.inl (h m (Or.inl rfl) hs')
    · exact Or.inr (h M (Or.inr rfl) hs')
  let first (a : Words n σ) : Fin 2 := if a.val.head? = some m then 0 else 1
  have hinj' : Function.Injective first := by
    intro a b he
    rcases left_end a with ha | ha <;> rcases left_end b with hb | hb
    · exact same_left n m M a b (hb' a) m (Or.inl rfl) ha hb
    · simp [first, ha, hb, show M ≠ m by omega] at he
    · simp [first, ha, hb, show M ≠ m by omega] at he
    · exact same_left n m M a b (hb' a) M (Or.inr rfl) ha hb
  have hle := (Nat.card_le_card_of_injective first hinj').trans_eq (Nat.card_fin 2)
  change Nat.card (Words n σ) = 3 at hthree
  omega

end D5.S1.Words.Permutations.Mamede.SingletonCount
