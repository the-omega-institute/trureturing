/- GID: D5/S1/Words/Permutations/Mamede/SingletonCount
   generality: G
   mirror-B: D5/B/S1/Words/Permutations/Mamede/SingletonCount
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The finite singleton commutation-class count belongs to zero, one, two, and four. -/

import D5.S1.Words.Permutations.MamedeDeletionEquiv
import D5.S1.Words.Permutations.Mamede.CommutationClasses
import D5.S1.Words.Permutations.Mamede.ExcursionSpikes

/-! Extreme strands and excursion deletion determine the singleton commutation-class count. -/

namespace D5.S1.Words.Permutations.Mamede.SingletonCount

open MamedeAdjacentWords MamedeCrossing MamedeGuardedWalk

private theorem product_append (n : Nat) (u v : List Nat) :
    wordProduct n (u ++ v) = wordProduct n u * wordProduct n v := by
  simp [wordProduct]

private theorem product_cons (n : Nat) (k : Nat) (w : List Nat) :
    wordProduct n (k :: w) = adjacent n k * wordProduct n w := by
  simp [wordProduct]

private theorem position_val (n t : Nat) (ht : 1 ≤ t ∧ t ≤ n + 1) :
    (position n t).val = t - 1 := by
  simp [position, Nat.mod_eq_of_lt (show t - 1 < n + 1 by omega)]

private theorem position_val_add_one (x : Fin (n + 1)) :
    position n (x.val + 1) = x := by
  apply Fin.ext
  rw [position_val n _ ⟨by omega, x.isLt⟩]
  omega

private theorem adjacent_position (n k : Nat) :
    adjacent n k = Equiv.swap (position n k) (position n (k + 1)) := by
  simp [adjacent, position]

private theorem product_fixed (n : Nat) (w : List Nat) (x : Fin (n + 1))
    (h : ∀ k ∈ w, x ≠ position n k ∧ x ≠ position n (k + 1)) :
    wordProduct n w x = x := by
  induction w with
  | nil => simp [wordProduct]
  | cons k w ih =>
    rw [product_cons, Equiv.Perm.mul_apply,
      ih (fun l hl => h l (List.mem_cons_of_mem k hl)), adjacent_position]
    exact Equiv.swap_apply_of_ne_of_ne (h k (by simp)).1 (h k (by simp)).2

private theorem upper_fixed (n M : Nat) (w : List Nat) (hw : validWord n w)
    (hM : ∀ k ∈ w, k ≤ M) (x : Fin (n + 1)) (hx : M < x.val) :
    wordProduct n w x = x := by
  apply product_fixed
  intro k hk
  have hvalid := hw k hk
  have hbound := hM k hk
  constructor <;> intro heq <;> have hv := congrArg Fin.val heq
  · rw [position_val n k ⟨hvalid.1, by omega⟩] at hv
    omega
  · rw [position_val n (k + 1) ⟨by omega, by omega⟩] at hv
    omega

/-! The extreme strands and shared generator bounds. -/

private theorem leftOnly_avoids (t : Nat) (w : List Nat) (h : leftOnly t w)
    (he : traceEnd t w = t) :
    ∀ k ∈ w, k ≠ t ∧ k + 1 ≠ t := by
  induction w with
  | nil => simp
  | cons k w ih =>
    have hn : k + 1 ≠ t := by
      intro hk
      have hend : traceEnd k w = t := by simpa [traceEnd, leftStep, hk] using he
      have := traceEnd_le k w
      omega
    simp only [leftOnly, leftStep, ite_eq_right hn] at h
    simp only [traceEnd, leftStep, ite_eq_right hn] at he
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨h.1, hn⟩
    · exact ih h.2 he l hl

private theorem upper_strand (n M : Nat) (w : List Nat) (hw : reducedWord n w)
    (hM : ∀ k ∈ w, k ≤ M) (hMn : M ≤ n) :
    let i := ((wordProduct n w)⁻¹ (position n (M + 1))).val + 1
    leftOnly (M + 1) w ∧ traceEnd (M + 1) w = i := by
  let σ := wordProduct n w
  let x := position n (M + 1)
  let y := σ⁻¹ x
  let i := y.val + 1
  change leftOnly (M + 1) w ∧ traceEnd (M + 1) w = i
  have hx : x.val = M := by
    dsimp [x]
    rw [position_val n _ ⟨by omega, by omega⟩]
    omega
  have hy : σ y = x := by simp [y]
  have hi : i ≤ M + 1 := by
    by_contra! h
    have hf := upper_fixed n M w hw.1 hM y (by dsimp [i] at h; omega)
    change σ y = y at hf
    have hval := congrArg Fin.val (hf.symm.trans hy)
    dsimp [i] at h
    omega
  apply guarded_walk_endpoint n i (M + 1) x w
    ⟨by dsimp [i]; omega, by omega⟩ ⟨by omega, by omega⟩
    (by omega) rfl hw
  · simpa only [i, position_val_add_one] using hy
  · intro r hr
    change (σ r).val < x.val
    by_contra! h
    have hne : σ r ≠ x := by
      intro heq
      have hry := congrArg Fin.val (σ.injective (heq.trans hy.symm))
      dsimp [i] at hr
      omega
    have hgt : M < (σ r).val := by
      have hv : (σ r).val ≠ x.val := fun eq => hne (Fin.ext eq)
      omega
    have hf : σ (σ r) = σ r := upper_fixed n M w hw.1 hM _ hgt
    have hrfix := congrArg Fin.val (σ.injective hf)
    omega

/-- The largest strand forces a descent from the first occurrence of the maximal
generator, ending at the final position of that strand. -/
private theorem upper_endpoint_run (n M : Nat) (w : List Nat)
    (hw : reducedWord n w) (hc : consecutive w)
    (hM : M ∈ w) (hbound : ∀ k ∈ w, k ≤ M) :
    ∃ i p q, 1 ≤ i ∧ i ≤ M ∧ w = p ++ descending M i ++ q ∧
      wordProduct n w (position n i) = position n (M + 1) ∧
      (∀ k ∈ p, k < M) ∧ (∀ k ∈ q, i < k) := by
  let i := ((wordProduct n w)⁻¹ (position n (M + 1))).val + 1
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hn := (hw.1 M hM).2
  have hwalk : leftOnly (M + 1) w ∧ traceEnd (M + 1) w = i :=
    upper_strand n M w hw hbound hn
  have hit : i ≤ M := by
    have hle := traceEnd_le (M + 1) w
    rw [hwalk.2] at hle
    by_contra! h
    have he : traceEnd (M + 1) w = M + 1 := by omega
    exact (leftOnly_avoids (M + 1) w hwalk.1 he M hM).2 rfl
  obtain ⟨p, q, h, hp, hq⟩ := forced_descent w i M hit hc hwalk.1 hwalk.2
  refine ⟨i, p, q, hi, hit, h, ?_, hp, hq⟩
  dsimp [i]
  rw [position_val_add_one]
  simp

private theorem consecutive_chain (w : List Nat) :
    consecutive w ↔ w.IsChain (fun x y => x + 1 = y ∨ y + 1 = x) := by
  induction w using List.twoStepInduction with
  | nil => simp [consecutive]
  | singleton k => simp [consecutive]
  | cons_cons a b w _ ih => simp only [consecutive, List.isChain_cons_cons, ← ih b]

private theorem product_reverse (n : Nat) (w : List Nat) :
    wordProduct n w.reverse = (wordProduct n w)⁻¹ := by
  simp only [wordProduct, List.map_reverse, List.prod_reverse_noncomm, List.map_map]
  congr 1

private theorem singleton_reverse (n : Nat) (σ : Equiv.Perm (Fin (n + 1))) (w : List Nat)
    (hw : singletonWord n σ w) : singletonWord n σ⁻¹ w.reverse := by
  refine ⟨⟨fun k hk => hw.1.1 k (List.mem_reverse.mp hk), ?_⟩, ?_, by
    rw [product_reverse, hw.2.2]⟩
  · intro v hv he
    have hy : wordProduct n v.reverse = wordProduct n w := by
      rw [product_reverse, he, product_reverse, inv_inv]
    simpa using hw.1.2 v.reverse (fun k hk => hv k (List.mem_reverse.mp hk)) hy
  · rw [consecutive_chain, List.isChain_reverse]
    exact ((consecutive_chain _).mp hw.2.1).imp (fun _ _ h => h.symm)

private def reflect (n : Nat) (w : List Nat) : List Nat :=
  w.map (fun k => n + 1 - k)

private theorem reflect_valid (n : Nat) (w : List Nat) (hw : validWord n w) :
    validWord n (reflect n w) := by
  intro k hk
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
  have := hw l hl
  omega

private theorem reflect_reflect (n : Nat) (w : List Nat) (hw : validWord n w) :
    reflect n (reflect n w) = w := by
  change (w.map (fun k => n + 1 - k)).map (fun k => n + 1 - k) = w
  rw [List.map_map]
  calc
    _ = w.map id := by
      apply List.map_congr_left
      intro k hk
      have := hw k hk
      simp only [Function.comp_apply, id_eq]
      omega
    _ = w := List.map_id w

private theorem rev_position (n t : Nat) (ht : 1 ≤ t ∧ t ≤ n + 1) :
    (position n t).rev = position n (n + 2 - t) := by
  apply Fin.ext
  simp only [Fin.val_rev]
  rw [position_val n t ht, position_val n _ ⟨by omega, by omega⟩]
  omega

private theorem product_reflect (n : Nat) (w : List Nat) (hw : validWord n w) :
    wordProduct n (reflect n w) =
      (Fin.revPerm : Equiv.Perm (Fin (n + 1))) * wordProduct n w * Fin.revPerm := by
  let R : Equiv.Perm (Fin (n + 1)) := Fin.revPerm
  have hR : R * R = 1 := by ext x; simp [R, Equiv.Perm.mul_apply]
  have hletter (k : Nat) (hk : 1 ≤ k ∧ k ≤ n) :
      adjacent n (n + 1 - k) * R = R * adjacent n k := by
    rw [adjacent_position, adjacent_position, Equiv.mul_swap_eq_swap_mul R]
    change _ = Equiv.swap (position n k).rev (position n (k + 1)).rev * R
    rw [rev_position n k ⟨hk.1, by omega⟩,
      rev_position n (k + 1) ⟨by omega, by omega⟩, Equiv.swap_comm]
    congr 3 <;> omega
  change wordProduct n (reflect n w) = R * wordProduct n w * R
  induction w with
  | nil => simpa [reflect, wordProduct] using hR.symm
  | cons k w ih =>
    have hk := hw k (by simp)
    have htail := ih (fun l hl => hw l (List.mem_cons_of_mem k hl))
    change wordProduct n ((n + 1 - k) :: reflect n w) = _
    rw [product_cons, product_cons, htail, ← mul_assoc, ← mul_assoc, hletter k hk]
    simp [mul_assoc]

private theorem consecutive_reflect (n : Nat) (w : List Nat) (hw : validWord n w)
    (hc : consecutive w) : consecutive (reflect n w) := by
  induction w using List.twoStepInduction with
  | nil => trivial
  | singleton k => trivial
  | cons_cons a b w _ ih =>
    have ha := hw a (by simp)
    have hb := hw b (by simp)
    have htail := ih b (fun k hk => hw k (List.mem_cons_of_mem a hk)) hc.2
    change (n + 1 - a + 1 = n + 1 - b ∨ n + 1 - b + 1 = n + 1 - a) ∧ _
    exact ⟨by have := hc.1; omega, htail⟩

private theorem reduced_reflect (n : Nat) (w : List Nat) (hw : reducedWord n w) :
    reducedWord n (reflect n w) := by
  refine ⟨reflect_valid n w hw.1, ?_⟩
  intro v hv he
  have hv' := reflect_valid n v hv
  have hw' := reflect_valid n w hw.1
  have hprod := product_reflect n (reflect n w) hw'
  rw [reflect_reflect n w hw.1] at hprod
  have he' := product_reflect n v hv
  rw [he, ← hprod] at he'
  simpa [reflect] using hw.2 (reflect n v) hv' he'

private theorem reflect_descending (n hi lo : Nat) (h : lo ≤ hi ∧ hi ≤ n) :
    reflect n (descending hi lo) = ascending (n + 1 - hi) (n + 1 - lo) := by
  have he : hi - lo + 1 = n + 1 - lo - (n + 1 - hi) + 1 := by omega
  unfold reflect descending ascending
  rw [List.map_map, ← he]
  apply List.map_congr_left
  intro k hk
  have := List.mem_range.mp hk
  simp only [Function.comp_apply]
  omega

/-- The smallest strand forces an ascent from the first occurrence of the minimal
generator to the generator immediately below the strand's final position. -/
private theorem lower_endpoint_run (n m : Nat) (w : List Nat)
    (hw : reducedWord n w) (hc : consecutive w)
    (hm : m ∈ w) (hbound : ∀ k ∈ w, m ≤ k) :
    ∃ j p q, m ≤ j ∧ j ≤ n ∧ w = p ++ ascending m j ++ q ∧
      wordProduct n w (position n (j + 1)) = position n m ∧
      (∀ k ∈ p, m < k) ∧ (∀ k ∈ q, k < j) := by
  have hmvalid := hw.1 m hm
  let M := n + 1 - m
  have hM : M ∈ reflect n w := List.mem_map.mpr ⟨m, hm, rfl⟩
  have hbig : ∀ k ∈ reflect n w, k ≤ M := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    have := hbound l hl
    dsimp [M]
    omega
  obtain ⟨i, p, q, hi, hiM, h, hend, hp, hq⟩ :=
    upper_endpoint_run n M (reflect n w) (reduced_reflect n w hw)
      (consecutive_reflect n w hw.1 hc) hM hbig
  let j := n + 1 - i
  have hj : m ≤ j ∧ j ≤ n := by dsimp [j, M] at *; omega
  have hm' : n + 1 - M = m := by dsimp [M]; omega
  have hMn : M ≤ n := by dsimp [M]; omega
  have hsplit := congrArg (reflect n) h
  rw [reflect_reflect n w hw.1] at hsplit
  change w = reflect n (p ++ descending M i ++ q) at hsplit
  have hrefl (u v : List Nat) : reflect n (u ++ v) = reflect n u ++ reflect n v := by
    simp [reflect]
  rw [hrefl, hrefl, reflect_descending n M i ⟨hiM, hMn⟩, hm'] at hsplit
  refine ⟨j, reflect n p, reflect n q, hj.1, hj.2, hsplit, ?_, ?_, ?_⟩
  · rw [product_reflect n w hw.1] at hend
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply] at hend
    have hi' : n + 2 - i = j + 1 := by dsimp [j]; omega
    have hM' : n + 2 - (M + 1) = m := by dsimp [M]; omega
    rw [rev_position n i ⟨hi, by omega⟩, hi'] at hend
    have hv := congrArg Fin.rev hend
    simpa only [Fin.rev_rev, rev_position n (M + 1) ⟨by omega, by omega⟩, hM'] using hv
  · intro k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    have := hp l hl
    dsimp [M] at this
    omega
  · intro k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    have := hq l hl
    dsimp [j]
    omega

private theorem ascending_bounds {m M k : Nat} (h : m ≤ M) (hk : k ∈ ascending m M) :
    m ≤ k ∧ k ≤ M := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
  have := List.mem_range.mp hr
  omega

private theorem descending_bounds {m M k : Nat} (h : m ≤ M) (hk : k ∈ descending M m) :
    m ≤ k ∧ k ≤ M := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
  have := List.mem_range.mp hr
  omega

private theorem ascending_left (m M : Nat) :
    (ascending m M).head? = some m := by simp [ascending, List.head?_range]

private theorem descending_left (m M : Nat) :
    (descending M m).head? = some M := by simp [descending, List.head?_range]

private theorem descending_right (m M : Nat) (h : m ≤ M) :
    (descending M m).getLast? = some m := by
  simp [descending, List.getLast?_range]
  omega

private theorem ascending_right (m M : Nat) (h : m ≤ M) :
    (ascending m M).getLast? = some M := by
  simp [ascending, List.getLast?_range]
  omega

private theorem nonempty_of_head {w : List Nat} {k : Nat} (h : w.head? = some k) : w ≠ [] := by
  rintro rfl
  simp at h

private theorem reduced_suffix {n : Nat} {p q : List Nat} (hw : reducedWord n (p ++ q)) :
    reducedWord n q := by
  refine ⟨fun k hk => hw.1 k (List.mem_append_right p hk), ?_⟩
  intro w hv he
  have hvalid : validWord n (p ++ w) := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hw.1 k (List.mem_append_left q hk)
    · exact hv k hk
  have hl := hw.2 (p ++ w) hvalid (by rw [product_append, product_append, he])
  simpa only [List.length_append, Nat.add_le_add_iff_left] using hl

/-- A reduced consecutive word that starts at its smallest generator traverses
its full generator interval before turning. -/
private theorem smallest_start_run (n m M : Nat) (w : List Nat)
    (hw : reducedWord n w) (hc : consecutive w) (hstart : w.head? = some m)
    (hM : M ∈ w) (hbound : ∀ k ∈ w, m ≤ k ∧ k ≤ M) :
    ∃ q, w = ascending m M ++ q ∧
      wordProduct n w (position n (M + 1)) = position n m ∧ (∀ k ∈ q, k < M) := by
  have hm : m ∈ w := List.mem_of_head? hstart
  obtain ⟨j, p, q, hmj, hjn, hsplit, hend, hp, hq⟩ :=
    lower_endpoint_run n m w hw hc hm (fun k hk => (hbound k hk).1)
  have hp0 : p = [] := by
    cases p with
    | nil => rfl
    | cons i p =>
      have hi : m < i := hp i (by simp)
      simp [hsplit] at hstart
      omega
  subst p
  simp only [List.nil_append] at hsplit
  have hjM : j ≤ M := by
    have hj : j ∈ ascending m j := List.mem_of_getLast? (ascending_right m j hmj)
    exact (hbound j (hsplit ▸ List.mem_append_left q hj)).2
  have hMj : M ≤ j := by
    rw [hsplit] at hM
    rcases List.mem_append.mp hM with hM | hM
    · exact (ascending_bounds hmj hM).2
    · exact (hq _ hM).le
  have he : j = M := Nat.le_antisymm hjM hMj
  subst j
  exact ⟨q, hsplit, hend, hq⟩

/-- A reduced consecutive word that starts at its largest generator traverses
its full generator interval before turning. -/
private theorem largest_start_run (n m M : Nat) (w : List Nat)
    (hw : reducedWord n w) (hc : consecutive w) (hstart : w.head? = some M)
    (hm : m ∈ w) (hbound : ∀ k ∈ w, m ≤ k ∧ k ≤ M) :
    ∃ q, w = descending M m ++ q ∧
      wordProduct n w (position n m) = position n (M + 1) ∧ (∀ k ∈ q, m < k) := by
  have hM : M ∈ w := List.mem_of_head? hstart
  obtain ⟨i, p, q, hi, hiM, hsplit, hend, hp, hq⟩ :=
    upper_endpoint_run n M w hw hc hM (fun k hk => (hbound k hk).2)
  have hp0 : p = [] := by
    cases p with
    | nil => rfl
    | cons j p =>
      have hj : j < M := hp j (by simp)
      simp [hsplit] at hstart
      omega
  subst p
  simp only [List.nil_append] at hsplit
  have hmi : m ≤ i := by
    have hii : i ∈ descending M i := List.mem_of_getLast? (descending_right i M hiM)
    exact (hbound i (hsplit ▸ List.mem_append_left q hii)).1
  have him : i ≤ m := by
    rw [hsplit] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (descending_bounds hiM hm).1
    · exact (hq _ hm).le
  have he : i = m := Nat.le_antisymm him hmi
  subst i
  exact ⟨q, hsplit, hend, hq⟩

private theorem max_nonfixed (n M : Nat) (w : List Nat) (hw : reducedWord n w)
    (hM : M ∈ w) (hb : ∀ k ∈ w, k ≤ M) :
    wordProduct n w (position n (M + 1)) ≠ position n (M + 1) := by
  have hMn := (hw.1 M hM).2
  intro hfix
  have hfin : (wordProduct n w)⁻¹ (position n (M + 1)) = position n (M + 1) := by
    apply (wordProduct n w).injective
    simpa using hfix.symm
  have h := upper_strand n M w hw hb hMn
  change leftOnly (M + 1) w ∧ traceEnd (M + 1) w =
    ((wordProduct n w)⁻¹ (position n (M + 1))).val + 1 at h
  rw [hfin, position_val n _ ⟨by omega, by omega⟩] at h
  have he : traceEnd (M + 1) w = M + 1 := by omega
  exact (leftOnly_avoids _ _ h.1 he M hM).2 rfl

private theorem upper_bound_of_same_product (n M : Nat) (u v : List Nat)
    (hu : reducedWord n u) (hv : reducedWord n v)
    (he : wordProduct n u = wordProduct n v) (hb : ∀ k ∈ u, k ≤ M) :
    ∀ k ∈ v, k ≤ M := by
  intro k hk
  by_contra! hbad
  have hnonempty : v ≠ [] := by rintro rfl; simp at hk
  let K := v.max hnonempty
  have hK : K ∈ v := List.max_mem _
  have hbound : ∀ l ∈ v, l ≤ K := fun l hl => List.le_max_of_mem hl
  have hKn := (hv.1 K hK).2
  have hgt : M < (position n (K + 1)).val := by
    rw [position_val n _ ⟨by omega, by omega⟩]
    have := hbound k hk
    omega
  exact max_nonfixed n K v hv hK hbound (he ▸ upper_fixed n M u hu.1 hb _ hgt)

private theorem lower_bound_of_same_product (n m : Nat) (u v : List Nat)
    (hu : reducedWord n u) (hv : reducedWord n v)
    (he : wordProduct n u = wordProduct n v) (hb : ∀ k ∈ u, m ≤ k) :
    ∀ k ∈ v, m ≤ k := by
  intro k hk
  have hp : wordProduct n (reflect n u) = wordProduct n (reflect n v) := by
    rw [product_reflect n u hu.1, product_reflect n v hv.1, he]
  have hupper : ∀ j ∈ reflect n u, j ≤ n + 1 - m := by
    intro j hj
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hj
    have := hb l hl
    omega
  have hh := upper_bound_of_same_product n (n + 1 - m) _ _
    (reduced_reflect n u hu) (reduced_reflect n v hv) hp hupper
    (n + 1 - k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
  have := hv.1 k hk
  omega

/-- Reduced representatives of the same permutation have the same extreme
generators. Bounds transfer even when one of the representatives is empty. -/
private theorem transfer_generator_bounds (n m M : Nat) (u v : List Nat)
    (hu : reducedWord n u) (hv : reducedWord n v)
    (he : wordProduct n u = wordProduct n v) (hb : ∀ k ∈ u, m ≤ k ∧ k ≤ M) :
    ∀ k ∈ v, m ≤ k ∧ k ≤ M := by
  exact fun k hk => ⟨lower_bound_of_same_product n m u v hu hv he
      (fun j hj => (hb j hj).1) k hk,
    upper_bound_of_same_product n M u v hu hv he (fun j hj => (hb j hj).2) k hk⟩

private theorem extremes_of_same_product (n m M : Nat) (u v : List Nat)
    (hu : reducedWord n u) (hv : reducedWord n v)
    (he : wordProduct n u = wordProduct n v) (hm : m ∈ u) (hM : M ∈ u)
    (hb : ∀ k ∈ u, m ≤ k ∧ k ≤ M) :
    m ∈ v ∧ M ∈ v := by
  have hbound := transfer_generator_bounds n m M u v hu hv he hb
  constructor
  · by_contra h
    have ht := lower_bound_of_same_product n (m + 1) v u hv hu he.symm
      (fun k hk => by have := (hbound k hk).1; have : k ≠ m := fun e => h (e ▸ hk); omega)
      m hm
    omega
  · by_contra h
    have ht := upper_bound_of_same_product n (M - 1) v u hv hu he.symm
      (fun k hk => by have := (hbound k hk).2; have : k ≠ M := fun e => h (e ▸ hk); omega)
      M hM
    have := (hu.1 M hM).1
    omega

/-! Initial runs and uniqueness at an extreme starter. -/

private theorem consecutive_suffix {p q : List Nat} (h : consecutive (p ++ q)) :
    consecutive q := by
  rw [consecutive_chain, List.isChain_append] at h
  exact (consecutive_chain _).mpr h.2.1

private theorem next_after {p q : List Nat} {k l : Nat} (h : consecutive (p ++ q))
    (hp : p.getLast? = some k) (hq : q.head? = some l) : k + 1 = l ∨ l + 1 = k := by
  rw [consecutive_chain, List.isChain_append] at h
  simpa [hp, hq] using h.2.2

private theorem equal_length (n : Nat) (a b : List Nat)
    (ha : reducedWord n a) (hb : reducedWord n b)
    (he : wordProduct n a = wordProduct n b) : a.length = b.length :=
  (ha.2 b hb.1 he.symm).antisymm (hb.2 a ha.1 he)

/-- At either extreme generator, the first letter determines the whole reduced
consecutive word within its permutation fibre. -/
private theorem extreme_starter_unique (n : Nat) (a b : List Nat)
    (ha : reducedWord n a) (hb : reducedWord n b)
    (hca : consecutive a) (hcb : consecutive b)
    (he : wordProduct n a = wordProduct n b)
    (hs : a.head? = b.head?)
    (hex : ∃ k, a.head? = some k ∧ ((∀ j ∈ a, k ≤ j) ∨ (∀ j ∈ a, j ≤ k))) :
    a = b := by
  obtain ⟨k, hka, hkext⟩ := hex
  have hkb : b.head? = some k := hs ▸ hka
  have hn : a ≠ [] := nonempty_of_head hka
  let m := a.min hn
  let M := a.max hn
  have hm : m ∈ a := List.min_mem _
  have hM : M ∈ a := List.max_mem _
  have hba : ∀ j ∈ a, m ≤ j ∧ j ≤ M := fun j hj =>
    ⟨List.min_le_of_mem hj, List.le_max_of_mem hj⟩
  have hbb := transfer_generator_bounds n m M a b ha hb he hba
  have ⟨hmb, hMb⟩ := extremes_of_same_product n m M a b ha hb he hm hM hba
  have hk : k ∈ a := List.mem_of_head? hka
  have hsplit :
      ∃ p u v, a = p ++ u ∧ b = p ++ v ∧ p ≠ [] ∧
        ∀ l r, u.head? = some l → v.head? = some r →
          l = r ∧ ((∀ j ∈ u, l ≤ j) ∨ (∀ j ∈ u, j ≤ l)) := by
    rcases hkext with hmin | hmax
    · have hk' : k = m := (hmin m hm).antisymm (hba k hk).1
      subst k
      obtain ⟨u, hau, _, hu⟩ := smallest_start_run n m M a ha hca hka hM hba
      obtain ⟨v, hbv, _, hv⟩ := smallest_start_run n m M b hb hcb hkb hMb hbb
      refine ⟨ascending m M, u, v, hau, hbv, nonempty_of_head (ascending_left m M), ?_⟩
      intro l r hl hr
      rw [hau] at hca
      rw [hbv] at hcb
      have hlast := ascending_right m M (hba m hm).2
      have hstepu := next_after hca hlast hl
      have hstepv := next_after hcb hlast hr
      have hlt := hu l (List.mem_of_head? hl)
      have hrt := hv r (List.mem_of_head? hr)
      exact ⟨by omega, Or.inr (fun j hj => by have := hu j hj; omega)⟩
    · have hk' : k = M := (hba k hk).2.antisymm (hmax M hM)
      subst k
      obtain ⟨u, hau, _, hu⟩ := largest_start_run n m M a ha hca hka hm hba
      obtain ⟨v, hbv, _, hv⟩ := largest_start_run n m M b hb hcb hkb hmb hbb
      refine ⟨descending M m, u, v, hau, hbv, nonempty_of_head (descending_left m M), ?_⟩
      intro l r hl hr
      rw [hau] at hca
      rw [hbv] at hcb
      have hlast := descending_right m M (hba m hm).2
      have hstepu := next_after hca hlast hl
      have hstepv := next_after hcb hlast hr
      have hlt := hu l (List.mem_of_head? hl)
      have hrt := hv r (List.mem_of_head? hr)
      exact ⟨by omega, Or.inl (fun j hj => by have := hu j hj; omega)⟩
  obtain ⟨p, u, v, hau, hbv, hp, hheads⟩ := hsplit
  have hu : reducedWord n u := reduced_suffix (hau ▸ ha)
  have hv : reducedWord n v := reduced_suffix (hbv ▸ hb)
  have hprod : wordProduct n u = wordProduct n v := by
    rw [hau, hbv, product_append, product_append] at he
    exact mul_left_cancel he
  rw [hau, hbv]
  have hlen := equal_length n u v hu hv hprod
  cases hhead : u.head? with
  | none =>
    have eu := List.head?_eq_none_iff.mp hhead
    have ev : v = [] := List.eq_nil_of_length_eq_zero (by simpa [eu] using hlen.symm)
    rw [eu, ev]
  | some l =>
    have hv' : v ≠ [] := by
      rintro rfl
      exact nonempty_of_head hhead (List.eq_nil_of_length_eq_zero (by simpa using hlen))
    have hsome : v.head?.isSome := by
      cases v <;> simp_all
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
    have ⟨hlr, hopt⟩ := hheads l r hhead hr
    have hconu := consecutive_suffix (hau ▸ hca)
    have hconv := consecutive_suffix (hbv ▸ hcb)
    have hh : u.head? = v.head? := by rw [hhead, hr, hlr]
    rw [extreme_starter_unique n u v hu hv hconu hconv hprod hh ⟨l, hhead, hopt⟩]
termination_by a.length
decreasing_by
  rw [hau, List.length_append]
  have : 0 < p.length := List.length_pos_iff.mpr hp
  omega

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

/-! The remaining first-orientation endpoint configurations. -/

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

private theorem reverse_ascending (m M : Nat) (h : m ≤ M) :
    (descending M m).reverse = ascending m M := by
  rw [← ascending_reverse m M h, List.reverse_reverse]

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
