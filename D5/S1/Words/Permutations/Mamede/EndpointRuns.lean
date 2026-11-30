/- GID: D5/S1/Words/Permutations/Mamede/EndpointRuns
   generality: G
   mirror-B: D5/B/S1/Words/Permutations/Mamede/EndpointRuns
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Extreme strands force runs in consecutive reduced adjacent-swap words. -/

import D5.S1.Words.Permutations.MamedeCrossing

/-! Extreme-value strands constrain consecutive reduced words. -/

namespace D5.S1.Words.Permutations.Mamede.EndpointRuns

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
theorem upper_endpoint_run (n M : Nat) (w : List Nat)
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
theorem lower_endpoint_run (n m : Nat) (w : List Nat)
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
theorem smallest_start_run (n m M : Nat) (w : List Nat)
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
theorem largest_start_run (n m M : Nat) (w : List Nat)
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
theorem transfer_generator_bounds (n m M : Nat) (u v : List Nat)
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
theorem extreme_starter_unique (n : Nat) (a b : List Nat)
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
    rw [hs, show M = M - 1 + 1 by omega]
    have rec := ascending_moves_top n m (M - 1) hm ⟨by omega, by omega⟩
    rwa [show M - 1 + 1 = M by omega] at rec ⊢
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
  rw [← ascending_reverse m (M - 1) (by omega), product_reverse,
    ascending_split_last m M h.1, product_append, product_append]
  change (U * adjacent n M) * U⁻¹ = _
  rw [adjacent_position, Equiv.mul_swap_eq_swap_mul, hmove, hfix, mul_assoc, mul_inv_cancel, mul_one]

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

private theorem smallest_full_turn (n m M : Nat) (w : List Nat)
    (hw : reducedWord n w) (hc : consecutive w) (h : m < M)
    (hstart : w.head? = some m) (hM : M ∈ w)
    (hbound : ∀ k ∈ w, m ≤ k ∧ k ≤ M)
    (hend : wordProduct n w (position n m) = position n (M + 1)) :
    ∃ p q, w = p ++ q ∧ p ≠ [] ∧
      wordProduct n p = Equiv.swap (position n m) (position n (M + 1)) ∧
      (∀ k ∈ q, m < k ∧ k < M) ∧ (q = [] ∨ q.head? = some (m + 1)) := by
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
  refine ⟨p, q, hw', ?_, full_turn_product n m M hm ⟨h, hMn⟩, ?_, ?_⟩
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

private theorem largest_full_turn (n m M : Nat) (w : List Nat)
    (hw : reducedWord n w) (hc : consecutive w) (h : m < M)
    (hstart : w.head? = some M) (hm : m ∈ w)
    (hbound : ∀ k ∈ w, m ≤ k ∧ k ≤ M)
    (hend : wordProduct n w (position n (M + 1)) = position n m) :
    ∃ p q, w = p ++ q ∧ p ≠ [] ∧
      wordProduct n p = Equiv.swap (position n m) (position n (M + 1)) ∧
      (∀ k ∈ q, m < k ∧ k < M) ∧ (q = [] ∨ q.head? = some (M - 1)) := by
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
  obtain ⟨p, q, hword, hp, hprod, hq, hhead⟩ :=
    smallest_full_turn n l r (reflect n w) hw'
      (consecutive_reflect n w hw.1 hc) (by dsimp [l, r]; omega) hh
      (List.mem_map.mpr ⟨m, hm, rfl⟩) hb h'
  have hword' := congrArg (reflect n) hword
  rw [reflect_reflect n w hw.1, hrev] at hword'
  have hvalid : validWord n p := fun k hk =>
    hw'.1 k (hword ▸ List.mem_append_left q hk)
  have hqupper : ∀ k ∈ q, k ≤ n := fun k hk => (hw'.1 k (hword ▸ List.mem_append_right p hk)).2
  refine ⟨reflect n p, reflect n q, hword', by simpa [reflect] using hp, ?_, ?_, ?_⟩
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

private theorem inner_product_commutes (n m M : Nat) (w : List Nat)
    (hw : validWord n w) (hb : ∀ k ∈ w, m < k ∧ k < M)
    (hm : 1 ≤ m) (hM : M ≤ n) :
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
  show wordProduct n w * _ = _ * wordProduct n w
  rw [Equiv.mul_swap_eq_swap_mul, hfix m (Or.inl rfl) ⟨hm, by omega⟩,
    hfix (M + 1) (Or.inr rfl) ⟨by omega, by omega⟩]

/-- Representatives starting at the two opposite generator extremes force
the underlying permutation to be an involution. -/
theorem two_extreme_starters_involution (n m M : Nat) (a b : List Nat)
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
    obtain ⟨p, u, hau, hp, hprod, hu, hheadu⟩ :=
      smallest_full_turn n m M a ha hca hlt hmina hM' hab hhigh
    obtain ⟨q, v, hbv, _, hprod', hv, hheadv⟩ :=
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
    have hcomm := inner_product_commutes n m M u hru.1 hu (ha.1 m hm).1 (hb.1 M hM).2
    change Commute (wordProduct n u) T at hcomm
    rw [hau, product_append, hprod]
    change (T * wordProduct n u) * (T * wordProduct n u) = 1
    calc
      _ = T * (wordProduct n u * T) * wordProduct n u := by group
      _ = 1 := by rw [hcomm.eq, mul_assoc T T, ← mul_assoc T T, hT, one_mul, ht]
termination_by a.length
decreasing_by
  rw [hau, List.length_append]
  have := List.length_pos_iff.mpr hp
  omega

end D5.S1.Words.Permutations.Mamede.EndpointRuns
