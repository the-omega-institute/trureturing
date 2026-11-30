/- GID: D5/S1/Words/Permutations/Mamede/EndpointRuns
   generality: G
   mirror-B: D5/B/S1/Words/Permutations/Mamede/EndpointRuns
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Extreme strands force runs in consecutive reduced adjacent-swap words. -/

import D5.S1.Words.Permutations.MamedeCrossing
import Mathlib.Data.Fin.Rev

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
    simp only [leftOnly, leftStep, if_neg hn] at h
    simp only [traceEnd, leftStep, if_neg hn] at he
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
  unfold reflect
  rw [List.map_map, ← List.map_id w]
  simp only [List.map_id] at *
  rw [← List.map_id w]
  apply List.map_congr_left
  intro k hk
  have := hw k hk
  simp only [Function.comp_apply, id_eq]
  omega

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

end D5.S1.Words.Permutations.Mamede.EndpointRuns
