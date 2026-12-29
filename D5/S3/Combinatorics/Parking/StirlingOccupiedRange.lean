/- GID: D5/S3/Combinatorics/Parking/StirlingOccupiedRange
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingOccupiedRange
   mirror-E: none(waiver:actual-stirling-parking-occupancy)
   anchors: []
   utility: none
   digest: The literal least-vacant parking of every Stirling word occupies exactly the positive interval through twice its order. -/

import D5.S3.Combinatorics.Parking.StirlingOrbitSeed

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators

namespace D5.S3.Combinatorics.Parking.StirlingOccupiedRange

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed

private theorem labels_pos {m : ℕ} {w : List ℕ} (h : IsStirling m w) :
    ∀ p ∈ w, 1 ≤ p := by
  intro p hp
  have hc : 0 < w.count p := List.count_pos_iff.mpr hp
  rw [h.2.1 p] at hc
  by_contra hn
  simp [show ¬ (1 ≤ p ∧ p ≤ m) from fun h' => hn h'.1] at hc

private theorem parkAux_invariant (w occ : List ℕ)
    (hp : ∀ p ∈ w, 1 ≤ p) :
    (parkAux w occ).length = w.length ∧ (parkAux w occ).Nodup ∧
      ∀ s ∈ parkAux w occ, s ∉ occ ∧ 1 ≤ s := by
  induction w generalizing occ with
  | nil => simp [parkAux]
  | cons p ps ih =>
    let a := firstFree occ p
    obtain ⟨ha,hvac,_⟩ := firstFree_least occ p
    have hpos : 1 ≤ a := (hp p (by simp)).trans ha
    obtain ⟨hlen,hnd,hmem⟩ := ih (a::occ) (fun x hx => hp x (by simp [hx]))
    change (a::parkAux ps (a::occ)).length = (p::ps).length ∧
      (a::parkAux ps (a::occ)).Nodup ∧
      ∀ s ∈ a::parkAux ps (a::occ), s ∉ occ ∧ 1 ≤ s
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨?_,hnd⟩, ?_⟩
    · intro h
      exact (hmem a h).1 (by simp)
    · intro s hs
      rcases List.mem_cons.mp hs with h | h
      · subst s
        exact ⟨hvac,hpos⟩
      · obtain ⟨hn,hp'⟩ := hmem s h
        exact ⟨fun ho => hn (List.mem_cons_of_mem _ ho),hp'⟩

/-- In the actual parking process, even if preferences repeat, occupied
spots cannot repeat. This specializes to every Stirling word. -/
theorem stirling_spots_nodup {m : ℕ} {w : List ℕ} (h : IsStirling m w) :
    (spots w).Nodup := by
  exact (parkAux_invariant w [] (labels_pos h)).2.1

private theorem countP_gap (w occ : List ℕ) (j : ℕ)
    (ho : j ∉ occ) (hg : j ∉ parkAux w occ) :
    w.countP (fun p => decide (p ≤ j)) ≤
      (parkAux w occ).countP (fun s => decide (s < j)) := by
  induction w generalizing occ with
  | nil => simp [parkAux]
  | cons p ps ih =>
    let a := firstFree occ p
    change j ∉ a::parkAux ps (a::occ) at hg
    have hja : j ≠ a := fun h => hg (List.mem_cons.mpr (Or.inl h))
    have htail : j ∉ parkAux ps (a::occ) :=
      fun h => hg (List.mem_cons_of_mem _ h)
    have hnew : j ∉ a::occ := by simp [hja,ho]
    have hrest := ih (a::occ) hnew htail
    have hstep : p ≤ j → a < j := by
      intro hp
      obtain ⟨_,_,hskip⟩ := firstFree_least occ p
      by_contra! hge
      have hlt : j < a := by omega
      exact ho (hskip j hp hlt)
    change (p::ps).countP (fun x => decide (x ≤ j)) ≤
      (a::parkAux ps (a::occ)).countP (fun x => decide (x < j))
    by_cases hp : p ≤ j
    · simp [hp,hstep hp]
      omega
    · by_cases ha : a < j
      · simp [hp,ha]; omega
      · simpa [List.countP_cons,hp,ha] using hrest

private theorem pref_prefix_lower {m : ℕ} {w : List ℕ} (h : IsStirling m w) (j : ℕ) :
    2 * min m j ≤ w.countP (fun x => decide (x ≤ j)) := by
  rw [← Finset.sum_filter_count_eq_countP (fun x : ℕ => x ≤ j) w]
  let I := Finset.Icc 1 (min m j)
  have hsub : I ⊆ w.toFinset.filter (fun x => x ≤ j) := by
    intro x hx
    have hx' : 1 ≤ x ∧ x ≤ min m j := Finset.mem_Icc.mp hx
    have hxm : 1 ≤ x ∧ x ≤ m := ⟨hx'.1,hx'.2.trans (min_le_left _ _)⟩
    have hc : w.count x = 2 := by rw [h.2.1,ite_eq_left hxm]
    apply Finset.mem_filter.mpr
    exact ⟨List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega)),
      hx'.2.trans (min_le_right _ _)⟩
  calc
    2 * min m j = ∑ x ∈ I, w.count x := by
      have hc (x : ℕ) (hx : x ∈ I) : w.count x = 2 := by
        have hx' : 1 ≤ x ∧ x ≤ min m j := Finset.mem_Icc.mp hx
        rw [h.2.1, ite_eq_left ⟨hx'.1,hx'.2.trans (min_le_left _ _)⟩]
      rw [Finset.sum_congr rfl hc]
      simp [I,Nat.card_Icc,Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem positive_nodup_prefix_upper (l : List ℕ) (j : ℕ)
    (hp : ∀ x ∈ l, 1 ≤ x) (hn : l.Nodup) :
    l.countP (fun x => decide (x < j)) ≤ j-1 := by
  rw [← Finset.sum_filter_count_eq_countP (fun x : ℕ => x < j) l]
  let I := l.toFinset.filter (fun x => x < j)
  have hc (x : ℕ) (hx : x ∈ I) : l.count x = 1 :=
    List.count_eq_one_of_mem hn (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
  change (∑ x ∈ I, l.count x) ≤ j-1
  rw [Finset.sum_congr rfl hc]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : I ⊆ Finset.Icc 1 (j-1) := by
    intro x hx
    obtain ⟨hx',hj⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨hp x (List.mem_toFinset.mp hx'),by omega⟩
  have hb := Finset.card_le_card hsub
  simpa [Nat.card_Icc] using hb

/-- The actual spots of any Stirling permutation are exactly the
positive integers up to twice its order, with no ordering assumption.
A vacant spot would force too many lower preferences below it. -/
theorem stirling_spots_mem_iff {m : ℕ} {w : List ℕ} (h : IsStirling m w) (s : ℕ) :
    s ∈ spots w ↔ 1 ≤ s ∧ s ≤ 2*m := by
  obtain ⟨hlen,_,hpos⟩ := parkAux_invariant w [] (labels_pos h)
  have hp : ∀ x ∈ spots w, 1 ≤ x := fun x hx => (hpos x hx).2
  have hall : ∀ j, 1 ≤ j → j ≤ 2*m → j ∈ spots w := by
    intro j hj hjm
    by_contra hg
    have h1 := countP_gap w [] j (by simp) hg
    have h2 := pref_prefix_lower h j
    have h3 := positive_nodup_prefix_upper (spots w) j hp (stirling_spots_nodup h)
    change w.countP (fun p => decide (p ≤ j)) ≤
      (spots w).countP (fun s => decide (s < j)) at h1
    have h4 : j ≤ 2 * min m j := by omega
    omega
  have hs : Finset.Icc 1 (2*m) ⊆ (spots w).toFinset := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hx
    exact List.mem_toFinset.mpr (hall x hlo hhi)
  have hc : (spots w).toFinset.card = 2*m := by
    rw [List.toFinset_card_of_nodup (stirling_spots_nodup h)]
    exact hlen.trans h.1
  have he : Finset.Icc 1 (2*m) = (spots w).toFinset := by
    apply Finset.eq_of_subset_of_card_le hs
    simp [hc,Nat.card_Icc]
  rw [← List.mem_toFinset, ← he, Finset.mem_Icc]

end D5.S3.Combinatorics.Parking.StirlingOccupiedRange
