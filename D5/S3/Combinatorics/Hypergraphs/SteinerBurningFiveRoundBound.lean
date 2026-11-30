/- GID: D5/S3/Combinatorics/Hypergraphs/SteinerBurningFiveRoundBound
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Hypergraphs/SteinerBurningFiveRoundBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=none
   digest: Five ordinary rounds in a Steiner triple system burn at most twenty-five points. -/

import D5.S3.Combinatorics.Hypergraphs.BoseTriplingBurningRefutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! The five-round bound counts pairs whose entire block has already burned. -/

set_option autoImplicit false
namespace D5.S3.Combinatorics.Hypergraphs.SteinerBurningFiveRoundBound

open BoseTriplingBurningRefutation

variable {α : Type} [LinearOrder α]

private def internalPairs (H : Steiner α) (s : Finset α) : Finset (α × α) :=
  (pairs s).filter fun p => H.complete p.1 p.2 ∈ s

private def sortedPair (a b : α) : α × α := (min a b, max a b)

private theorem sortedPair_mem {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : sortedPair a b ∈ pairs s := by
  rcases lt_or_gt_of_ne hab with h | h
  · simpa [sortedPair, min_eq_left h.le, max_eq_right h.le, pairs, ha, hb] using h
  · simpa [sortedPair, min_eq_right h.le, max_eq_left h.le, pairs, ha, hb] using h

private theorem complete_sortedPair (H : Steiner α) (a b : α) :
    H.complete (sortedPair a b).1 (sortedPair a b).2 = H.complete a b := by
  rcases le_total a b with h | h
  · simp [sortedPair, min_eq_left h, max_eq_right h]
  · simp [sortedPair, min_eq_right h, max_eq_left h, H.comm b a]

private theorem pair_mem_left {s : Finset α} {p : α × α} (h : p ∈ pairs s) : p.1 ∈ s :=
  (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1

private theorem pair_mem_right {s : Finset α} {p : α × α} (h : p ∈ pairs s) : p.2 ∈ s :=
  (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2

private theorem pair_lt {s : Finset α} {p : α × α} (h : p ∈ pairs s) : p.1 < p.2 :=
  (Finset.mem_filter.mp h).2

private theorem pairs_mono {s t : Finset α} (h : s ⊆ t) : pairs s ⊆ pairs t := by
  intro p hp
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨h (pair_mem_left hp), h (pair_mem_right hp)⟩, pair_lt hp⟩

private theorem internalPairs_mono (H : Steiner α) {s t : Finset α} (h : s ⊆ t) :
    internalPairs H s ⊆ internalPairs H t := by
  intro p hp
  obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨pairs_mono h hp, h hc⟩

private def propagated (H : Steiner α) (s : Finset α) (u : α) : Finset α :=
  step H s u \ insert u s

private theorem propagated_witness (H : Steiner α) {s : Finset α} {u z : α}
    (hz : z ∈ propagated H s u) :
    ∃ p ∈ pairs s, H.complete p.1 p.2 = z := by
  obtain ⟨hs, hout⟩ := Finset.mem_sdiff.mp hz
  rw [step, Finset.mem_insert, spread, Finset.mem_union] at hs
  rcases hs with he | he | he
  · exact (hout (Finset.mem_insert.mpr (Or.inl he))).elim
  · exact (hout (Finset.mem_insert.mpr (Or.inr he))).elim
  · exact Finset.mem_image.mp he

private def vertex (H : Steiner α) (s : Finset α) (p : α × α) : α :=
  if p.1 ∉ s then p.1 else if p.2 ∉ s then p.2 else H.complete p.1 p.2

private def oldEndpoint (s : Finset α) (p : α × α) : α :=
  if p.1 ∈ s then p.1 else p.2

private theorem vertex_sortedPair (H : Steiner α) (s : Finset α) {a z : α}
    (ha : a ∈ s) (hz : z ∉ s) : vertex H s (sortedPair a z) = z := by
  rcases le_total a z with h | h
  · simp [vertex, sortedPair, min_eq_left h, max_eq_right h, ha, hz]
  · simp [vertex, sortedPair, min_eq_right h, max_eq_left h, hz]

private theorem oldEndpoint_sortedPair (s : Finset α) {a z : α}
    (ha : a ∈ s) (hz : z ∉ s) : oldEndpoint s (sortedPair a z) = a := by
  rcases le_total a z with h | h
  · simp [oldEndpoint, sortedPair, min_eq_left h, max_eq_right h, ha]
  · simp [oldEndpoint, sortedPair, min_eq_right h, max_eq_left h, hz]

private theorem sortedPair_not_mem_pairs {s : Finset α} {a z : α} (hz : z ∉ s) :
    sortedPair a z ∉ pairs s := by
  intro hp
  rcases le_total a z with h | h
  · exact hz (by simpa [sortedPair, max_eq_right h] using pair_mem_right hp)
  · exact hz (by simpa [sortedPair, min_eq_right h] using pair_mem_left hp)

private theorem triple_edges (H : Steiner α) {s t : Finset α} (hst : s ⊆ t)
    {p : α × α} {z : α} (hp : p ∈ pairs s) (hz : z ∈ t) (hnz : z ∉ s)
    (hc : H.complete p.1 p.2 = z) :
    p ∈ internalPairs H t \ internalPairs H s ∧
      sortedPair p.1 z ∈ internalPairs H t \ internalPairs H s ∧
      sortedPair p.2 z ∈ internalPairs H t \ internalPairs H s := by
  have ha := pair_mem_left hp
  have hb := pair_mem_right hp
  have hna : p.1 ≠ z := fun h => hnz (h ▸ ha)
  have hnb : p.2 ≠ z := fun h => hnz (h ▸ hb)
  have hac : H.complete p.1 z = p.2 := by rw [← hc, H.cancel]
  have hbc : H.complete p.2 z = p.1 := by
    rw [← hc, H.comm p.1 p.2, H.cancel]
  refine ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨pairs_mono hst hp, by simpa [hc] using hz⟩, ?_⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨sortedPair_mem (hst ha) hz hna, ?_⟩, ?_⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨sortedPair_mem (hst hb) hz hnb, ?_⟩, ?_⟩⟩
  · exact fun h => hnz (hc ▸ (Finset.mem_filter.mp h).2)
  · rw [complete_sortedPair, hac]
    exact hst hb
  · exact fun h => sortedPair_not_mem_pairs hnz (Finset.mem_filter.mp h).1
  · rw [complete_sortedPair, hbc]
    exact hst ha
  · exact fun h => sortedPair_not_mem_pairs hnz (Finset.mem_filter.mp h).1

private noncomputable def pick (H : Steiner α) {s : Finset α} {u z : α}
    (hz : z ∈ propagated H s u) : α × α :=
  Classical.choose (propagated_witness H hz)

private theorem pick_spec (H : Steiner α) {s : Finset α} {u z : α}
    (hz : z ∈ propagated H s u) :
    pick H hz ∈ pairs s ∧ H.complete (pick H hz).1 (pick H hz).2 = z :=
  Classical.choose_spec (propagated_witness H hz)

private def tripleEdge (p : α × α) (z : α) (i : Fin 3) : α × α :=
  if i = 0 then p else if i = 1 then sortedPair p.1 z else sortedPair p.2 z

private theorem tripleEdge_mem (H : Steiner α) {s t : Finset α} (hst : s ⊆ t)
    {p : α × α} {z : α} (hp : p ∈ pairs s) (hz : z ∈ t) (hnz : z ∉ s)
    (hc : H.complete p.1 p.2 = z) (i : Fin 3) :
    tripleEdge p z i ∈ internalPairs H t \ internalPairs H s := by
  obtain ⟨h₀, h₁, h₂⟩ := triple_edges H hst hp hz hnz hc
  fin_cases i
  · simpa [tripleEdge] using h₀
  · simpa [tripleEdge] using h₁
  · simpa [tripleEdge] using h₂

private theorem vertex_tripleEdge (H : Steiner α) {s : Finset α}
    {p : α × α} {z : α} (hp : p ∈ pairs s) (hz : z ∉ s)
    (hc : H.complete p.1 p.2 = z) (i : Fin 3) :
    vertex H s (tripleEdge p z i) = z := by
  have ha := pair_mem_left hp
  have hb := pair_mem_right hp
  fin_cases i
  · simpa [vertex, tripleEdge, ha, hb] using hc
  · simpa [tripleEdge] using vertex_sortedPair H s ha hz
  · simpa [tripleEdge] using vertex_sortedPair H s hb hz

private theorem tripleEdge_injective {s : Finset α} {p : α × α} {z : α}
    (hp : p ∈ pairs s) (hz : z ∉ s) :
    Function.Injective (tripleEdge p z) := by
  have hn₁ : p ≠ sortedPair p.1 z := fun he =>
    sortedPair_not_mem_pairs hz (he ▸ hp)
  have hn₂ : p ≠ sortedPair p.2 z := fun he =>
    sortedPair_not_mem_pairs hz (he ▸ hp)
  have hn₃ : sortedPair p.1 z ≠ sortedPair p.2 z := by
    intro he
    have h := congrArg (oldEndpoint s) he
    rw [oldEndpoint_sortedPair s (pair_mem_left hp) hz,
      oldEndpoint_sortedPair s (pair_mem_right hp) hz] at h
    exact (pair_lt hp).ne h
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [tripleEdge, Ne.symm hn₁, Ne.symm hn₂, Ne.symm hn₃]

private theorem step_internalPairs (H : Steiner α) (s : Finset α) (u : α) :
    3 * (propagated H s u).card + (internalPairs H s).card ≤
      (internalPairs H (step H s u)).card := by
  classical
  have hst : s ⊆ step H s u :=
    fun _ hz => Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)
  have hcard := Finset.card_sdiff_add_card_eq_card (internalPairs_mono H hst)
  let makeEdge (q : α × Fin 3) : α × α :=
    if h : q.1 ∈ propagated H s u then tripleEdge (pick H h) q.1 q.2 else (u, u)
  have hcount :
      ((propagated H s u).product (Finset.univ : Finset (Fin 3))).card ≤
        (internalPairs H (step H s u) \ internalPairs H s).card := by
    apply Finset.card_le_card_of_injOn makeEdge
    · intro q hq
      have hq₁ := (Finset.mem_product.mp hq).1
      have hout := (Finset.mem_sdiff.mp hq₁).2
      change makeEdge q ∈ internalPairs H (step H s u) \ internalPairs H s
      simpa only [makeEdge, dite_eq_left hq₁] using
        tripleEdge_mem H hst (pick_spec H hq₁).1 (Finset.mem_sdiff.mp hq₁).1
          (fun h => hout (Finset.mem_insert_of_mem h)) (pick_spec H hq₁).2 q.2
    · rintro ⟨z, i⟩ hz ⟨w, j⟩ hw he
      have hz₁ := (Finset.mem_product.mp hz).1
      have hw₁ := (Finset.mem_product.mp hw).1
      have hzs : z ∉ s := fun h => (Finset.mem_sdiff.mp hz₁).2 (Finset.mem_insert_of_mem h)
      have hws : w ∉ s := fun h => (Finset.mem_sdiff.mp hw₁).2 (Finset.mem_insert_of_mem h)
      simp only [makeEdge, dite_eq_left hz₁, dite_eq_left hw₁] at he
      have h := congrArg (vertex H s) he
      rw [vertex_tripleEdge H (pick_spec H hz₁).1 hzs (pick_spec H hz₁).2,
        vertex_tripleEdge H (pick_spec H hw₁).1 hws (pick_spec H hw₁).2] at h
      subst w
      have hij := tripleEdge_injective (pick_spec H hz₁).1 hzs he
      exact Prod.ext rfl hij
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcount
  omega

private theorem card_step_le_propagated (H : Steiner α) (s : Finset α) (u : α) :
    (step H s u).card ≤ s.card + 1 + (propagated H s u).card := by
  have hst : insert u s ⊆ step H s u := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have hcard := Finset.card_sdiff_add_card_eq_card hst
  have hu := Finset.card_insert_le u s
  change (propagated H s u).card + (insert u s).card = (step H s u).card at hcard
  omega

private theorem internalPairs_burned (H : Steiner α) (xs : List α) :
    3 * (burned H ∅ xs).card ≤ (internalPairs H (burned H ∅ xs)).card + 3 * xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp [burned]
  | append_singleton ys u ih =>
      rw [show burned H ∅ (ys ++ [u]) = step H (burned H ∅ ys) u by
        simp [burned, List.foldl_append]]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      have h := step_internalPairs H (burned H ∅ ys) u
      have hg := card_step_le_propagated H (burned H ∅ ys) u
      omega

private theorem card_step_le_external (H : Steiner α) (s : Finset α) (u : α) :
    (step H s u).card + (internalPairs H s).card ≤ s.card + s.card.choose 2 + 1 := by
  let outside := pairs s \ internalPairs H s
  have hcount : outside.card + (internalPairs H s).card = (pairs s).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hsub : step H s u ⊆
      insert u (s ∪ outside.image fun p => H.complete p.1 p.2) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with he | hs
    · exact Finset.mem_insert.mpr (Or.inl he)
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp hs with hs | hs
    · exact Finset.mem_union_left _ hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    by_cases hh : H.complete p.1 p.2 ∈ s
    · exact Finset.mem_union_left _ hh
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p, Finset.mem_sdiff.mpr ⟨hp, fun h => hh (Finset.mem_filter.mp h).2⟩, rfl⟩)
  have ha := Finset.card_le_card hsub
  have hb := Finset.card_insert_le u (s ∪ outside.image fun p => H.complete p.1 p.2)
  have hc := Finset.card_union_le s (outside.image fun p => H.complete p.1 p.2)
  have hd := Finset.card_image_le (s := outside) (f := fun p => H.complete p.1 p.2)
  have he := card_pairs_le s
  omega

/-- Five synchronous rounds, including their chosen sources, burn at most twenty-five points. -/
theorem burned_card_le_twentyfive (H : Steiner α) (xs : List α) (hlen : xs.length ≤ 5) :
    (burned H ∅ xs).card ≤ 25 := by
  induction xs using List.reverseRecOn with
  | nil => simp [burned]
  | append_singleton ys u _ =>
      have hy : ys.length ≤ 4 := by simpa using hlen
      rw [show burned H ∅ (ys ++ [u]) = step H (burned H ∅ ys) u by
        simp [burned, List.foldl_append]]
      let _ : Inhabited α := ⟨u⟩
      have hm := burned_le_four H ys hy
      have hi := internalPairs_burned H ys
      have hs := card_step_le_external H (burned H ∅ ys) u
      generalize (burned H ∅ ys).card = m at hm hi hs
      interval_cases m <;> norm_num [Nat.choose_two_right] at hi hs <;> omega

/-- A Steiner triple system with more than twenty-five points needs at least six rounds. -/
theorem six_le_burning_of_card_gt_twentyfive [Fintype α] (H : Steiner α)
    (h : 25 < Fintype.card α) : 6 ≤ burning H := by
  classical
  by_contra! hs
  change Nat.find (exists_run_length H) < 6 at hs
  obtain ⟨xs, hx, hlen⟩ := Nat.find_spec (exists_run_length H)
  have hb := burned_card_le_twentyfive H xs (by omega)
  rw [hx.2, Finset.card_univ] at hb
  exact (not_le_of_gt h) hb

end D5.S3.Combinatorics.Hypergraphs.SteinerBurningFiveRoundBound
