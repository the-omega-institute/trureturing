/- GID: D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the persistent liminal burning time when the dimension is at least four times capacity plus five. -/

import D5.S3.Combinatorics.Graph.Hypercube.LiminalBurningUpper
import D5.S3.Combinatorics.Graph.Hypercube.PrescribedRankAntichain
import Mathlib.Data.Fin.Embedding

/-! A Saboteur strategy using a prescribed-rank antichain. -/

set_option autoImplicit false



open Finset
open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning

/-- At each rank from 3 through `n - 3`, supply exactly `k` vertices omitting
the distinguished coordinate. Distinct supplied vertices are incomparable. -/
private def PrescribedAntichain {n : ℕ} (k : ℕ) (marker : Fin n)
    (family : ℕ → Finset (Vertex n)) : Prop :=
  (∀ r, 3 ≤ r → r ≤ n - 3 → (family r).card = k) ∧
  (∀ r, 3 ≤ r → r ≤ n - 3 → ∀ x ∈ family r, x.card = r ∧ marker ∉ x) ∧
  (∀ r s, 3 ≤ r → r ≤ n - 3 → 3 ≤ s → s ≤ n - 3 →
    ∀ x ∈ family r, ∀ y ∈ family s, x ≠ y → ¬ x ⊆ y)

private theorem spread_nil (n : ℕ) : spread (∅ : Finset (Vertex n)) = ∅ := by
  simp [spread]

/-- The fire ignited at time `i` has radius `t - i` after round `t`. -/
private def Exposed {n : ℕ} (burned : Finset (Vertex n)) (t : ℕ)
    (fires : ℕ → Vertex n) : Prop :=
  ∀ x, x ∈ burned ↔ ∃ i, 1 ≤ i ∧ i ≤ t ∧ distance (fires i) x ≤ t - i

private theorem exposed_spread {n t : ℕ} {burned : Finset (Vertex n)}
    {fires : ℕ → Vertex n} (h : Exposed burned t fires) (x : Vertex n) :
    x ∈ spread burned ↔ ∃ i, 1 ≤ i ∧ i ≤ t ∧ distance (fires i) x ≤ t + 1 - i := by
  rw [mem_spread]
  constructor
  · rintro (hx | ⟨y, hy, hxy⟩)
    · obtain ⟨i, hi, hit, hd⟩ := (h _).mp hx
      exact ⟨i, hi, hit, hd.trans (by omega)⟩
    · obtain ⟨i, hi, hit, hd⟩ := (h _).mp hy
      have hdist := (distance_succ_iff (fires i) x (t - i)).mpr (Or.inr ⟨y, hd, hxy⟩)
      exact ⟨i, hi, hit, hdist.trans (by omega)⟩
  · rintro ⟨i, hi, hit, hd⟩
    rcases (distance_succ_iff (fires i) x (t - i)).mp (hd.trans (by omega)) with
      hd | ⟨y, hy, hxy⟩
    · exact Or.inl ((h _).mpr ⟨i, hi, hit, hd⟩)
    · exact Or.inr ⟨y, (h _).mpr ⟨i, hi, hit, hy⟩, hxy⟩

private theorem exposed_ignite {n t : ℕ} {s : State n} {fires : ℕ → Vertex n}
    (h : Exposed s.burned t fires) (m : Finset (Vertex n)) (a : Vertex n) :
    Exposed (ignite s m a).burned (t + 1) (Function.update fires (t + 1) a) := by
  intro x
  change x ∈ insert a (spread s.burned) ↔ _
  rw [mem_insert, exposed_spread h]
  constructor
  · rintro (rfl | ⟨i, hi, hit, hd⟩)
    · exact ⟨t + 1, by omega, le_rfl, by simp [distance]⟩
    · refine ⟨i, hi, by omega, ?_⟩
      simpa [Function.update_of_ne (show i ≠ t + 1 by omega)] using hd
  · rintro ⟨i, hi, hit, hd⟩
    by_cases he : i = t + 1
    · subst i
      exact Or.inl (by simpa [distance, eq_comm] using hd)
    · exact Or.inr ⟨i, hi, by omega, by simpa [Function.update_of_ne he] using hd⟩

private theorem legal_full {n k : ℕ} {s : State n} {m : Finset (Vertex n)}
    (hm : m ⊆ fresh s) (hc : m.card = k) : LegalMenu k s m :=
  ⟨hm, hc.trans (min_eq_left (hc ▸ card_le_card hm)).symm⟩

private theorem deny_round {n k t : ℕ} {s : State n} {m : Finset (Vertex n)}
    (hm : LegalMenu k s m) (hne : m.Nonempty)
    (h : ∀ a ∈ eligible s m, ¬ Wins k t (ignite s m a)) : ¬ Wins k (t + 1) s := by
  intro hw
  rcases hw with hall | hw
  · obtain ⟨a, ha⟩ := hne
    exact (mem_sdiff.mp (hm.1 ha)).2 (mem_union_left _ (hall ▸ mem_univ a))
  · obtain ⟨a, ha, haw⟩ := hw m hm
    exact h a ha haw

private def shift {n : ℕ} (a : Vertex n) : Equiv.Perm (Vertex n) where
  toFun x := x ∆ a
  invFun x := x ∆ a
  left_inv x := symmDiff_symmDiff_cancel_right a x
  right_inv x := symmDiff_symmDiff_cancel_right a x

@[simp] private theorem shift_twice {n : ℕ} (a x : Vertex n) :
    shift a (shift a x) = x :=
  (shift a).left_inv x

private theorem shift_distance {n : ℕ} (a x y : Vertex n) :
    distance (shift a x) (shift a y) = distance x y := by
  change ((x ∆ a) ∆ (y ∆ a)).card = (x ∆ y).card
  rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]

private theorem first_distance {n : ℕ} (a x : Vertex n) :
    distance a x = (shift a x).card := by
  exact congrArg card (symmDiff_comm a x)

private theorem distance_card_le {n : ℕ} (x y : Vertex n) :
    y.card ≤ x.card + distance x y := by
  have hsub : y \ x ⊆ x ∆ y := by
    intro i hi
    obtain ⟨hy, hx⟩ := mem_sdiff.mp hi
    simp [mem_symmDiff, hx, hy]
  have hc := card_le_card hsub
  have hd := card_le_card_sdiff_add_card (s := y) (t := x)
  unfold distance
  omega

private theorem distance_of_incomparable {n : ℕ} {x y : Vertex n}
    (hxy : ¬ x ⊆ y) : y.card + 2 ≤ x.card + distance x y := by
  obtain ⟨i, hi⟩ := not_subset.mp hxy
  have hpos : 0 < (x \ y).card := card_pos.mpr ⟨i, mem_sdiff.mpr hi⟩
  have hd : distance x y = (x \ y).card + (y \ x).card := by
    unfold distance
    rw [Finset.symmDiff_def]
    apply card_union_of_disjoint
    exact disjoint_left.mpr fun j hj hj' => (mem_sdiff.mp hj).2 (mem_sdiff.mp hj').1
  have hx := card_sdiff_add_card_inter x y
  have hy := card_sdiff_add_card_inter y x
  rw [inter_comm y x] at hy
  omega

private def singletonEmb (n : ℕ) : Fin n ↪ Vertex n :=
  ⟨fun i => {i}, fun _ _ h => singleton_inj.mp h⟩

private def star {n : ℕ} (leaves : Finset (Fin n)) : Finset (Vertex n) :=
  insert ∅ (leaves.map (singletonEmb n))

private theorem star_card {n : ℕ} (leaves : Finset (Fin n)) :
    (star leaves).card = leaves.card + 1 := by
  rw [star, card_insert_of_notMem, card_map]
  intro h
  obtain ⟨i, _, hi⟩ := mem_map.mp h
  change ({i} : Vertex n) = ∅ at hi
  exact singleton_ne_empty i hi

private def pairEmb {n : ℕ} (i : Fin n) : {j : Fin n // j ≠ i} ↪ Vertex n where
  toFun j := {i, j.val}
  inj' := by
    intro j l h
    apply Subtype.ext
    change ({i, j.val} : Vertex n) = {i, l.val} at h
    have hj : j.val ∈ ({i, l.val} : Vertex n) := by rw [← h]; simp
    simpa [j.property] using hj

private def pairs {n : ℕ} (i : Fin n) : Finset (Vertex n) :=
  (univ : Finset {j : Fin n // j ≠ i}).map (pairEmb i)

private theorem pairs_card {n : ℕ} (i : Fin n) : (pairs i).card = n - 1 := by
  simp [pairs, Fintype.card_subtype_compl]

private theorem pairs_spec {n : ℕ} {i : Fin n} {x : Vertex n} (hx : x ∈ pairs i) :
    x.card = 2 ∧ i ∈ x := by
  obtain ⟨j, _, rfl⟩ := mem_map.mp hx
  change ({i, j.val} : Vertex n).card = 2 ∧ i ∈ ({i, j.val} : Vertex n)
  simp [Ne.symm j.property]

private theorem star_normalized {n : ℕ} {leaves : Finset (Fin n)} {a : Vertex n}
    (ha : a ∈ star leaves) (i₀ : Fin n) :
    ∃ i : Fin n, ∀ x ∈ star leaves, (shift a x).card ≤ 1 ∨ shift a x ∈ pairs i := by
  have cases_star {x : Vertex n} (hx : x ∈ star leaves) :
      x = ∅ ∨ ∃ j ∈ leaves, x = {j} := by
    rcases mem_insert.mp hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      exact Or.inr ⟨j, hj, rfl⟩
  rcases cases_star ha with rfl | ⟨i, _, rfl⟩
  · refine ⟨i₀, fun x hx => Or.inl ?_⟩
    rcases cases_star hx with rfl | ⟨j, _, rfl⟩
    · change ((⊥ : Vertex n) ∆ ⊥).card ≤ 1
      simp
    · change (({j} : Vertex n) ∆ ⊥).card ≤ 1
      rw [symmDiff_bot, card_singleton]
  · refine ⟨i, fun x hx => ?_⟩
    rcases cases_star hx with rfl | ⟨j, _, rfl⟩
    · left
      change ((⊥ : Vertex n) ∆ {i}).card ≤ 1
      rw [bot_symmDiff, card_singleton]
    · by_cases he : j = i
      · subst j
        exact Or.inl (by simp [shift])
      · refine Or.inr (mem_map.mpr ⟨⟨j, he⟩, mem_univ _, ?_⟩)
        change ({i, j} : Vertex n) = {j} ∆ {i}
        ext l
        by_cases hli : l = i <;> by_cases hlj : l = j <;>
          simp_all [mem_symmDiff]


private theorem fresh_of_unburned_unrevealed {n : ℕ} {s : State n} {x : Vertex n}
    (hb : x ∉ spread s.burned) (hr : x ∉ s.revealed) : x ∈ fresh s :=
  mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim hb hr⟩

private theorem eligible_revealed {n : ℕ} {s : State n} {m : Finset (Vertex n)}
    {x : Vertex n} (hx : x ∈ eligible s m) : (x ∈ s.revealed ∨ x ∈ m) :=
  mem_union.mp (mem_sdiff.mp hx).1

private theorem first_unburned {n t : ℕ} {s : State n} {fires : ℕ → Vertex n}
    {a x : Vertex n} (he : Exposed s.burned t fires) (ht : 1 ≤ t) (ha : fires 1 = a)
    (hx : x ∉ spread s.burned) : t < (shift a x).card := by
  by_contra! h
  apply hx
  apply (exposed_spread he x).mpr
  refine ⟨1, le_rfl, ht, ?_⟩
  rw [ha, first_distance]
  omega

private def OfferedBy {n : ℕ} (i : Fin n) (family : ℕ → Finset (Vertex n))
    (t : ℕ) (x : Vertex n) : Prop :=
  x ∈ pairs i ∨ ∃ r, 3 ≤ r ∧ r ≤ t ∧ x ∈ family r

private theorem OfferedBy.mono {n u v : ℕ} {i : Fin n} {family : ℕ → Finset (Vertex n)}
    {x : Vertex n} (h : OfferedBy i family u x) (huv : u ≤ v) :
    OfferedBy i family v x := by
  rcases h with h | ⟨r, hr, hru, hx⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, hr, hru.trans huv, hx⟩

private theorem OfferedBy.card_le {n k t : ℕ} {i : Fin n}
    {family : ℕ → Finset (Vertex n)} {x : Vertex n} (h : OfferedBy i family t x)
    (hf : PrescribedAntichain k i family) (ht : t ≤ n - 3) (ht₂ : 2 ≤ t) :
    x.card ≤ t := by
  rcases h with h | ⟨r, hr, hrt, hx⟩
  · simpa [(pairs_spec h).1] using ht₂
  · simpa [(hf.2.1 r hr (hrt.trans ht) x hx).1] using hrt

private theorem OfferedBy.not_subset_next {n k t : ℕ} {i : Fin n}
    {family : ℕ → Finset (Vertex n)} {x y : Vertex n} (h : OfferedBy i family t x)
    (hf : PrescribedAntichain k i family) (ht : t + 1 ≤ n - 3) (ht₂ : 2 ≤ t)
    (hy : y ∈ family (t + 1)) : ¬ x ⊆ y := by
  obtain ⟨hyc, hyi⟩ := hf.2.1 (t + 1) (by omega) ht y hy
  rcases h with h | ⟨r, hr, hrt, hx⟩
  · exact fun hsub => hyi (hsub (pairs_spec h).2)
  · apply hf.2.2 r (t + 1) hr (by omega) (by omega) ht x hx y hy
    intro he
    have hxc := (hf.2.1 r hr (by omega) x hx).1
    rw [he, hyc] at hxc
    omega

private structure Position {n : ℕ} (a : Vertex n) (i : Fin n)
    (family : ℕ → Finset (Vertex n)) (t : ℕ) (s : State n) (fires : ℕ → Vertex n) : Prop where
  exposure : Exposed s.burned t fires
  first : fires 1 = a
  later : ∀ j, 2 ≤ j → j ≤ t → OfferedBy i family j (shift a (fires j))
  reveals : ∀ x ∈ s.revealed, (shift a x).card ≤ 1 ∨ OfferedBy i family t (shift a x)

private theorem Position.revealed_card {n k t : ℕ} {a : Vertex n} {i : Fin n}
    {family : ℕ → Finset (Vertex n)} {s : State n} {fires : ℕ → Vertex n}
    (h : Position a i family t s fires) (hf : PrescribedAntichain k i family)
    (ht : 2 ≤ t) (ht' : t ≤ n - 3) {x : Vertex n} (hx : x ∈ s.revealed) :
    (shift a x).card ≤ t := by
  rcases h.reveals x hx with hsmall | ho
  · omega
  · exact ho.card_le hf ht' ht

private theorem Position.fire_card {n k t : ℕ} {a : Vertex n} {i : Fin n}
    {family : ℕ → Finset (Vertex n)} {s : State n} {fires : ℕ → Vertex n}
    (h : Position a i family t s fires) (hf : PrescribedAntichain k i family)
    (ht : t ≤ n - 3) {j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    (shift a (fires j)).card ≤ j := by
  by_cases he : j = 1
  · subst j
    rw [h.first]
    simp [shift]
  · exact (h.later j (by omega) hjt).card_le hf (hjt.trans ht) (by omega)

private theorem Position.fresh_next {n k t : ℕ} {a : Vertex n} {i : Fin n}
    {family : ℕ → Finset (Vertex n)} {s : State n} {fires : ℕ → Vertex n}
    (h : Position a i family t s fires) (hf : PrescribedAntichain k i family)
    (ht : 2 ≤ t) (hr : t + 1 ≤ n - 3) {x : Vertex n} (hx : shift a x ∈ family (t + 1)) :
    x ∈ fresh s := by
  have hc := (hf.2.1 (t + 1) (by omega) hr _ hx).1
  apply fresh_of_unburned_unrevealed
  · intro hb
    obtain ⟨j, hj, hjt, hd⟩ := (exposed_spread h.exposure x).mp hb
    by_cases hfirst : j = 1
    · subst j
      rw [h.first, first_distance, hc] at hd
      omega
    · have ho := h.later j (by omega) hjt
      have hsep := (ho.mono hjt).not_subset_next hf hr ht hx
      have hdist := distance_of_incomparable hsep
      rw [shift_distance] at hdist
      have hfire := ho.card_le hf (by omega) (by omega)
      omega
  · intro hreveal
    have := h.revealed_card hf ht (by omega) hreveal
    omega

private theorem Position.fresh_large {n k t : ℕ} {a : Vertex n} {i : Fin n}
    {family : ℕ → Finset (Vertex n)} {s : State n} {fires : ℕ → Vertex n}
    (h : Position a i family t s fires) (hf : PrescribedAntichain k i family)
    (ht : 2 ≤ t) (hr : t ≤ n - 3) {x : Vertex n} (hx : t + 1 < (shift a x).card) :
    x ∈ fresh s := by
  apply fresh_of_unburned_unrevealed
  · intro hb
    obtain ⟨j, hj, hjt, hd⟩ := (exposed_spread h.exposure x).mp hb
    have hcard := distance_card_le (shift a (fires j)) (shift a x)
    rw [shift_distance] at hcard
    have := h.fire_card hf hr hj hjt
    omega
  · intro hreveal
    have := h.revealed_card hf ht hr hreveal
    omega

private theorem Position.advance {n t : ℕ} {a : Vertex n} {i : Fin n}
    {family : ℕ → Finset (Vertex n)} {s : State n} {fires : ℕ → Vertex n}
    (h : Position a i family t s fires) (ht : 2 ≤ t) {m : Finset (Vertex n)}
    (hm : ∀ x ∈ m, shift a x ∈ family (t + 1)) {b : Vertex n} (hb : b ∈ eligible s m) :
    Position a i family (t + 1) (ignite s m b) (Function.update fires (t + 1) b) := by
  have hreveals : ∀ x ∈ s.revealed ∪ m,
      (shift a x).card ≤ 1 ∨ OfferedBy i family (t + 1) (shift a x) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (h.reveals x hx).imp_right fun ho => ho.mono (by omega)
    · exact Or.inr (Or.inr ⟨t + 1, by omega, le_rfl, hm x hx⟩)
  refine ⟨exposed_ignite h.exposure m b, ?_, ?_, hreveals⟩
  · simpa only [Function.update_of_ne (show 1 ≠ t + 1 by omega)] using h.first
  · intro j hj hjt
    by_cases he : j = t + 1
    · subst j
      rw [Function.update_self]
      have hlarge := first_unburned h.exposure (by omega) h.first (mem_sdiff.mp hb).2
      exact (hreveals b (mem_sdiff.mp hb).1).resolve_left (by omega)
    · rw [Function.update_of_ne he]
      exact h.later j hj (by omega)

private theorem shifted_map_mem {n : ℕ} {a x : Vertex n} {m : Finset (Vertex n)}
    (hx : x ∈ m.map (shift a).toEmbedding) : shift a x ∈ m := by
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  simpa only [Equiv.toEmbedding_apply, shift_twice] using hy

private theorem final_round {n k t : ℕ} {a : Vertex n} {i : Fin n}
    {family : ℕ → Finset (Vertex n)} {s : State n} {fires : ℕ → Vertex n}
    (h : Position a i family t s fires) (hf : PrescribedAntichain k i family)
    (ht : 2 ≤ t) (horizon : t + 1 = n - 2) (hk : 0 < k) (hkn : k ≤ n) :
    ¬ Wins k 1 s := by
  let candidates := (univ : Vertex n).powersetCard (n - 1)
  have hcandidates : candidates.card = n := by
    have hn : n = (n - 1) + 1 := by omega
    simp only [candidates, card_powersetCard, card_univ, Fintype.card_fin]
    conv_lhs => congr; rw [hn]
    exact (Nat.choose_succ_self_right (n - 1)).trans hn.symm
  obtain ⟨menu, hsub, hcard⟩ := exists_subset_card_eq (s := candidates) (by omega : k ≤ candidates.card)
  let m := menu.map (shift a).toEmbedding
  have hmcard : m.card = k := by simpa [m] using hcard
  have hmrank (x : Vertex n) (hx : x ∈ m) : (shift a x).card = n - 1 :=
    (mem_powersetCard.mp (hsub (shifted_map_mem hx))).2
  have hm : m ⊆ fresh s := fun x hx =>
    h.fresh_large hf ht (by omega) (by rw [hmrank x hx]; omega)
  let survivor := shift a (univ : Vertex n)
  have hsurvivor_card : (shift a survivor).card = n := by simp [survivor]
  have hsurvivor_fresh : survivor ∈ fresh s :=
    h.fresh_large hf ht (by omega) (by rw [hsurvivor_card]; omega)
  apply deny_round (t := 0) (legal_full hm hmcard) (card_pos.mp (hmcard ▸ hk))
  intro b hb hw
  have hburn : survivor ∈ insert b (spread s.burned) := by
    change insert b (spread s.burned) = univ at hw
    rw [hw]
    exact mem_univ _
  rcases mem_insert.mp hburn with he | hspread
  · subst b
    rcases eligible_revealed hb with hold | hnew
    · exact (mem_sdiff.mp hsurvivor_fresh).2 (mem_union_right _ hold)
    · have := hmrank _ hnew
      omega
  · exact (mem_sdiff.mp hsurvivor_fresh).2 (mem_union_left _ hspread)

private theorem remaining_rounds {n k : ℕ} {a : Vertex n} {i : Fin n}
    {family : ℕ → Finset (Vertex n)} (hf : PrescribedAntichain k i family)
    (hk : 0 < k) (hkn : k ≤ n) (tail : ℕ) {t : ℕ} {s : State n}
    {fires : ℕ → Vertex n} (ht : 2 ≤ t) (horizon : t + (tail + 1) = n - 2)
    (h : Position a i family t s fires) : ¬ Wins k (tail + 1) s := by
  induction tail generalizing t s fires with
  | zero => exact final_round h hf ht (by omega) hk hkn
  | succ tail ih =>
    let m := (family (t + 1)).map (shift a).toEmbedding
    have hr : t + 1 ≤ n - 3 := by omega
    have hmcard : m.card = k := by simpa [m] using hf.1 (t + 1) (by omega) hr
    have hm : m ⊆ fresh s := fun _ hx => h.fresh_next hf ht hr (shifted_map_mem hx)
    apply deny_round (legal_full hm hmcard) (card_pos.mp (hmcard ▸ hk))
    intro b hb
    exact ih (by omega) (by omega) (h.advance ht (fun _ => shifted_map_mem) hb)

/-- With the prescribed antichain supplier, the Saboteur survives through round
`n - 2` against every sequence of eligible ignitions. -/
private theorem lower_bound_of_antichain {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k + 5 ≤ n)
    (supplier : ∀ i : Fin n, ∃ family, PrescribedAntichain k i family) :
    ¬ Wins k (n - 2) (initial n) := by
  rw [show n - 2 = (n - 5) + 1 + 1 + 1 by omega]
  obtain ⟨leaves, _, hleaves⟩ := exists_subset_card_eq (s := (univ : Vertex n))
    (n := k - 1) (by simp; omega)
  let m₁ := star leaves
  have hkpos : 0 < k := by omega
  have h₁card : m₁.card = k := by
    change (star leaves).card = k
    rw [star_card, hleaves]
    omega
  have h₁legal : LegalMenu k (initial n) m₁ :=
    legal_full (by simp [fresh, initial, spread_nil]) h₁card
  apply deny_round h₁legal (card_pos.mp (h₁card ▸ hkpos))
  intro a ha
  have ha₁ : a ∈ m₁ := by simpa [eligible, initial, spread_nil] using ha
  obtain ⟨i, hnormalized⟩ := star_normalized ha₁ (⟨0, by omega⟩ : Fin n)
  obtain ⟨family, hf⟩ := supplier i
  let s₁ := ignite (initial n) m₁ a
  let fires₀ : ℕ → Vertex n := fun _ => ∅
  let fires₁ := Function.update fires₀ 1 a
  have hzero : Exposed (initial n).burned 0 fires₀ := by simp [Exposed, initial]
  have h₁exposure : Exposed s₁.burned 1 fires₁ := exposed_ignite hzero m₁ a
  have hfirst : fires₁ 1 = a := Function.update_self ..
  have h₁reveals : s₁.revealed = m₁ := by simp [s₁, ignite, initial]
  let candidates := pairs i \ m₁.map (shift a).toEmbedding
  have hpool : k ≤ candidates.card := by
    have hbound := card_le_card_sdiff_add_card (s := pairs i) (t := m₁.map (shift a).toEmbedding)
    rw [pairs_card, card_map, h₁card] at hbound
    change n - 1 ≤ candidates.card + k at hbound
    omega
  obtain ⟨menu, hsub, hcard⟩ := exists_subset_card_eq hpool
  let m₂ := menu.map (shift a).toEmbedding
  have h₂card : m₂.card = k := by simpa [m₂] using hcard
  have h₂spec (x : Vertex n) (hx : x ∈ m₂) : shift a x ∈ candidates :=
    hsub (shifted_map_mem hx)
  have h₂fresh : m₂ ⊆ fresh s₁ := by
    intro x hx
    obtain ⟨hpair, hnew⟩ := mem_sdiff.mp (h₂spec x hx)
    apply fresh_of_unburned_unrevealed
    · intro hburn
      obtain ⟨j, hj, hj₁, hd⟩ := (exposed_spread h₁exposure x).mp hburn
      have he : j = 1 := by omega
      subst j
      rw [hfirst, first_distance, (pairs_spec hpair).1] at hd
      omega
    · intro hold
      exact hnew (mem_map.mpr ⟨x, h₁reveals ▸ hold, rfl⟩)
  apply deny_round (legal_full h₂fresh h₂card) (card_pos.mp (h₂card ▸ hkpos))
  intro b hb
  have h₂reveals : ∀ x ∈ s₁.revealed ∪ m₂,
      (shift a x).card ≤ 1 ∨ shift a x ∈ pairs i := by
    intro x hx
    rcases mem_union.mp hx with hold | hnew
    · apply hnormalized x
      simpa only [h₁reveals] using hold
    · exact Or.inr (mem_sdiff.mp (h₂spec x hnew)).1
  have h₂position : Position a i family 2 (ignite s₁ m₂ b) (Function.update fires₁ 2 b) := by
    refine ⟨exposed_ignite h₁exposure m₂ b, ?_, ?_, ?_⟩
    · simpa only [Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] using hfirst
    · intro j hj hj₂
      have he : j = 2 := by omega
      subst j
      rw [Function.update_self]
      have hlarge := first_unburned h₁exposure (by decide) hfirst (mem_sdiff.mp hb).2
      exact Or.inl ((h₂reveals b (mem_sdiff.mp hb).1).resolve_left (by omega))
    · intro x hx
      exact (h₂reveals x hx).imp_right Or.inl
  exact remaining_rounds hf hkpos (by omega) (n - 5) (by decide) (by omega) h₂position

/-- Transport a rank family on `Fin (n - 1)` to the game by skipping the
coordinate selected by star normalization. -/
private theorem lower_bound_of_rank_family {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k + 5 ≤ n)
    {family : ℕ → Finset (Vertex (n - 1))}
    (count : ∀ r, 3 ≤ r → r ≤ n - 3 → (family r).card = k)
    (rank : ∀ r, 3 ≤ r → r ≤ n - 3 → ∀ x ∈ family r, x.card = r)
    (incomparable : ∀ r s, 3 ≤ r → r ≤ n - 3 → 3 ≤ s → s ≤ n - 3 →
      ∀ x ∈ family r, ∀ y ∈ family s, x ≠ y → ¬ x ⊆ y) :
    ¬ Wins k (n - 2) (initial n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  apply lower_bound_of_antichain hk hn
  intro i
  let coords := i.succAboveEmb
  let lift := (Finset.mapEmbedding coords).toEmbedding
  refine ⟨fun r => (family r).map lift, ?_, ?_, ?_⟩
  · intro r hr hr'
    simpa only [card_map] using count r hr hr'
  · intro r hr hr' x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    change (y.map coords).card = r ∧ i ∉ y.map coords
    refine ⟨by simpa only [card_map] using rank r hr hr' y hy, ?_⟩
    intro hi
    obtain ⟨j, _, hj⟩ := mem_map.mp hi
    exact i.succAbove_ne j hj
  · intro r s hr hr' hs hs' x hx y hy hne hsub
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    exact incomparable r s hr hr' hs hs' x' hx' y' hy'
      (fun he => hne (congrArg lift he)) (map_subset_map.mp hsub)

/-- For `k ≥ 2` and `n ≥ 4 * k + 5`, the Arsonist cannot finish by round
`n - 2` in the persistent-reveal game. -/
private theorem fixed_k_lower_bound {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k + 5 ≤ n) :
    ¬ Wins k (n - 2) (initial n) := by
  let U : Vertex (n - 1) := univ
  have hcard : U.card = n - 1 := by simp [U]
  obtain ⟨family, hspec, hsep, _⟩ :=
    PrescribedRankAntichain.exists_fixed_k_rank_antichain U k (by omega) (by omega)
  have atRank (r : ℕ) (hr : 3 ≤ r) (hupper : r ≤ n - 3) :=
    hspec r hr (by omega)
  apply lower_bound_of_rank_family hk hn (family := family)
  · exact fun r hr hupper => (atRank r hr hupper).1
  · exact fun r hr hupper x hx => ((atRank r hr hupper).2 x hx).2
  · intro r s _ _ _ _ x hx y hy hxy
    exact hsep hx hy hxy

/-- For `k ≥ 2` and `n ≥ 4 * k + 5`, the least winning horizon is `n - 1`. -/
theorem fixed_k_burning_time_eq {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k + 5 ≤ n) :
    burningTime k n = n - 1 := by
  have ht : (n - 2) + 1 = n - 1 := by omega
  have hwin := fixed_k_upper n k (by omega) hk
  simpa only [ht] using burning_time_eq_of_bounds (ht.symm ▸ hwin) (fixed_k_lower_bound hk hn)

end D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
