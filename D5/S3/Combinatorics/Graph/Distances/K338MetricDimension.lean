/- GID: D5/S3/Combinatorics/Graph/Distances/K338MetricDimension
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/K338MetricDimension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact metric dimension of the direct product K3 x K3 x K8. -/

import D5.S3.Combinatorics.Graph.Distances.GraphDistance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# Metric dimension of K₃ × K₃ × K₈

Foster-Greenwood and Uhl, arXiv:2507.16169v1, §5.1, Example 5.2.
The third-coordinate fibers give the lower bound. The upper bound uses the
authors' row and missing-column table with zero-based labels.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Graph.Distances.K338MetricDimension

private abbrev Cell := Fin 3 × Fin 3
private abbrev Vertex (n : ℕ) := Cell × Fin n

/-- The direct product of complete graphs. -/
def graph (n : ℕ) : SimpleGraph ((Fin 3 × Fin 3) × Fin n) where
  Adj u v := u.1.1 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2 ∧ u.2 ≠ v.2
  symm := by
    constructor
    intro u v h
    exact ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (n : ℕ) : DecidableRel (graph n).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The source resolving-set predicate, using actual shortest-path distance. -/
private def Resolves {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ w ∈ S, G.dist u w ≠ G.dist v w

/-- The infimum of sizes of sets that resolve the shortest-path distance. -/
noncomputable def metricDimension {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ Resolves G S}

private def coordinateDistance {n : ℕ} (u v : Vertex n) : ℕ :=
  if u = v then 0 else if (graph n).Adj u v then 1 else 2

private theorem connected_and_dist {n : ℕ} (hn : 3 ≤ n) :
    (graph n).Connected ∧ ∀ u v, (graph n).dist u v = coordinateDistance u v := by
  let : Nonempty (Vertex n) := ⟨((0, 0), ⟨0, by omega⟩)⟩
  apply OmegaMath.Combinatorics.Graph.GraphDistance.distance_certificate
  · intro u v
    by_cases huv : u = v
    · simp [coordinateDistance, huv]
    · by_cases h : (graph n).Adj u v <;> simp [coordinateDistance, huv, h]
  · intro u v w huv
    by_cases hvw : v = w
    · subst w
      have hne := (graph n).ne_of_adj huv
      simp [coordinateDistance, hne, huv]
    · have hr : 1 ≤ coordinateDistance v w := by
        by_cases h : (graph n).Adj v w <;> simp [coordinateDistance, hvw, h]
      have hl : coordinateDistance u w ≤ 2 := by
        unfold coordinateDistance
        split <;> (try split) <;> omega
      omega
  · intro u v h
    have huv : u ≠ v := fun e => h (by simp [coordinateDistance, e])
    by_cases ha : (graph n).Adj u v
    · exact ⟨v, ha, by simp [coordinateDistance, huv, ha]⟩
    · obtain ⟨a, hau, hav⟩ := Fin.exists_ne_and_ne_of_two_lt u.1.1 v.1.1 (by decide)
      obtain ⟨b, hbu, hbv⟩ := Fin.exists_ne_and_ne_of_two_lt u.1.2 v.1.2 (by decide)
      obtain ⟨c, hcu, hcv⟩ := Fin.exists_ne_and_ne_of_two_lt u.2 v.2 (by omega)
      let w : Vertex n := ((a, b), c)
      have huw : (graph n).Adj u w := ⟨Ne.symm hau, Ne.symm hbu, Ne.symm hcu⟩
      have hwv : (graph n).Adj w v := ⟨hav, hbv, hcv⟩
      exact ⟨w, huw, by simp [coordinateDistance, (graph n).ne_of_adj hwv, hwv, huv, ha]⟩

private theorem graph_eight_connected : (graph 8).Connected :=
  (connected_and_dist (by decide)).1

private def fiber {n : ℕ} (S : Finset (Vertex n)) (c : Fin n) : Finset Cell :=
  (S.filter fun w => w.2 = c).image Prod.fst

@[simp] private theorem mem_fiber {n : ℕ} {S : Finset (Vertex n)} {c : Fin n} {p : Cell} :
    p ∈ fiber S c ↔ (p, c) ∈ S := by
  simp only [fiber, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨q, d⟩, ⟨hs, hdc⟩, hqp⟩
    change d = c at hdc
    change q = p at hqp
    subst d
    subst q
    exact hs
  · exact fun hs => ⟨(p, c), ⟨hs, rfl⟩, rfl⟩

private theorem sum_fiber_cards {n : ℕ} (S : Finset (Vertex n)) :
    (∑ c : Fin n, (fiber S c).card) = S.card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ)
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro c _
  apply card_image_of_injOn
  rintro ⟨p, d⟩ hp ⟨q, e⟩ hq rfl
  have hd := (mem_filter.mp hp).2
  have he := (mem_filter.mp hq).2
  exact Prod.ext rfl (hd.trans he.symm)

/-- The center differs from the point and shares its row or column. -/
private abbrev External (t p : Cell) : Prop :=
  t ≠ p ∧ (t.1 = p.1 ∨ t.2 = p.2)

private def Covers (t : Cell) (P : Finset Cell) : Prop :=
  ∀ p ∈ P, External t p

private theorem two_points_have_center :
    ∀ p q : Cell, ∃ t : Cell, External t p ∧ External t q := by
  decide

private theorem small_projection_has_center {P : Finset Cell} (h : P.card ≤ 2) :
    ∃ t : Cell, Covers t P := by
  by_cases h0 : P.card = 0
  · rw [card_eq_zero.mp h0]
    exact ⟨(0, 0), by simp [Covers]⟩
  by_cases h1 : P.card = 1
  · obtain ⟨p, rfl⟩ := card_eq_one.mp h1
    obtain ⟨t, ht, _⟩ := two_points_have_center p p
    exact ⟨t, by simpa [Covers] using ht⟩
  · obtain ⟨p, q, _, rfl⟩ := card_eq_two.mp (by omega : P.card = 2)
    obtain ⟨t, hp, hq⟩ := two_points_have_center p q
    exact ⟨t, by simpa [Covers, forall_mem_insert] using And.intro hp hq⟩

private def fiveCenters (o : Cell) : Finset Cell :=
  univ.filter fun t => t = o ∨ (t.1 ≠ o.1 ∧ t.2 ≠ o.2)

private theorem five_centers_card : ∀ o : Cell, (fiveCenters o).card = 5 := by
  decide

-- This test covers every ordered triple of grid cells. It includes shared rows,
-- shared columns, and pairs in different rows and columns.
private theorem pair_has_one_of_five_centers :
    ∀ o p q : Cell, (¬ ∃ s : Cell, External s o ∧ External s p ∧ External s q) →
      ∃ t : Cell, t ∈ fiveCenters o ∧ External t p ∧ External t q := by
  decide

/-- A shared external cross center makes the two vertices above it indistinguishable. -/
private theorem no_shared_center {n : ℕ} (hn : 3 ≤ n) {S : Finset (Vertex n)}
    (hS : Resolves (graph n) S) {c d : Fin n} (hcd : c ≠ d) {t : Cell} :
    ¬ (Covers t (fiber S c) ∧ Covers t (fiber S d)) := by
  rintro ⟨hc, hd⟩
  have hnvertices : (t, c) ≠ (t, d) := fun h => hcd (congrArg Prod.snd h)
  obtain ⟨⟨p, k⟩, hw, hsep⟩ := hS (t, c) (t, d) hnvertices
  have hdist := (connected_and_dist hn).2
  rw [hdist, hdist] at hsep
  apply hsep
  have hcross (h : External t p) (i : Fin n) : coordinateDistance (t, i) (p, k) = 2 := by
    have hne : (t, i) ≠ (p, k) := fun e => h.1 (congrArg Prod.fst e)
    have hna : ¬ (graph n).Adj (t, i) (p, k) := fun e =>
      h.2.elim e.1 e.2.1
    simp [coordinateDistance, hne, hna]
  by_cases hkc : k = c
  · subst k
    have h := hc p (mem_fiber.mpr hw)
    rw [hcross h, hcross h]
  by_cases hkd : k = d
  · subst k
    have h := hd p (mem_fiber.mpr hw)
    rw [hcross h, hcross h]
  · have hne (i : Fin n) (hki : k ≠ i) : (t, i) ≠ (p, k) :=
      fun e => hki (congrArg Prod.snd e).symm
    simp [coordinateDistance, hne c hkc, hne d hkd, graph, Ne.symm hkc, Ne.symm hkd]

private theorem three_le_card_union {n : ℕ} (hn : 3 ≤ n) {S : Finset (Vertex n)}
    (hS : Resolves (graph n) S) {c d : Fin n} (hcd : c ≠ d) :
    3 ≤ (fiber S c ∪ fiber S d).card := by
  by_contra! h
  obtain ⟨t, ht⟩ := small_projection_has_center (Nat.le_of_lt_succ h)
  exact no_shared_center hn hS hcd (forall_mem_union.mp ht)

/-- For at least seven fibers, every resolving set has at least two landmarks per fiber
on average. -/
private theorem lower_bound {n : ℕ} (hn : 7 ≤ n) (S : Finset (Vertex n))
    (hS : Resolves (graph n) S) : 2 * n ≤ S.card := by
  classical
  have hn3 : 3 ≤ n := by omega
  let size := fun c => (fiber S c).card
  have hsum : (∑ c : Fin n, size c) = S.card := sum_fiber_cards S
  have hpair {c d : Fin n} (hcd : c ≠ d) : 3 ≤ size c + size d :=
    (three_le_card_union hn3 hS hcd).trans (card_union_le _ _)
  by_contra! hsmall
  have hpositive (c : Fin n) : 1 ≤ size c := by
    by_contra! h
    have hothers : ∀ d ∈ (univ : Finset (Fin n)).erase c, 3 ≤ size d := by
      intro d hd
      have hp := hpair (ne_of_mem_erase hd)
      omega
    have htotal := sum_le_sum hothers
    rw [sum_const, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul] at htotal
    have hsplit := sum_erase_add (univ : Finset (Fin n)) size (mem_univ c)
    omega
  obtain ⟨c, hc⟩ : ∃ c, size c = 1 := by
    by_contra! h
    have htotal := sum_le_sum (s := (univ : Finset (Fin n))) (f := fun _ => 2)
      (g := size) (fun c _ => show 2 ≤ size c by have := hpositive c; have := h c; omega)
    rw [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, hsum] at htotal
    omega
  have hothers : ∀ d ∈ (univ : Finset (Fin n)).erase c, 2 ≤ size d := by
    intro d hd
    have hp := hpair (ne_of_mem_erase hd)
    omega
  have hsplit := sum_erase_add (univ : Finset (Fin n)) size (mem_univ c)
  have hconstant : (∑ _d ∈ (univ : Finset (Fin n)).erase c, (2 : ℕ)) = (n - 1) * 2 := by
    simp [card_erase_of_mem (mem_univ c)]
  have hequal :
      (∑ _d ∈ (univ : Finset (Fin n)).erase c, (2 : ℕ)) =
        ∑ d ∈ (univ : Finset (Fin n)).erase c, size d := by
    apply le_antisymm (sum_le_sum hothers)
    rw [hconstant]
    omega
  have htwo := (sum_eq_sum_iff_of_le hothers).mp hequal
  obtain ⟨o, ho⟩ := card_eq_one.mp hc
  let others : Finset (Fin n) := univ.erase c
  have hcenter (d : Fin n) (hd : d ∈ others) :
      ∃ t ∈ fiveCenters o, Covers t (fiber S d) := by
    obtain ⟨p, q, _, hpq⟩ := card_eq_two.mp ((htwo d hd).symm)
    have hcompatible : ¬ ∃ s : Cell, External s o ∧ External s p ∧ External s q := by
      rintro ⟨s, hs, hp, hq⟩
      apply no_shared_center hn3 hS (Ne.symm (ne_of_mem_erase hd))
      exact ⟨by simpa [ho, Covers] using hs,
        by simpa [hpq, Covers, forall_mem_insert] using And.intro hp hq⟩
    obtain ⟨t, ht, hp, hq⟩ := pair_has_one_of_five_centers o p q hcompatible
    exact ⟨t, ht, by simpa [hpq, Covers, forall_mem_insert] using And.intro hp hq⟩
  let pick (d : Fin n) : Cell := if hd : d ∈ others then (hcenter d hd).choose else o
  have hpick (d : Fin n) (hd : d ∈ others) :
      pick d ∈ fiveCenters o ∧ Covers (pick d) (fiber S d) := by
    simpa only [pick, dite_eq_left hd] using (hcenter d hd).choose_spec
  have hmore : (fiveCenters o).card < others.card := by
    rw [five_centers_card]
    simp only [others, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]
    omega
  obtain ⟨d, hd, e, he, hde, hsame⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (f := pick) hmore (fun d hd => (hpick d hd).1)
  exact no_shared_center hn3 hS hde ⟨(hpick d hd).2, hsame ▸ (hpick e he).2⟩

/-- The entry for each layer is its row and the omitted column, both zero-based. -/
private def rowAndMissing (k : Fin 8) : Fin 3 × Fin 3 :=
  match k.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 0)
  | 3 => (1, 2)
  | 4 => (1, 0)
  | 5 => (2, 2)
  | 6 => (2, 0)
  | _ => (2, 1)

private def row (k : Fin 8) : Fin 3 := (rowAndMissing k).1
private def missing (k : Fin 8) : Fin 3 := (rowAndMissing k).2

private def landmarks : Finset (Vertex 8) :=
  univ.filter fun v => v.1.1 = row v.2 ∧ v.1.2 ≠ missing v.2

private theorem mem_landmarks {v : Vertex 8} :
    v ∈ landmarks ↔ v.1.1 = row v.2 ∧ v.1.2 ≠ missing v.2 := by
  simp [landmarks]

private theorem landmarks_card : landmarks.card = 16 := by
  have hcard (k : Fin 8) : (fiber landmarks k).card = 2 := by
    let embed : Fin 3 ↪ Cell := ⟨fun b => (row k, b), fun _ _ h => congrArg Prod.snd h⟩
    have heq : fiber landmarks k = (univ.erase (missing k)).map embed := by
      ext p
      rcases p with ⟨a, b⟩
      rw [mem_fiber, mem_landmarks, mem_map]
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨b, mem_erase.mpr ⟨hb, mem_univ b⟩, Prod.ext ha.symm rfl⟩
      · rintro ⟨b', hb', e⟩
        exact ⟨(congrArg Prod.fst e).symm, congrArg Prod.snd e ▸ ne_of_mem_erase hb'⟩
    rw [heq, card_map, card_erase_of_mem (mem_univ (missing k))]
    simp
  rw [← sum_fiber_cards landmarks]
  simp [hcard]

-- These checks concern only the eight entries of the table.
private theorem row_has_other_layer :
    ∀ a : Fin 3, ∀ d : Fin 8, ∃ k : Fin 8, row k = a ∧ k ≠ d := by
  decide

private theorem layer_outside_row :
    ∀ a : Fin 3, ∀ c d : Fin 8, ∃ k : Fin 8, row k ≠ a ∧ k ≠ c ∧ k ≠ d := by
  decide

private theorem layer_eq_of_row_and_missing :
    ∀ c d : Fin 8, row c = row d → missing c = missing d → c = d := by
  decide

private theorem dist_to_landmark {v : Vertex 8} (hv : v ∉ landmarks)
    {k : Fin 8} {b : Fin 3} (hb : b ≠ missing k) :
    (graph 8).dist v ((row k, b), k) =
      if v.1.1 ≠ row k ∧ v.1.2 ≠ b ∧ v.2 ≠ k then 1 else 2 := by
  have hne : v ≠ ((row k, b), k) := fun e =>
    hv (e ▸ mem_landmarks.mpr ⟨rfl, hb⟩)
  rw [(connected_and_dist (n := 8) (by decide)).2]
  exact ite_eq_right hne

/-- Both distances in a layer are two precisely for a shared row or layer. -/
private theorem all_two_iff {v : Vertex 8} (hv : v ∉ landmarks) (k : Fin 8) :
    (∀ b : Fin 3, b ≠ missing k → (graph 8).dist v ((row k, b), k) = 2) ↔
      v.1.1 = row k ∨ v.2 = k := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨b, hb, hm⟩ := Fin.exists_ne_and_ne_of_two_lt v.1.2 (missing k) (by decide)
    have hdist := h b hm
    rw [dist_to_landmark hv hm, ite_eq_left ⟨hn.1, Ne.symm hb, hn.2⟩] at hdist
    omega
  · intro h b hb
    rw [dist_to_landmark hv hb]
    rcases h with hr | hl
    · simp [hr]
    · simp [hl]

private theorem landmarks_resolve : Resolves (graph 8) landmarks := by
  intro u v hne
  by_cases hu : u ∈ landmarks
  · exact ⟨u, hu, by
      rw [SimpleGraph.dist_self]
      exact (ne_of_gt (graph_eight_connected.pos_dist_of_ne (Ne.symm hne))).symm⟩
  by_cases hv : v ∈ landmarks
  · exact ⟨v, hv, by
      rw [SimpleGraph.dist_self]
      exact ne_of_gt (graph_eight_connected.pos_dist_of_ne hne)⟩
  by_contra! hprofiles
  have heq (k : Fin 8) (b : Fin 3) (hb : b ≠ missing k) :
      (graph 8).dist u ((row k, b), k) = (graph 8).dist v ((row k, b), k) :=
    hprofiles _ (mem_landmarks.mpr ⟨rfl, hb⟩)
  have hblocks (k : Fin 8) :
      (u.1.1 = row k ∨ u.2 = k) ↔ (v.1.1 = row k ∨ v.2 = k) := by
    rw [← all_two_iff hu k, ← all_two_iff hv k]
    constructor
    · intro h b hb
      rw [← heq k b hb]
      exact h b hb
    · intro h b hb
      rw [heq k b hb]
      exact h b hb
  -- A layer in u's row group other than v's layer identifies their common row.
  obtain ⟨k, hk, hkv⟩ := row_has_other_layer u.1.1 v.2
  have hrow : u.1.1 = v.1.1 := by
    have hvk := (hblocks k).mp (Or.inl hk.symm)
    exact hk.symm.trans (hvk.resolve_right (Ne.symm hkv)).symm
  -- A layer outside that row group and both vertices' layers identifies the column.
  obtain ⟨l, hlrow, hlu, hlv⟩ := layer_outside_row u.1.1 u.2 v.2
  have hcol : u.1.2 = v.1.2 := by
    by_contra hd
    have hur : u.1.1 ≠ row l := Ne.symm hlrow
    have hvr : v.1.1 ≠ row l := hrow ▸ hur
    by_cases hm : u.1.2 = missing l
    · have hb : v.1.2 ≠ missing l := hm ▸ Ne.symm hd
      have h := heq l v.1.2 hb
      rw [dist_to_landmark hu hb, dist_to_landmark hv hb] at h
      simp [hur, hd, Ne.symm hlu] at h
    · have h := heq l u.1.2 hm
      rw [dist_to_landmark hu hm, dist_to_landmark hv hm] at h
      simp [hvr, Ne.symm hd, Ne.symm hlv] at h
  -- Distinct layers would both be in the common row group. The missing columns
  -- within each row group are distinct, which excludes that possibility.
  have hlayers : u.2 = v.2 := by
    by_contra hd
    have hvrow := ((hblocks u.2).mp (Or.inr rfl)).resolve_right (Ne.symm hd)
    have hurow := ((hblocks v.2).mpr (Or.inr rfl)).resolve_right hd
    have hum : u.1.2 = missing u.2 := by
      by_contra hm
      exact hu (mem_landmarks.mpr ⟨hrow.trans hvrow, hm⟩)
    have hvm : v.1.2 = missing v.2 := by
      by_contra hm
      exact hv (mem_landmarks.mpr ⟨hrow.symm.trans hurow, hm⟩)
    exact hd (layer_eq_of_row_and_missing _ _ (hvrow.symm.trans (hrow.symm.trans hurow))
      (hum.symm.trans (hcol.trans hvm)))
  exact hne (Prod.ext (Prod.ext hrow hcol) hlayers)

/-- The exact value in Foster-Greenwood and Uhl's Example 5.2. -/
theorem metric_dimension_eq_sixteen : metricDimension (graph 8) = 16 := by
  have hw : 16 ∈ {k : ℕ | ∃ S : Finset (Vertex 8), S.card = k ∧ Resolves (graph 8) S} :=
    ⟨landmarks, landmarks_card, landmarks_resolve⟩
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) hw)
  apply le_csInf ⟨16, hw⟩
  rintro k ⟨S, rfl, hS⟩
  exact lower_bound (n := 8) (by decide) S hS

end D5.S3.Combinatorics.Graph.Distances.K338MetricDimension
