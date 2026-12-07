/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph]
   utility: none
   digest: Counts induced edges from the cyclic membership word. -/

import D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry
import D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate

/-! # Induced edge counts in the fourth power of a cycle -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry

open Finset
open D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation (graphPower)
open CycleCubeIsoperimetry (V cube instCubeAdj dist_eq_min)
open CycleSquareIsoperimetry (IsInterval b b_pos interval_iff_b_eq_one stepEdges count count_add
  edgeEmbedding)
open CycleFourthCertificate (cyclicCharge cyclic_not_charge_le_ten)
open scoped Fin.NatCast

variable {m : ℕ}

private noncomputable abbrev power (m r : ℕ) :=
  graphPower (SimpleGraph.cycleGraph (m + 8)) r

private theorem adj_iff (r : ℕ) (x y : V m) :
    (power m r).Adj x y ↔ x ≠ y ∧ min (y - x).val (x - y).val ≤ r := by
  let C := SimpleGraph.cycleGraph (m + 8)
  change (x ≠ y ∧ C.edist x y ≤ (r : ℕ∞)) ↔ _
  have hf : C.edist x y ≠ ⊤ :=
    SimpleGraph.edist_ne_top_iff_reachable.mpr (SimpleGraph.preconnected_cycleGraph x y)
  rw [← ENat.natCast_toNat_eq_self.mpr hf]
  change (x ≠ y ∧ (C.dist x y : ℕ∞) ≤ (r : ℕ∞)) ↔ _
  rw [Nat.cast_le, dist_eq_min]

attribute [local instance] instCubeAdj

private noncomputable instance : DecidableRel (power m 4).Adj :=
  fun x y => decidable_of_iff _ (adj_iff 4 x y).symm

/-- The number of undirected edges induced by a vertex set in the fourth power. -/
noncomputable def edgeCount (U : Finset (V m)) : ℕ :=
  (((power m 4).induce (U : Set (V m))).edgeFinset).card

private theorem offset_iff (x y : V m) (d : ℕ) (hd : d < m + 8) :
    (y - x).val = d ↔ x + (d : V m) = y := by
  have he : (x + (d : V m) = y) ↔ y - x = (d : V m) := by
    constructor
    · intro h
      rw [← h, add_sub_cancel_left]
    · intro h
      rw [← h]
      abel
  rw [he, Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt hd]

private theorem four_ne_zero : (4 : V m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 4 % (m + 8) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem distance_four_iff (hm : 0 < m) (x y : V m) :
    min (y - x).val (x - y).val = 4 ↔ x + 4 = y ∨ y + 4 = x := by
  constructor
  · intro h
    rcases min_choice (y - x).val (x - y).val with hc | hc
    · exact Or.inl ((offset_iff x y 4 (by omega)).mp (hc.symm.trans h))
    · exact Or.inr ((offset_iff y x 4 (by omega)).mp (hc.symm.trans h))
  · have forward (a z : V m) (h : a + 4 = z) :
        min (z - a).val (a - z).val = 4 := by
      have hf := (offset_iff a z 4 (by omega)).mpr h
      have hb : (a - z).val = m + 4 := by
        rw [← h, show a - (a + 4) = -(4 : V m) by abel, Fin.val_neg]
        change (if (4 : V m) = 0 then 0 else m + 8 - (4 : V m).val) = m + 4
        rw [ite_eq_right four_ne_zero]
        change m + 8 - 4 % (m + 8) = m + 4
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hf, hb, min_eq_left (by omega)]
    rintro (h | h)
    · exact forward x y h
    · rw [min_comm]
      exact forward y x h

private theorem double_four_ne_zero (hm : 0 < m) : (4 : V m) + 4 ≠ 0 := by
  change ((4 : ℕ) : V m) + ((4 : ℕ) : V m) ≠ 0
  rw [← Nat.cast_add]
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 4 + 4 < m + 8)] at hv
  omega

private theorem edgeCount_eq_cube_add (hm : 0 < m) (U : Finset (V m)) :
    edgeCount U = CycleCubeIsoperimetry.edgeCount U + stepEdges U 4 := by
  let F := {e ∈ (power m 4).edgeFinset | e.toFinset ⊆ U}
  let e₄ := edgeEmbedding (4 : V m) (double_four_ne_zero hm)
  have hc : F.filter (· ∈ (cube m).edgeFinset) =
      {e ∈ (cube m).edgeFinset | e.toFinset ⊆ U} := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [F, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        show cube m = power m 3 by rfl, adj_iff]
      exact ⟨fun ⟨⟨_, hU⟩, h₃⟩ => ⟨h₃, hU⟩,
        fun ⟨h₃, hU⟩ => ⟨⟨⟨h₃.1, h₃.2.trans (by decide)⟩, hU⟩, h₃⟩⟩
  have hd : F.filter (· ∉ (cube m).edgeFinset) =
      (univ.filter (fun x => x ∈ U ∧ x + 4 ∈ U)).map e₄ := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [F, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        show cube m = power m 3 by rfl, adj_iff, Sym2.toFinset_mk_eq, insert_subset_iff,
        singleton_subset_iff, mem_map, mem_univ, true_and]
      have hstep : ((x ≠ y ∧ min (y - x).val (x - y).val ≤ 4) ∧ x ∈ U ∧ y ∈ U) ∧
          ¬ (x ≠ y ∧ min (y - x).val (x - y).val ≤ 3) ↔
          (x + 4 = y ∨ y + 4 = x) ∧ x ∈ U ∧ y ∈ U := by
        rw [← distance_four_iff hm]
        have hne : min (y - x).val (x - y).val = 4 → x ≠ y := by
          rintro hh rfl
          simp at hh
        constructor
        · rintro ⟨⟨⟨hne, hle⟩, hx, hy⟩, hnot⟩
          have hnle : ¬ min (y - x).val (x - y).val ≤ 3 := fun h => hnot ⟨hne, h⟩
          exact ⟨by omega, hx, hy⟩
        · rintro ⟨h, hx, hy⟩
          exact ⟨⟨⟨hne h, h.le⟩, hx, hy⟩, fun h' => by omega⟩
      rw [hstep]
      change _ ↔ ∃ z, (z ∈ U ∧ z + 4 ∈ U) ∧ s(z, z + 4) = s(x, y)
      constructor
      · rintro ⟨h | h, hx, hy⟩
        · exact ⟨x, ⟨hx, h ▸ hy⟩, by rw [h]⟩
        · exact ⟨y, ⟨hy, h ▸ hx⟩, by rw [h, Sym2.eq_swap]⟩
      · rintro ⟨z, ⟨hz, hd⟩, he⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl rfl, hz, hd⟩
        · exact ⟨Or.inr rfl, hd, hz⟩
  have hsum := card_filter_add_card_filter_not (s := F) (fun e => e ∈ (cube m).edgeFinset)
  rw [hc, hd, card_map] at hsum
  unfold edgeCount CycleCubeIsoperimetry.edgeCount
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset,
    ← SimpleGraph.card_filter_edgeFinset_toFinset_subset]
  exact hsum.symm

private def color (U : Finset (V m)) (i : V m) : Bool :=
  decide (i ∈ U)

private def missed (U : Finset (V m)) (d : V m) : ℕ :=
  count (fun i => i ∈ U ∧ i - d ∉ U)

private theorem step_add_missed (U : Finset (V m)) (d : V m) :
    stepEdges U d + missed U d = U.card := by
  have he : stepEdges U d = count (fun i => i ∈ U ∧ i - d ∈ U) := by
    unfold stepEdges
    rw [← count_add (fun i => i ∈ U ∧ i - d ∈ U) d]
    simp only [add_sub_cancel_right, and_comm]
  rw [he]
  simp only [missed, count, ← filter_filter, card_filter_add_card_filter_not, filter_univ_mem]

private theorem sum_indicator (P : V m → Prop) [DecidablePred P] :
    (∑ i : V m, (decide (P i)).toNat) = count P := by
  rw [count, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

private theorem charge_eq_missed (U : Finset (V m)) :
    (∑ i : V m, cyclicCharge (color U) i) =
      missed U 1 + missed U 2 + missed U 3 + missed U 4 := by
  simp only [cyclicCharge, color, ← decide_not, ← Bool.decide_and, sum_add_distrib,
    sum_indicator, missed]

/-- Induced edges and missed backward steps partition the four candidates
at every vertex in the set. -/
private theorem edgeCount_add_charge (hm : 0 < m) (U : Finset (V m)) :
    edgeCount U + (∑ i : V m, cyclicCharge (fun j => decide (j ∈ U)) i) = 4 * U.card := by
  change edgeCount U + (∑ i : V m, cyclicCharge (color U) i) = _
  rw [edgeCount_eq_cube_add hm, CycleCubeIsoperimetry.edgeCount_eq_forward_counts,
    charge_eq_missed]
  have h₁ := step_add_missed U 1
  have h₂ := step_add_missed U 2
  have h₃ := step_add_missed U 3
  have h₄ := step_add_missed U 4
  omega

/-- In the interior size range on at least eleven vertices, a noninterval
misses at least eleven of the four backward candidates per selected vertex in total. -/
private theorem noninterval_strict (U : Finset (V m)) (hlen : 11 ≤ m + 8)
    (hones : 5 ≤ U.card) (hzeros : 5 ≤ Uᶜ.card) (hnot : ¬ IsInterval U) :
    edgeCount U < 4 * U.card - 10 := by
  have hones' : (∑ i : V m, (color U i).toNat) = U.card := by
    simp only [color, sum_indicator, count, filter_univ_mem]
  have hzeros' : (∑ i : V m, (!color U i).toNat) = Uᶜ.card := by
    simp only [color, ← decide_not, sum_indicator, count, ← mem_compl, filter_univ_mem]
  have hrises : (∑ i : V m, (color U i && !color U (i - 1)).toNat) = b U := by
    simp only [color, ← decide_not, ← Bool.decide_and, sum_indicator]
    rw [← count_add (fun i => i ∈ U ∧ i - 1 ∉ U) 1]
    simp only [add_sub_cancel_right, and_comm]
    rfl
  have hproper : U.card < m + 8 := by
    have htotal : U.card + Uᶜ.card = m + 8 := by simp
    omega
  have hnonempty : U.Nonempty := card_pos.mp (by omega)
  have hpositive := b_pos U hnonempty (card_pos.mp (by omega))
  have hne : b U ≠ 1 := fun he => hnot ((interval_iff_b_eq_one U (by omega) hproper).mpr he)
  have hcharge := cyclic_not_charge_le_ten (n := m + 7) (color U) hlen (by rwa [hzeros']) (by rwa [hones'])
    (by rw [hrises]; omega)
  have hbalance := edgeCount_add_charge (by omega) U
  change edgeCount U + (∑ i : V m, cyclicCharge (color U) i) = _ at hbalance
  have hdeficit : 11 ≤ 4 * U.card - edgeCount U := by
    rw [← hbalance, Nat.add_sub_cancel_left]
    exact Nat.lt_of_not_ge hcharge
  omega

private theorem interval_step_four (U : Finset (V m)) (hk : 5 ≤ U.card)
    (hK : U.card ≤ m + 8 - 5) (hI : IsInterval U) :
    stepEdges U 4 = U.card - 4 := by
  obtain ⟨a, ha⟩ := hI
  unfold stepEdges
  rw [← count_add (fun x => x ∈ U ∧ x + 4 ∈ U) a]
  have hp (x : V m) : (x + a ∈ U ∧ x + a + 4 ∈ U) ↔
      x.val < U.card - 4 := by
    rw [add_comm x a, add_assoc, ha, ha]
    constructor
    · rintro ⟨hx, hstep⟩
      have hnowrap : x.val + (4 : V m).val < m + 8 := by
        change x.val + 4 < m + 8
        omega
      rw [Fin.val_add_eq_of_add_lt hnowrap] at hstep
      change x.val + 4 < U.card at hstep
      omega
    · intro hx
      have hnowrap : x.val + (4 : V m).val < m + 8 := by
        change x.val + 4 < m + 8
        omega
      refine ⟨by omega, ?_⟩
      rw [Fin.val_add_eq_of_add_lt hnowrap]
      change x.val + 4 < U.card
      omega
  let endpoint : V m := ⟨U.card - 4, by omega⟩
  have hf : univ.filter (fun x => x + a ∈ U ∧ x + a + 4 ∈ U) = Iio endpoint := by
    ext x
    simp only [mem_filter, mem_univ, true_and, hp, mem_Iio]
    rfl
  unfold count
  rw [hf, Fin.card_Iio]

private theorem interval_attains (hm : 0 < m) (U : Finset (V m))
    (hk : 5 ≤ U.card) (hK : U.card ≤ m + 8 - 5) (hI : IsInterval U) :
    edgeCount U = 4 * U.card - 10 := by
  have hc := (CycleCubeIsoperimetry.classification U (by omega) (by omega)).2.mpr
    (Or.inl ⟨hm, hI⟩)
  rw [edgeCount_eq_cube_add hm, hc, interval_step_four U hk hK hI]
  omega

/-- At length ten, the set meets each pair of vertices at distance five once. -/
def IsAntipodalTransversal (U : Finset (V m)) : Prop :=
  m = 2 ∧ ∀ x, x ∈ U ↔ x + 5 ∉ U

private theorem ten_adj (x y : V 2) :
    (power 2 4).Adj x y ↔ x ≠ y ∧ x + 5 ≠ y := by
  rw [adj_iff]
  revert x y
  decide

private theorem ten_transversal (U : Finset (V 2)) (hk : U.card = 5) :
    (∀ x ∈ U, x + 5 ∉ U) ↔ IsAntipodalTransversal U := by
  constructor
  · intro h
    let shift : V 2 ↪ V 2 := ⟨fun x => x + 5, fun _ _ he => add_right_cancel he⟩
    have hmap : U.map shift = Uᶜ := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact mem_compl.mpr (h y hy)
      · rw [card_map, card_compl, Fintype.card_fin, hk]
    refine ⟨rfl, fun x => ⟨h x, ?_⟩⟩
    intro hx
    have hz : x + 5 ∈ Uᶜ := mem_compl.mpr hx
    rw [← hmap] at hz
    obtain ⟨y, hy, he⟩ := mem_map.mp hz
    exact (add_right_cancel (show y + 5 = x + 5 from he)) ▸ hy
  · exact fun h x => (h.2 x).mp

private theorem ten_equality (U : Finset (V 2)) (hk : U.card = 5) :
    edgeCount U ≤ 10 ∧ (edgeCount U = 10 ↔ IsAntipodalTransversal U) := by
  let G := (power 2 4).induce (U : Set (V 2))
  let K : SimpleGraph (U : Set (V 2)) := ⊤
  have hK : K.edgeFinset.card = 10 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    have hc : Fintype.card (U : Set (V 2)) = U.card := Fintype.card_coe U
    rw [hc, hk]
    decide
  have hG : G.edgeFinset.card = edgeCount U := rfl
  have hle : G.edgeFinset ⊆ K.edgeFinset := SimpleGraph.edgeFinset_mono le_top
  have hbound := card_le_card hle
  rw [hG, hK] at hbound
  refine ⟨hbound, ?_⟩
  have hcomplete : edgeCount U = 10 ↔ G = K := by
    rw [← hG, ← hK, ← SimpleGraph.edgeFinset_inj]
    exact ⟨fun h => eq_of_subset_of_card_le hle h.ge, congrArg Finset.card⟩
  rw [hcomplete, ← ten_transversal U hk]
  constructor
  · intro h x hx hpair
    let a : (U : Set (V 2)) := ⟨x, hx⟩
    let z : (U : Set (V 2)) := ⟨x + 5, hpair⟩
    have hne : a ≠ z := fun he => (by decide : (5 : V 2) ≠ 0)
      (add_left_cancel (by simpa only [add_zero] using (congrArg Subtype.val he).symm))
    have hadj : G.Adj a z := h.symm ▸ (SimpleGraph.top_adj a z).mpr hne
    exact ((ten_adj x (x + 5)).mp hadj).2 rfl
  · intro h
    ext a z
    change (power 2 4).Adj a.val z.val ↔ K.Adj a z
    rw [ten_adj, SimpleGraph.top_adj]
    constructor
    · exact fun h' he => h'.1 (congrArg Subtype.val he)
    · intro hne
      refine ⟨fun he => hne (Subtype.ext he), ?_⟩
      intro he
      exact h a.val a.property (he ▸ z.property)

/-- The interior induced-edge bound and equality cases in the fourth power
of the cycle on `m + 8` vertices. The size hypotheses imply `m + 8 ≥ 10`. -/
theorem classification (U : Finset (Fin (m + 8))) (hk : 5 ≤ U.card)
    (hK : U.card ≤ m + 8 - 5) :
    edgeCount U ≤ 4 * U.card - 10 ∧
      (edgeCount U = 4 * U.card - 10 ↔
        (11 ≤ m + 8 ∧ IsInterval U) ∨ IsAntipodalTransversal U) := by
  by_cases hm : m = 2
  · subst m
    have hfive : U.card = 5 := by omega
    simpa [hfive] using ten_equality U hfive
  · have hn : 11 ≤ m + 8 := by omega
    have hc : 5 ≤ Uᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      omega
    by_cases hi : IsInterval U
    · have he := interval_attains (by omega) U hk hK hi
      exact ⟨he.le, fun _ => Or.inl ⟨hn, hi⟩, fun _ => he⟩
    · have hstrict := noninterval_strict U hn hk hc hi
      exact ⟨hstrict.le, fun he => (hstrict.ne he).elim,
        fun h => (h.elim (fun h => hi h.2) (fun h => hm h.1)).elim⟩

/-- An interval attains the bound at each admissible size. -/
theorem attains_bound (m k : ℕ) (hk : 5 ≤ k) (hK : k ≤ m + 8 - 5) :
    ∃ U : Finset (Fin (m + 8)), U.card = k ∧ edgeCount U = 4 * k - 10 := by
  let endpoint : V m := ⟨k, by omega⟩
  let U := Finset.Iio endpoint
  have hcard : U.card = k := Fin.card_Iio endpoint
  have hi : IsInterval U := by
    use 0
    intro i
    rw [zero_add, hcard]
    exact mem_Iio
  have he := interval_attains (by omega) U (hcard ▸ hk) (hcard ▸ hK) hi
  exact ⟨U, hcard, by rwa [hcard] at he⟩

end D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry
