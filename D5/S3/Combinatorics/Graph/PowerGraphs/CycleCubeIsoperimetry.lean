/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph]
   utility: none
   digest: Classifies the largest induced edge counts in the cube of a cycle. -/

import D5.S3.Combinatorics.Graph.PowerGraphs.CycleSquareIsoperimetry

/-! # Extremal induced subgraphs in the cube of a cycle -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry

open Finset
open D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation (graphPower)
open CycleSquareIsoperimetry (IsInterval count count_add stepEdges edgeEmbedding b p₀ p₁ isolated₁
  edge₁_count edge₂_count b_eq_p₁_add_isolated forward_closed b_pos p₁_zero_iff
  interval_iff_b_eq_one)
open scoped Fin.NatCast


abbrev V (m : ℕ) := Fin (m + 8)
variable {m : ℕ}

/-- The distance is the smaller of the two oriented offsets around the cycle. -/
theorem dist_eq_min (x y : V m) :
    (SimpleGraph.cycleGraph (m + 8)).dist x y = min (y - x).val (x - y).val := by
  rw [show (SimpleGraph.cycleGraph (m + 8)).dist x y =
    WellCoveredPowerCliqueProduct.cycleMetric (m + 8) x y from
    MatchingCliqueCycle.cycle_distance (m + 5) x y]
  unfold WellCoveredPowerCliqueProduct.cycleMetric Nat.dist
  rcases lt_trichotomy x y with h | h | h
  · have hv : x.val < y.val := h
    have hy := y.isLt
    rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    omega
  · subst y
    simp
  · have hv : y.val < x.val := h
    have hx := x.isLt
    rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h, min_comm]
    omega

noncomputable abbrev cube (m : ℕ) := graphPower (SimpleGraph.cycleGraph (m + 8)) 3

private theorem adj_iff_dist (x y : V m) :
    (cube m).Adj x y ↔ x ≠ y ∧ min (y - x).val (x - y).val ≤ 3 := by
  let C := SimpleGraph.cycleGraph (m + 8)
  change (x ≠ y ∧ C.edist x y ≤ (3 : ℕ∞)) ↔ _
  have hfinite : C.edist x y ≠ ⊤ :=
    SimpleGraph.edist_ne_top_iff_reachable.mpr (SimpleGraph.preconnected_cycleGraph x y)
  rw [← ENat.natCast_toNat_eq_self.mpr hfinite]
  change (x ≠ y ∧ (C.dist x y : ℕ∞) ≤ (↑(3 : ℕ) : ℕ∞)) ↔ _
  rw [Nat.cast_le, dist_eq_min]

private theorem adj_iff_steps (x y : V m) :
    (cube m).Adj x y ↔
      (x + 1 = y ∨ x + 2 = y ∨ x + 3 = y) ∨
      (y + 1 = x ∨ y + 2 = x ∨ y + 3 = x) := by
  have step (a z : V m) :
      a ≠ z ∧ (z - a).val ≤ 3 ↔ a + 1 = z ∨ a + 2 = z ∨ a + 3 = z := by
    have off (d : ℕ) (hd : d ≤ 3) : (z - a).val = d ↔ a + (d : V m) = z := by
      have he : (a + (d : V m) = z) ↔ z - a = (d : V m) := by
        constructor
        · intro h
          rw [← h, add_sub_cancel_left]
        · intro h
          rw [← h]
          abel
      rw [he, Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : d < m + 8)]
    have hz : (z - a).val = 0 ↔ a = z := by
      rw [← Fin.val_zero (n := m + 8), ← Fin.ext_iff, sub_eq_zero, eq_comm]
    change (¬ a = z ∧ _) ↔ a + ((1 : ℕ) : V m) = z ∨ a + ((2 : ℕ) : V m) = z ∨
      a + ((3 : ℕ) : V m) = z
    rw [← off 1 (by decide), ← off 2 (by decide), ← off 3 (by decide), ← hz]
    omega
  rw [adj_iff_dist, min_le_iff, ← step, ← step]
  exact ⟨fun ⟨h, h'⟩ => h'.elim (fun h₁ => Or.inl ⟨h, h₁⟩)
    (fun h₂ => Or.inr ⟨h.symm, h₂⟩),
    fun h => h.elim (fun ⟨h₁, h₂⟩ => ⟨h₁, Or.inl h₂⟩)
    (fun ⟨h₁, h₂⟩ => ⟨h₁.symm, Or.inr h₂⟩)⟩

@[instance_reducible] def instCubeAdj : DecidableRel (cube m).Adj :=
  fun x y => decidable_of_iff _ (adj_iff_steps x y).symm

attribute [local instance] instCubeAdj

/-- The number of undirected edges induced by a vertex set in the third power. -/
noncomputable def edgeCount (U : Finset (Fin (m + 8))) : ℕ :=
  (((cube m).induce (U : Set (Fin (m + 8)))).edgeFinset).card

private theorem step_add_ne_zero {d e : ℕ} (hd : 0 < d) (he : d + e ≤ 6) :
    (d : V m) + (e : V m) ≠ 0 := by
  rw [← Nat.cast_add]
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : d + e < m + 8), Fin.val_zero] at hv
  omega

private def edgeStarts (U : Finset (V m)) (d : ℕ) (hd : 0 < d) (hD : d ≤ 3) :
    Finset (Sym2 (V m)) :=
  (univ.filter (fun x => x ∈ U ∧ x + (d : V m) ∈ U)).map
    (edgeEmbedding (d : V m) (step_add_ne_zero hd (by omega)))

private theorem mem_edgeStarts (U : Finset (V m)) (d : ℕ) (hd : 0 < d) (hD : d ≤ 3)
    (z : Sym2 (V m)) :
    z ∈ edgeStarts U d hd hD ↔
      ∃ x, (x ∈ U ∧ x + (d : V m) ∈ U) ∧ s(x, x + (d : V m)) = z := by
  simp only [edgeStarts, mem_map, mem_filter, mem_univ, true_and]
  rfl

private theorem edgeStarts_disjoint (U : Finset (V m)) {d e : ℕ}
    (hd : 0 < d) (hD : d ≤ 3) (he : 0 < e) (hE : e ≤ 3) (hne : d ≠ e) :
    Disjoint (edgeStarts U d hd hD) (edgeStarts U e he hE) := by
  apply Finset.disjoint_left.mpr
  intro z hz hw
  obtain ⟨x, _, rfl⟩ := (mem_edgeStarts U d hd hD z).mp hz
  obtain ⟨y, _, hy⟩ := (mem_edgeStarts U e he hE _).mp hw
  rcases Sym2.eq_iff.mp hy with ⟨rfl, h⟩ | ⟨hxy, hyx⟩
  · apply hne
    have hv := congrArg Fin.val (add_left_cancel h).symm
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : d < m + 8),
      Nat.mod_eq_of_lt (by omega : e < m + 8)] at hv
    exact hv
  · apply step_add_ne_zero (m := m) hd (by omega : d + e ≤ 6)
    apply add_left_cancel (a := x)
    rw [← add_assoc, ← hxy, hyx, add_zero]

/-- The three forward offsets count every induced edge in the cube once. -/
theorem edgeCount_eq_forward_counts (U : Finset (V m)) :
    edgeCount U = stepEdges U 1 + stepEdges U 2 + stepEdges U 3 := by
  let S₁ := edgeStarts U 1 (by decide) (by decide)
  let S₂ := edgeStarts U 2 (by decide) (by decide)
  let S₃ := edgeStarts U 3 (by decide) (by decide)
  have he : {e ∈ (cube m).edgeFinset | e.toFinset ⊆ U} = (S₁ ∪ S₂) ∪ S₃ := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_union,
        S₁, S₂, S₃, mem_edgeStarts, adj_iff_steps, Sym2.toFinset_mk_eq, insert_subset_iff,
        singleton_subset_iff, show ((1 : ℕ) : V m) = 1 by rfl,
        show ((2 : ℕ) : V m) = 2 by rfl, show ((3 : ℕ) : V m) = 3 by rfl]
      constructor
      · rintro ⟨(h | h | h) | (h | h | h), hx, hy⟩
        · exact Or.inl (Or.inl ⟨x, ⟨hx, h ▸ hy⟩, by rw [h]⟩)
        · exact Or.inl (Or.inr ⟨x, ⟨hx, h ▸ hy⟩, by rw [h]⟩)
        · exact Or.inr ⟨x, ⟨hx, h ▸ hy⟩, by rw [h]⟩
        · exact Or.inl (Or.inl ⟨y, ⟨hy, h ▸ hx⟩, by rw [h, Sym2.eq_swap]⟩)
        · exact Or.inl (Or.inr ⟨y, ⟨hy, h ▸ hx⟩, by rw [h, Sym2.eq_swap]⟩)
        · exact Or.inr ⟨y, ⟨hy, h ▸ hx⟩, by rw [h, Sym2.eq_swap]⟩
      · rintro ((⟨z, ⟨hz, hd⟩, he⟩ | ⟨z, ⟨hz, hd⟩, he⟩) | ⟨z, ⟨hz, hd⟩, he⟩)
        all_goals
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals simp [hz, hd]
  have h₁₂ : Disjoint S₁ S₂ :=
    edgeStarts_disjoint U (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₁₂₃ : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [disjoint_union_left]
    exact ⟨edgeStarts_disjoint U (by decide) (by decide) (by decide) (by decide) (by decide),
      edgeStarts_disjoint U (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  unfold edgeCount
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset, he,
    card_union_of_disjoint h₁₂₃, card_union_of_disjoint h₁₂]
  simp only [S₁, S₂, S₃, edgeStarts, card_map, stepEdges, count]
  rfl

private def digit (U : Finset (V m)) (x : V m) (a : Bool) : Prop :=
  decide (x ∈ U) = a

private instance (U : Finset (V m)) (x : V m) (a : Bool) : Decidable (digit U x a) :=
  inferInstanceAs (Decidable (decide (x ∈ U) = a))

@[simp] private theorem digit_true (U : Finset (V m)) (x : V m) :
    digit U x true ↔ x ∈ U := by simp [digit]

@[simp] private theorem digit_false (U : Finset (V m)) (x : V m) :
    digit U x false ↔ x ∉ U := by simp [digit]

private theorem append_bit (P : V m → Prop) [DecidablePred P] (U : Finset (V m)) (i : V m) :
    count (fun x => P x ∧ digit U (x + i) false) +
      count (fun x => P x ∧ digit U (x + i) true) = count P := by
  change count (fun x => P x ∧ x + i ∉ U) + count (fun x => P x ∧ x + i ∈ U) = count P
  rw [add_comm]
  simp only [count, ← filter_filter, card_filter_add_card_filter_not]

private def N₂ (U : Finset (V m)) (a c : Bool) : ℕ :=
  count (fun x => digit U x a ∧ digit U (x + 1) c)

private def N₃ (U : Finset (V m)) (a c d : Bool) : ℕ :=
  count (fun x => digit U x a ∧ digit U (x + 1) c ∧ digit U (x + 2) d)

private def N₄ (U : Finset (V m)) (a c d e : Bool) : ℕ :=
  count (fun x => digit U x a ∧ digit U (x + 1) c ∧ digit U (x + 2) d ∧ digit U (x + 3) e)

private theorem N₃_append (U : Finset (V m)) (a c : Bool) :
    N₃ U a c false + N₃ U a c true = N₂ U a c := by
  unfold N₃ N₂
  rw [← append_bit (fun x => digit U x a ∧ digit U (x + 1) c) U 2]
  congr 1 <;> (apply congrArg Finset.card; apply filter_congr; intro x _; tauto)

private theorem N₃_prepend (U : Finset (V m)) (c d : Bool) :
    N₃ U false c d + N₃ U true c d = N₂ U c d := by
  unfold N₃ N₂
  rw [← count_add (fun x => digit U x c ∧ digit U (x + 1) d) 1]
  simp only [add_assoc, show (1 : V m) + 1 = 2 by rfl]
  rw [← append_bit (fun x => digit U (x + 1) c ∧ digit U (x + 2) d) U 0]
  congr 1 <;> (apply congrArg Finset.card; apply filter_congr; intro x _; simp only [add_zero]; tauto)

private theorem N₄_append (U : Finset (V m)) (a c d : Bool) :
    N₄ U a c d false + N₄ U a c d true = N₃ U a c d := by
  unfold N₄ N₃
  rw [← append_bit (fun x => digit U x a ∧ digit U (x + 1) c ∧ digit U (x + 2) d) U 3]
  congr 1 <;> (apply congrArg Finset.card; apply filter_congr; intro x _; tauto)

private theorem N₄_prepend (U : Finset (V m)) (c d e : Bool) :
    N₄ U false c d e + N₄ U true c d e = N₃ U c d e := by
  unfold N₄ N₃
  rw [← count_add (fun x => digit U x c ∧ digit U (x + 1) d ∧ digit U (x + 2) e) 1]
  simp only [add_assoc, show (1 : V m) + 1 = 2 by rfl, show (1 : V m) + 2 = 3 by rfl]
  rw [← append_bit (fun x => digit U (x + 1) c ∧ digit U (x + 2) d ∧
      digit U (x + 3) e) U 0]
  congr 1 <;> (apply congrArg Finset.card; apply filter_congr; intro x _
               simp only [add_zero]
               tauto)

private theorem N₂_rise (U : Finset (V m)) : N₂ U false true = b U := by
  change count _ = count _
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  simp

private theorem N₃_left (U : Finset (V m)) : N₃ U false false true = p₀ U := by
  unfold N₃ p₀ count
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  simp

private theorem N₃_right (U : Finset (V m)) : N₃ U false true true = p₁ U := by
  unfold N₃ p₁ count
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  simp

private theorem N₃_110 (U : Finset (V m)) : N₃ U true true false = p₁ U := by
  have h₁ := N₃_prepend U true true
  have h₂ := N₃_append U true true
  rw [N₃_right] at h₁
  omega

private theorem N₃_100 (U : Finset (V m)) : N₃ U true false false = p₀ U := by
  have h₁ := N₃_prepend U false false
  have h₂ := N₃_append U false false
  rw [N₃_left] at h₂
  omega

private theorem edge₃_count (U : Finset (V m)) :
    stepEdges U 3 +
      (N₄ U false false false true + N₄ U false false true true +
        N₄ U false true false true + N₄ U false true true true) = U.card := by
  let P : V m → Prop := fun x => x + 3 ∈ U
  have hs : stepEdges U 3 + count (fun x => P x ∧ x ∉ U) = U.card := by
    have hsplit := card_filter_add_card_filter_not (s := univ.filter P) (fun x => x ∈ U)
    have htotal : count P = U.card := by
      rw [show count P = count (fun x => x ∈ U) from count_add (fun x => x ∈ U) 3]
      simp [count]
    rw [← htotal]
    unfold stepEdges count
    have hfirst : univ.filter (fun x => x ∈ U ∧ P x) =
        (univ.filter P).filter (fun x => x ∈ U) := by
      rw [filter_filter]
      exact filter_congr (fun _ _ => and_comm)
    rwa [hfirst, ← filter_filter]
  let Q : V m → Prop := fun x => P x ∧ x ∉ U
  have h₁ := append_bit Q U 1
  have h₂ := append_bit (fun x => Q x ∧ digit U (x + 1) false) U 2
  have h₃ := append_bit (fun x => Q x ∧ digit U (x + 1) true) U 2
  have h (a c : Bool) : count (fun x => (Q x ∧ digit U (x + 1) a) ∧ digit U (x + 2) c) =
      N₄ U false a c true := by
    unfold N₄
    apply congrArg Finset.card
    apply filter_congr
    intro x _
    simp only [Q, P, digit_false, digit_true]
    tauto
  rw [h, h] at h₂ h₃
  calc
    _ = stepEdges U 3 + ((N₄ U false false false true + N₄ U false false true true) +
        (N₄ U false true false true + N₄ U false true true true)) := by ac_rfl
    _ = stepEdges U 3 + (count (fun x => Q x ∧ digit U (x + 1) false) +
        count (fun x => Q x ∧ digit U (x + 1) true)) := by rw [h₂, h₃]
    _ = stepEdges U 3 + count Q := congrArg (stepEdges U 3 + ·) h₁
    _ = U.card := hs

private def T (U : Finset (V m)) : ℕ := N₄ U false false false true + N₄ U false true true true

private def L (U : Finset (V m)) : ℕ := N₄ U false false true true + N₄ U true true false false

/-- The deficit is twice the number of rises, plus the counts of runs of length at
least three and boundaries with two adjacent runs of length at least two. -/
private theorem edge_deficit (U : Finset (V m)) :
    edgeCount U + (2 * b U + T U + L U) = 3 * U.card := by
  rw [edgeCount_eq_forward_counts]
  have h₁ := edge₁_count U
  have h₂ := edge₂_count U
  have h₃ := edge₃_count U
  have h₄ := N₃_append U false true
  have h₅ := N₄_prepend U false true false
  have h₆ := N₄_append U false false true
  have h₇ := N₄_prepend U true false true
  have h₈ := N₄_append U true false true
  have h₉ := N₄_prepend U false true true
  have h₁₀ := N₄_append U true true false
  rw [N₃_right, N₂_rise] at h₄
  rw [N₃_left] at h₆
  rw [N₃_right] at h₉
  rw [N₃_110] at h₁₀
  unfold T L
  omega

@[simp] private theorem digit_compl (U : Finset (V m)) (x : V m) (a : Bool) :
    digit Uᶜ x a ↔ digit U x (!a) := by
  cases a <;> simp

private theorem N₃_compl (U : Finset (V m)) (a c d : Bool) :
    N₃ Uᶜ a c d = N₃ U (!a) (!c) (!d) := by
  unfold N₃ count
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  simp only [digit_compl]

private theorem N₄_compl (U : Finset (V m)) (a c d e : Bool) :
    N₄ Uᶜ a c d e = N₄ U (!a) (!c) (!d) (!e) := by
  unfold N₄ count
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  simp only [digit_compl]

private theorem b_compl (U : Finset (V m)) : b Uᶜ = b U := by
  have hs : stepEdges U 1 + count (fun x => x ∈ U ∧ x + 1 ∉ U) = U.card := by
    unfold stepEdges count
    rw [← filter_filter, ← filter_filter, filter_mem_eq_inter, univ_inter]
    exact card_filter_add_card_filter_not (fun x => x + 1 ∈ U)
  have ht := edge₁_count U
  have hb : b Uᶜ = count (fun x => x ∈ U ∧ x + 1 ∉ U) := by
    apply congrArg Finset.card
    apply filter_congr
    intro x _
    simp
  omega

private theorem p₁_compl (U : Finset (V m)) : p₁ Uᶜ = p₀ U := by
  rw [← N₃_right, N₃_compl]
  exact N₃_100 U

private theorem p₀_compl (U : Finset (V m)) : p₀ Uᶜ = p₁ U := by
  rw [← N₃_left, N₃_compl]
  exact N₃_110 U

private theorem triple_compl (U : Finset (V m)) :
    N₄ Uᶜ false true true true = N₄ U false false false true := by
  rw [N₄_compl]
  have h₁ := N₄_prepend U false false false
  have h₂ := N₄_append U false false false
  change N₄ U true false false false = _
  omega

private theorem L_compl (U : Finset (V m)) : L Uᶜ = L U := by
  unfold L
  rw [N₄_compl, N₄_compl]
  exact add_comm _ _

private theorem long_boundary_lower (U : Finset (V m)) :
    p₀ U + p₁ U ≤ b U + N₄ U false false true true := by
  have h₁ := N₄_append U false false true
  have h₂ := N₄_prepend U false true true
  have h₃ := N₄_prepend U false true false
  have h₄ := N₃_append U false true
  rw [N₃_left] at h₁
  rw [N₃_right] at h₂
  rw [N₃_right, N₂_rise] at h₄
  omega

private theorem long_boundary_lower_rev (U : Finset (V m)) :
    p₀ U + p₁ U ≤ b U + N₄ U true true false false := by
  have h := long_boundary_lower Uᶜ
  rw [p₀_compl, p₁_compl, b_compl, N₄_compl, add_comm (p₁ U)] at h
  exact h

private theorem triple_bound (U : Finset (V m)) :
    N₄ U false true true true ≤ p₁ U ∧ N₄ U false false false true ≤ p₀ U := by
  have h₁ := N₄_append U false true true
  have h₂ := N₄_prepend U false false true
  rw [N₃_right] at h₁
  rw [N₃_left] at h₂
  omega

private theorem card_of_no_long_triple (U : Finset (V m)) (hC : Uᶜ.Nonempty)
    (ht : N₄ U false true true true = 0) : U.card = b U + p₁ U := by
  have hno : ∀ x : V m, ¬ (x ∉ U ∧ x + 1 ∈ U ∧ x + 2 ∈ U ∧ x + 3 ∈ U) := by
    simpa only [N₄, count, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, digit_false, digit_true] using ht
  let P : V m → Prop := fun x => x ∈ U ∧ x + 1 ∈ U ∧ x + 2 ∈ U
  have hstep (x : V m) (hx : P x) : P (x - 1) := by
    have h₁ : (x - 1) + 1 = x := sub_add_cancel x 1
    have h₂ : (x - 1) + 2 = x + 1 := by
      rw [← show (1 : V m) + 1 = 2 by rfl, ← add_assoc, h₁]
    have h₃ : (x - 1) + 3 = x + 2 := by
      rw [← show (1 : V m) + 2 = 3 by rfl, ← add_assoc, h₁]
    simp only [P, h₁, h₂]
    refine ⟨?_, hx.1, hx.2.1⟩
    by_contra hn
    apply hno (x - 1)
    simpa only [h₁, h₂, h₃] using
      (show x - 1 ∉ U ∧ x ∈ U ∧ x + 1 ∈ U ∧ x + 2 ∈ U from ⟨hn, hx⟩)
  have hzero : N₃ U true true true = 0 := by
    unfold N₃
    simp only [count, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
    simp only [digit_true]
    intro x hx
    obtain ⟨z, hz⟩ := hC
    have hforward (y : V m) (hy : ¬ P y) : ¬ P (y + 1) :=
      fun hp => hy (by simpa only [add_sub_cancel_right] using hstep (y + 1) hp)
    exact forward_closed hforward (a := z) (fun hp => (mem_compl.mp hz) hp.1) x hx
  have hs := edge₁_count U
  have hsplit := N₃_append U true true
  have he : N₂ U true true = stepEdges U 1 := by
    unfold N₂ stepEdges count
    apply congrArg Finset.card
    apply filter_congr
    intro x _
    simp
  rw [N₃_110, hzero, he] at hsplit
  omega

private theorem p₁_le_b (U : Finset (V m)) : p₁ U ≤ b U := by
  have h := b_eq_p₁_add_isolated U
  omega

private theorem p₀_le_b (U : Finset (V m)) : p₀ U ≤ b U := by
  simpa only [p₁_compl, b_compl] using p₁_le_b Uᶜ

private theorem interval_deficit (U : Finset (V m)) (hk : 4 ≤ U.card)
    (hc : 4 ≤ Uᶜ.card) (hb : b U = 1) : 2 * b U + T U + L U = 6 := by
  have hU : U.Nonempty := card_pos.mp (by omega)
  have hC : Uᶜ.Nonempty := card_pos.mp (by omega)
  have ht₁ : 0 < N₄ U false true true true := by
    by_contra! h
    have hh := card_of_no_long_triple U hC (by omega)
    have := p₁_le_b U
    omega
  have ht₀ : 0 < N₄ U false false false true := by
    by_contra! h
    have hz : N₄ Uᶜ false true true true = 0 := by
      rw [triple_compl]
      exact Nat.eq_zero_of_le_zero h
    have hh := card_of_no_long_triple Uᶜ (by simpa) hz
    rw [p₁_compl, b_compl] at hh
    have := p₀_le_b U
    omega
  have hl₁ := long_boundary_lower U
  have hl₂ := long_boundary_lower_rev U
  have hl₃ := N₄_append U false false true
  have hl₄ := N₄_prepend U true false false
  rw [N₃_left] at hl₃
  rw [N₃_100] at hl₄
  have ⟨ht₁', ht₀'⟩ := triple_bound U
  have := p₁_le_b U
  have := p₀_le_b U
  unfold T L
  omega

private theorem sub_one_add_two (x : V m) : (x - 1) + 2 = x + 1 := by
  rw [← show (1 : V m) + 1 = 2 by rfl, ← add_assoc, sub_add_cancel]

private theorem sub_one_add_three (x : V m) : (x - 1) + 3 = x + 2 := by
  rw [← show (1 : V m) + 2 = 3 by rfl, ← add_assoc, sub_add_cancel]

private def Isolated (U : Finset (V m)) (x : V m) : Prop :=
  x ∈ U ∧ x - 1 ∉ U ∧ x + 1 ∉ U

private instance (U : Finset (V m)) (x : V m) : Decidable (Isolated U x) :=
  inferInstanceAs (Decidable (x ∈ U ∧ x - 1 ∉ U ∧ x + 1 ∉ U))

private theorem count_isolated (U : Finset (V m)) : count (Isolated U) = isolated₁ U := by
  rw [← count_add (Isolated U) 1]
  unfold isolated₁ count
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  simp only [Isolated, add_sub_cancel_right, add_assoc, show (1 : V m) + 1 = 2 by rfl]
  tauto

/-- Without a boundary between long runs, a long zero run needs two distinct
singletons of the other color if there is also a long one run. -/
private theorem two_singletons_of_no_long_boundary (U : Finset (V m))
    (hC : Uᶜ.Nonempty) (hL : L U = 0) (hp₀ : 0 < p₀ U) (hp₁ : 0 < p₁ U) :
    p₁ U + 2 ≤ b U := by
  have hb := b_eq_p₁_add_isolated U
  have hl := long_boundary_lower U
  have hz₀ : N₄ U false false true true = 0 := by unfold L at hL; omega
  have hz₁ : N₄ U true true false false = 0 := by unfold L at hL; omega
  have h01 : ∀ x : V m, ¬ (x ∉ U ∧ x + 1 ∉ U ∧ x + 2 ∈ U ∧ x + 3 ∈ U) := by
    simpa only [N₄, count, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, digit_false, digit_true] using hz₀
  have h10 : ∀ x : V m, ¬ (x ∈ U ∧ x + 1 ∈ U ∧ x + 2 ∉ U ∧ x + 3 ∉ U) := by
    simpa only [N₄, count, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, digit_false, digit_true] using hz₁
  by_contra! h
  have hone : count (Isolated U) = 1 := by rw [count_isolated]; omega
  obtain ⟨p, hp⟩ := card_eq_one.mp hone
  have hu (x : V m) : Isolated U x ↔ x = p := by
    have he := Finset.ext_iff.mp hp x
    simpa only [mem_filter, mem_univ, true_and, mem_singleton] using he
  have h100 : 0 < N₃ U true false false := by rwa [N₃_100]
  unfold N₃ count at h100
  obtain ⟨a, ha⟩ := card_pos.mp h100
  simp only [mem_filter, mem_univ, true_and, digit_true, digit_false] at ha
  have haIso : Isolated U a := by
    refine ⟨ha.1, ?_, ha.2.1⟩
    intro hprev
    apply h10 (a - 1)
    simpa only [sub_add_cancel, sub_one_add_two, sub_one_add_three] using
      (show a - 1 ∈ U ∧ a ∈ U ∧ a + 1 ∉ U ∧ a + 2 ∉ U from ⟨hprev, ha⟩)
  have hafter (x : V m) (hx : Isolated U x) : x + 1 ∉ U ∧ x + 2 ∉ U := by
    have he := ((hu x).mp hx).trans ((hu a).mp haIso).symm
    rw [he]
    exact ha.2
  let Q : V m → Prop := fun x => (x ∉ U ∧ (x + 1 ∉ U ∨ x - 1 ∉ U)) ∨ Isolated U x
  have hQ (x : V m) : Q x → Q (x + 1) := by
    rintro (hx | hx)
    · by_cases hy : x + 1 ∈ U
      · right
        refine ⟨hy, by simpa only [add_sub_cancel_right] using hx.1, ?_⟩
        intro hnext
        apply h01 (x - 1)
        simpa only [sub_add_cancel, sub_one_add_two, sub_one_add_three, add_assoc,
          show (1 : V m) + 1 = 2 by rfl] using
          (show x - 1 ∉ U ∧ x ∉ U ∧ x + 1 ∈ U ∧ x + 1 + 1 ∈ U from
            ⟨hx.2.resolve_left (not_not_intro hy), hx.1, hy, hnext⟩)
      · exact Or.inl ⟨hy, Or.inr (by simpa only [add_sub_cancel_right] using hx.1)⟩
    · obtain ⟨h₁, h₂⟩ := hafter x hx
      exact Or.inl ⟨h₁, Or.inl (by
        simpa only [add_assoc, show (1 : V m) + 1 = 2 by rfl] using h₂)⟩
  have hpz : p₁ U = 0 := (p₁_zero_iff U hC).mpr fun x hx => by
    rcases forward_closed hQ (a := a) (Or.inr haIso) x with he | he
    · exact False.elim (he.1 hx)
    · exact he.2.2
  omega

private theorem both_long_pos (U : Finset (V m)) (hk : b U < U.card) (hc : b U < Uᶜ.card) :
    0 < p₀ U ∧ 0 < p₁ U := by
  have positive (W : Finset (V m)) (hW : b W < W.card) (hC : Wᶜ.Nonempty) : 0 < p₁ W := by
    by_contra! h
    have hseparate := (p₁_zero_iff W hC).mp (by omega)
    have hzero : stepEdges W 1 = 0 := by
      simp only [stepEdges, count, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
      exact fun x hx => hseparate x hx.1 hx.2
    have hedge := edge₁_count W
    omega
  have hU : U.Nonempty := card_pos.mp (by omega)
  have hC : Uᶜ.Nonempty := card_pos.mp (by omega)
  refine ⟨?_, positive U hk hC⟩
  rw [← p₁_compl]
  exact positive Uᶜ (by rwa [b_compl]) (by simpa)

private theorem two_rises_deficit (U : Finset (V m)) (hk : 4 ≤ U.card)
    (hc : 4 ≤ Uᶜ.card) (hb : b U = 2) : 7 ≤ 2 * b U + T U + L U := by
  have hU : U.Nonempty := card_pos.mp (by omega)
  have hC : Uᶜ.Nonempty := card_pos.mp (by omega)
  obtain ⟨hp₀, hp₁⟩ := both_long_pos U (by omega) (by omega)
  have hLpos : 0 < L U := by
    by_contra! h
    have hh := two_singletons_of_no_long_boundary U hC (by omega) hp₀ hp₁
    omega
  have ht₁ (hz : N₄ U false true true true = 0) : 4 ≤ b U + p₁ U :=
    (card_of_no_long_triple U hC hz) ▸ hk
  have ht₀ (hz : N₄ U false false false true = 0) : 4 ≤ b U + p₀ U := by
    have hh := card_of_no_long_triple Uᶜ (by simpa using hU)
      (show N₄ Uᶜ false true true true = 0 by rwa [triple_compl])
    rw [p₁_compl, b_compl] at hh
    exact hh ▸ hc
  have h₁ := long_boundary_lower U
  have h₂ := long_boundary_lower_rev U
  unfold T L at *
  by_cases ht0 : N₄ U false false false true = 0 <;>
    by_cases ht1 : N₄ U false true true true = 0
  · have := ht₀ ht0
    have := ht₁ ht1
    omega
  · have := ht₀ ht0
    omega
  · have := ht₁ ht1
    omega
  · omega

private theorem size_of_three_rises (U : Finset (V m)) (hk : 4 ≤ U.card)
    (hc : 4 ≤ Uᶜ.card) (hb : b U = 3) (ht : T U = 0) (hL : L U = 0) : m = 0 := by
  have hU : U.Nonempty := card_pos.mp (by omega)
  have hC : Uᶜ.Nonempty := card_pos.mp (by omega)
  obtain ⟨hp₀, hp₁⟩ := both_long_pos U (by omega) (by omega)
  have h₁ := two_singletons_of_no_long_boundary U hC hL hp₀ hp₁
  have h₀ := two_singletons_of_no_long_boundary Uᶜ (by simpa using hU)
    (by rwa [L_compl]) (by rwa [p₀_compl]) (by rwa [p₁_compl])
  rw [p₁_compl, b_compl] at h₀
  have hc₁ := card_of_no_long_triple U hC (by unfold T at ht; omega)
  have hc₀ := card_of_no_long_triple Uᶜ (by simpa using hU)
    (by rw [triple_compl]; unfold T at ht; omega)
  rw [p₁_compl, b_compl] at hc₀
  have hc' : Uᶜ.card = m + 8 - U.card := by simp [Finset.card_compl]
  have hk' : U.card ≤ m + 8 := by simpa using Finset.card_le_univ U
  omega

/-- In the eight-cycle, exactly one vertex is chosen from each pair at separation four. -/
def IsAntipodalTransversal (U : Finset (Fin (m + 8))) : Prop :=
  m = 0 ∧ ∀ x : Fin (m + 8), x ∈ U ↔ x + 4 ∉ U

private theorem eight_adj (x y : V 0) :
    (cube 0).Adj x y ↔ x ≠ y ∧ y ≠ x + 4 := by
  rw [adj_iff_steps]
  exact (show ∀ a z : V 0,
    ((a + 1 = z ∨ a + 2 = z ∨ a + 3 = z) ∨
      (z + 1 = a ∨ z + 2 = a ∨ z + 3 = a)) ↔ a ≠ z ∧ z ≠ a + 4 by decide) x y

private theorem eight_transversal (U : Finset (V 0)) (hk : U.card = 4) :
    (∀ x ∈ U, x + 4 ∉ U) ↔ IsAntipodalTransversal U := by
  constructor
  · intro h
    let shift : V 0 ↪ V 0 := ⟨fun x => x + 4, fun _ _ he => add_right_cancel he⟩
    have hmap : U.map shift = Uᶜ := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact mem_compl.mpr (h y hy)
      · rw [card_map, card_compl, Fintype.card_fin, hk]
    refine ⟨rfl, fun x => ⟨h x, ?_⟩⟩
    intro hx
    have hz : x + 4 ∈ Uᶜ := mem_compl.mpr hx
    rw [← hmap] at hz
    obtain ⟨y, hy, he⟩ := mem_map.mp hz
    exact (add_right_cancel (show y + 4 = x + 4 from he)) ▸ hy
  · exact fun h x => (h.2 x).mp

private theorem eight_equality (U : Finset (V 0)) (hk : U.card = 4) :
    edgeCount U = 6 ↔ IsAntipodalTransversal U := by
  let G := (cube 0).induce (U : Set (V 0))
  let K : SimpleGraph (U : Set (V 0)) := ⊤
  have hK : K.edgeFinset.card = 6 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    have hc : Fintype.card (U : Set (V 0)) = U.card := Fintype.card_coe U
    rw [hc, hk]
    decide
  have hG : G.edgeFinset.card = edgeCount U := rfl
  have hcomplete : edgeCount U = 6 ↔ G = K := by
    rw [← hG, ← hK, ← SimpleGraph.edgeFinset_inj]
    exact ⟨fun h => eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top) h.ge,
      congrArg Finset.card⟩
  rw [hcomplete, ← eight_transversal U hk]
  constructor
  · intro h x hx hpair
    let a : (U : Set (V 0)) := ⟨x, hx⟩
    let z : (U : Set (V 0)) := ⟨x + 4, hpair⟩
    have hne : a ≠ z := fun he => (by decide : (4 : V 0) ≠ 0)
      (add_left_cancel (by simpa only [add_zero] using (congrArg Subtype.val he).symm))
    have hadj : G.Adj a z := h.symm ▸ (SimpleGraph.top_adj a z).mpr hne
    exact ((eight_adj x (x + 4)).mp hadj).2 rfl
  · intro h
    ext a z
    change (cube 0).Adj a.val z.val ↔ K.Adj a z
    rw [eight_adj, SimpleGraph.top_adj]
    constructor
    · exact fun h' he => h'.1 (congrArg Subtype.val he)
    · intro hne
      refine ⟨fun he => hne (Subtype.ext he), ?_⟩
      intro he
      exact h a.val a.property (he ▸ z.property)

private theorem complement_size (U : Finset (V m)) (hk : U.card ≤ m + 8 - 4) :
    4 ≤ Uᶜ.card := by
  rw [card_compl, Fintype.card_fin]
  omega

private theorem deficit_lower (U : Finset (V m)) (hk : 4 ≤ U.card) (hc : 4 ≤ Uᶜ.card) :
    6 ≤ 2 * b U + T U + L U := by
  have hb := b_pos U (card_pos.mp (by omega)) (card_pos.mp (by omega))
  by_cases h₁ : b U = 1
  · exact (interval_deficit U hk hc h₁).ge
  · by_cases h₂ : b U = 2
    · exact (two_rises_deficit U hk hc h₂).trans' (by decide)
    · omega

/-- For every admissible vertex set, this gives the upper bound and the exact equality
classification in the third power of a cycle of size `m + 8`. -/
theorem classification (U : Finset (Fin (m + 8))) (hk : 4 ≤ U.card)
    (hK : U.card ≤ m + 8 - 4) :
    edgeCount U ≤ 3 * U.card - 6 ∧
      (edgeCount U = 3 * U.card - 6 ↔ (0 < m ∧ IsInterval U) ∨ IsAntipodalTransversal U) := by
  have hc := complement_size U hK
  have hdef := edge_deficit U
  have hmin := deficit_lower U hk hc
  refine ⟨by omega, ?_⟩
  by_cases hm : m = 0
  · subst m
    have h₄ : U.card = 4 := by omega
    simpa only [h₄, Nat.lt_irrefl, false_and, false_or] using eight_equality U h₄
  · have hm' : 0 < m := by omega
    have hrun := interval_iff_b_eq_one U (by omega) (by omega)
    have hpos := b_pos U (card_pos.mp (by omega)) (card_pos.mp (by omega))
    constructor
    · intro he
      refine Or.inl ⟨hm', hrun.mpr ?_⟩
      by_contra! hb
      by_cases h₂ : b U = 2
      · have hstrict := two_rises_deficit U hk hc h₂
        omega
      · have h₃ : b U = 3 := by omega
        exact hm (size_of_three_rises U hk hc h₃ (by omega) (by omega))
    · rintro (⟨_, hi⟩ | ha)
      · have h := interval_deficit U hk hc (hrun.mp hi)
        omega
      · exact (hm ha.1).elim

/-- A cyclic interval attains the upper bound at each admissible size. -/
theorem attains_bound (m k : ℕ) (hk : 4 ≤ k) (hK : k ≤ m + 8 - 4) :
    ∃ U : Finset (Fin (m + 8)), U.card = k ∧ edgeCount U = 3 * k - 6 := by
  let endpoint : V m := ⟨k, by omega⟩
  let U := Finset.Iio endpoint
  have hcard : U.card = k := Fin.card_Iio endpoint
  have hi : IsInterval U := by
    use 0
    intro i
    rw [zero_add, hcard]
    exact mem_Iio
  have hb := (interval_iff_b_eq_one U (by omega) (by omega)).mp hi
  have hd := interval_deficit U (hcard ▸ hk) (complement_size U (hcard ▸ hK)) hb
  have he := edge_deficit U
  exact ⟨U, hcard, by omega⟩

end D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry
