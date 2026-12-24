/- GID: D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DegreeSpread/CaroZarb
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform additive degree spread comparison and common normalized limits. -/

import D5.S3.Combinatorics.Graph.DegreeSpread.GraphClasses
import D5.S3.Combinatorics.Graph.DegreeSpread.CliqueSchedule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Subadditive

/-! # Caro–Zarb's degree spread comparison

The finite comparison proves the uniform additive conjecture following
[Problem 35](https://arxiv.org/html/2612.16300v1#Thmtheorem35). Gluing `d`-trees
along their initial cliques gives the subadditivity estimate for the common limit.
-/

set_option autoImplicit false

noncomputable section FiniteComparison

open scoped BigOperators Classical

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The vertices whose degrees lie in the inclusive window `[a, a + k]`. -/
def degreeWindow (G : SimpleGraph V) (k a : ℕ) : Finset V :=
  Finset.univ.filter fun v => a ≤ G.degree v ∧ G.degree v ≤ a + k

/-- The largest number of vertices in a degree window of `k + 1` consecutive integers. -/
def degreeSpread (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (Finset.range (Fintype.card V + 1)).sup fun a => (G.degreeWindow k a).card

private theorem card_degreeWindow_le_degreeSpread (G : SimpleGraph V) (k a : ℕ) :
    (G.degreeWindow k a).card ≤ G.degreeSpread k := by
  by_cases ha : a < Fintype.card V + 1
  · exact Finset.le_sup (f := fun b => (G.degreeWindow k b).card) (Finset.mem_range.mpr ha)
  · have hEmpty : G.degreeWindow k a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      change v ∈ Finset.univ.filter (fun w => a ≤ G.degree w ∧ G.degree w ≤ a + k) at hv
      have hLower := (Finset.mem_filter.mp hv).2.1
      have hUpper := SimpleGraph.degree_lt_card_verts (G := G) v
      omega
    simp [hEmpty]

private theorem degreeSpread_le_iff {G : SimpleGraph V} {k b : ℕ} :
    G.degreeSpread k ≤ b ↔ ∀ a, (G.degreeWindow k a).card ≤ b :=
  ⟨fun h a => (G.card_degreeWindow_le_degreeSpread k a).trans h,
    fun h => Finset.sup_le fun a _ => h a⟩

/-- A degree-preserving injection outside `unmatched` bounds each window separately. -/
private theorem card_degreeWindow_le_add_of_degree_match (H : SimpleGraph V) (G : SimpleGraph W)
    (unmatched : Finset V) (f : V → W)
    (hf : Set.InjOn f {v | v ∉ unmatched})
    (hdegree : ∀ v ∉ unmatched, H.degree v = G.degree (f v)) (k a : ℕ) :
    (H.degreeWindow k a).card ≤ (G.degreeWindow k a).card + unmatched.card := by
  let window := H.degreeWindow k a
  let target := G.degreeWindow k a
  have hMatched : (window \ unmatched).card ≤ target.card := by
    apply Finset.card_le_card_of_injOn f
    · intro v hv
      obtain ⟨hvWindow, hvUnmatched⟩ := Finset.mem_sdiff.mp (show v ∈ window \ unmatched from hv)
      change f v ∈ target
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hdegree v hvUnmatched]
      exact (Finset.mem_filter.mp hvWindow).2
    · intro u hu v hv heq
      exact hf (Finset.mem_sdiff.mp (show u ∈ window \ unmatched from hu)).2
        (Finset.mem_sdiff.mp (show v ∈ window \ unmatched from hv)).2 heq
  calc
    window.card ≤ (window \ unmatched).card + unmatched.card := Finset.card_le_card_sdiff_add_card
    _ ≤ target.card + unmatched.card := Nat.add_le_add_right hMatched _

/-- The same exceptional set bounds the spread at every window width. -/
private theorem degreeSpread_le_add_of_degree_match (H : SimpleGraph V) (G : SimpleGraph W)
    (unmatched : Finset V) (f : V → W)
    (hf : Set.InjOn f {v | v ∉ unmatched})
    (hdegree : ∀ v ∉ unmatched, H.degree v = G.degree (f v))
    (k b : ℕ) (hUnmatched : unmatched.card ≤ b) :
    H.degreeSpread k ≤ G.degreeSpread k + b := by
  apply degreeSpread_le_iff.mpr
  intro a
  exact (H.card_degreeWindow_le_add_of_degree_match G unmatched f hf hdegree k a).trans
    (Nat.add_le_add (G.card_degreeWindow_le_degreeSpread k a) hUnmatched)

end SimpleGraph

namespace CaroZarb

open CaroZarb.CliqueSchedule
open ColorableInducedSubgraph (earlierNeighbors)

variable {d L n : ℕ}

/-- The schedule graph indexed by positions, with the seeds first. -/
private def graphOfSchedule (retire : Fin L → Fin d ⊕ Fin L) : SimpleGraph (Fin (d + L)) :=
  (scheduleGraph retire).comap (@finSumFinEquiv d L).symm

private theorem graphOfSchedule_degree (retire : Fin L → Fin d ⊕ Fin L)
    (v : Fin d ⊕ Fin L) :
    (graphOfSchedule retire).degree (finSumFinEquiv v) = (scheduleGraph retire).degree v := by
  let e := @finSumFinEquiv d L
  let iso : graphOfSchedule retire ≃g scheduleGraph retire :=
    SimpleGraph.Iso.comap e.symm (scheduleGraph retire)
  have hVertex : iso (e v) = v := e.symm_apply_apply v
  exact (iso.degree_eq (e v)).symm.trans
    (congrArg (fun x => (scheduleGraph retire).degree x) hVertex)

private theorem schedulePosition_eq_val (v : Fin d ⊕ Fin L) :
    schedulePosition v = (finSumFinEquiv v).val := by
  cases v <;> rfl

private theorem graphOfSchedule_backNeighbors (retire : Fin L → Fin d ⊕ Fin L) (i : Fin L) :
    backNeighbors (graphOfSchedule retire) (Equiv.refl _) (finSumFinEquiv (.inr i)) =
      (activeBefore retire i.val).map (@finSumFinEquiv d L).toEmbedding := by
  ext v
  rw [mem_backNeighbors, Finset.mem_map_equiv, ← scheduleGraph_earlierNeighbors retire i]
  simp only [graphOfSchedule, SimpleGraph.comap_adj, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, earlierNeighbors, Finset.mem_filter,
    SimpleGraph.mem_neighborFinset, schedulePosition_eq_val, Fin.lt_def]

private theorem graphOfSchedule_isDTree (retire : Fin L → Fin d ⊕ Fin L)
    (hActive : ∀ i : Fin L, (activeBefore retire i.val).card = d ∧
      (scheduleGraph retire).IsClique (activeBefore retire i.val : Set (Fin d ⊕ Fin L))) :
    IsDTree (graphOfSchedule retire) d := by
  let e := @finSumFinEquiv d L
  refine ⟨Nat.le_add_right d L, Equiv.refl _, ?_, ?_⟩
  · intro i
    obtain ⟨v, rfl⟩ := e.surjective i
    cases v with
    | inl seed =>
      have hRow :
          backNeighbors (graphOfSchedule retire) (Equiv.refl _) (e (.inl seed)) =
            earlierVertices (Equiv.refl _) (e (.inl seed)) := by
        ext v
        rw [mem_backNeighbors, mem_earlierVertices]
        simp only [Equiv.refl_symm, Equiv.refl_apply]
        refine ⟨And.right, fun hlt => ⟨?_, hlt⟩⟩
        obtain ⟨w, rfl⟩ := e.surjective v
        change (scheduleGraph retire).Adj (e.symm (e (.inl seed))) (e.symm (e w))
        rw [e.symm_apply_apply (.inl seed), e.symm_apply_apply w]
        cases w with
        | inl other =>
          exact (scheduleGraph_adj_seed_seed_iff retire seed other).mpr
            (fun h => hlt.ne (by rw [h]))
        | inr j =>
          change d + j.val < seed.val at hlt
          have hs := seed.isLt
          omega
      rw [hRow, card_earlierVertices]
      exact (min_eq_right seed.isLt.le).symm
    | inr j =>
      rw [graphOfSchedule_backNeighbors retire j, Finset.card_map, (hActive j).1]
      exact (min_eq_left (Nat.le_add_right d j.val)).symm
  · intro i hi
    obtain ⟨v, rfl⟩ := e.surjective i
    cases v with
    | inl seed =>
      change d ≤ seed.val at hi
      exact (Nat.not_le_of_lt seed.isLt hi).elim
    | inr j =>
      rw [graphOfSchedule_backNeighbors retire j]
      intro u hu v hv hne
      change u ∈ (activeBefore retire j.val).map e.toEmbedding at hu
      change v ∈ (activeBefore retire j.val).map e.toEmbedding at hv
      exact (hActive j).2 (Finset.mem_map_equiv.mp hu) (Finset.mem_map_equiv.mp hv)
        (fun h => hne (e.symm.injective h))

private theorem exists_dTree (hn : d ≤ n) : ∃ G : SimpleGraph (Fin n), IsDTree G d := by
  rw [show n = d + (n - d) by omega]
  let retire : Fin (n - d) → Fin d ⊕ Fin (n - d) := Sum.inr
  refine ⟨graphOfSchedule retire, graphOfSchedule_isDTree retire fun i => ⟨?_, ?_⟩⟩
  · exact card_activeBefore retire (fun _ _ h => Sum.inr.inj h)
      (fun step i h => (congrArg Fin.val (show step = i from Sum.inr.inj h)).ge) i.val
  · exact scheduleGraph_activeBefore_isClique retire i.val

/-- The attainable spreads over edge-maximal `d`-degenerate graphs. -/
private def maximalDegenerateSpreads (n d k : ℕ) : Set ℕ :=
  {s | ∃ G : SimpleGraph (Fin n), IsMaximalDegenerate G d ∧ G.degreeSpread k = s}

/-- The attainable spreads over `d`-trees. -/
private def dTreeSpreads (n d k : ℕ) : Set ℕ :=
  {s | ∃ G : SimpleGraph (Fin n), IsDTree G d ∧ G.degreeSpread k = s}

/-- The paper's `MD(n,d,k)`, attained when `d ≤ n`. -/
def MD (n d k : ℕ) : ℕ := sInf (maximalDegenerateSpreads n d k)

/-- The paper's `MT(n,d,k)`, attained when `d ≤ n`. -/
def MT (n d k : ℕ) : ℕ := sInf (dTreeSpreads n d k)

private theorem exists_minimal_maximalDegenerate (hn : d ≤ n) (k : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsMaximalDegenerate G d ∧ G.degreeSpread k = MD n d k := by
  obtain ⟨G, hG⟩ := exists_dTree hn
  change MD n d k ∈ maximalDegenerateSpreads n d k
  exact Nat.sInf_mem (s := maximalDegenerateSpreads n d k)
    ⟨G.degreeSpread k, G, hG.isMaximalDegenerate, rfl⟩

private theorem exists_minimal_dTree (hn : d ≤ n) (k : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsDTree G d ∧ G.degreeSpread k = MT n d k := by
  obtain ⟨G, hG⟩ := exists_dTree hn
  change MT n d k ∈ dTreeSpreads n d k
  exact Nat.sInf_mem (s := dTreeSpreads n d k) ⟨G.degreeSpread k, G, hG, rfl⟩

private theorem md_le_degreeSpread {G : SimpleGraph (Fin n)} (hG : IsMaximalDegenerate G d) (k : ℕ) :
    MD n d k ≤ G.degreeSpread k :=
  Nat.sInf_le (s := maximalDegenerateSpreads n d k) ⟨G, hG, rfl⟩

private theorem mt_le_degreeSpread {G : SimpleGraph (Fin n)} (hG : IsDTree G d) (k : ℕ) :
    MT n d k ≤ G.degreeSpread k :=
  Nat.sInf_le (s := dTreeSpreads n d k) ⟨G, hG, rfl⟩

theorem md_le_mt (hn : d ≤ n) (k : ℕ) : MD n d k ≤ MT n d k := by
  obtain ⟨G, hG, hMin⟩ := exists_minimal_dTree hn k
  exact (md_le_degreeSpread hG.isMaximalDegenerate k).trans_eq hMin

/-- The schedule pairs all but the seeds and at most `d - 1` other vertices with
degree-equal vertices of the original graph. This pairing works for every width. -/
private theorem exists_dTree_degree_match_add (hd : 0 < d) (hL : 0 < L)
    {G : SimpleGraph (Fin (d + L))} (hG : IsMaximalDegenerate G d) :
    ∃ (H : SimpleGraph (Fin (d + L))) (unmatched : Finset (Fin (d + L)))
      (f : Fin (d + L) ≃ Fin (d + L)),
      IsDTree H d ∧ unmatched.card ≤ 2 * d - 1 ∧
        ∀ v ∉ unmatched, H.degree v = G.degree (f v) := by
  have hn : d < d + L := by omega
  obtain ⟨order, hOrder⟩ := isMaximalDegenerate_iff_exists_saturatedOrder.mp hG
  let e := @finSumFinEquiv d L
  let last := lastPosition L hL
  let arrival : Fin L → Fin (d + L) := fun i => order (e (.inr i))
  let excess : Fin L → ℕ := fun i => G.degree (arrival i) - d
  have hLastIndex : e (.inr last) = ⟨d + L - 1, by omega⟩ := by
    apply Fin.ext
    change d + (L - 1) = d + L - 1
    omega
  have hLastDegree : G.degree (arrival last) = d := by
    change G.degree (order (e (.inr last))) = d
    rw [hLastIndex]
    exact hOrder.degree_last hn
  have hSum : (∑ i, excess i) ≤ d * (L - 1) := by
    have hTotal : (∑ i : Fin (d + L), (G.degree (order i) - d)) = d * (L - 1) := by
      calc
        _ = ∑ v, (G.degree v - d) := order.sum_comp (fun v => G.degree v - d)
        _ = _ := by simpa only [Nat.add_sub_cancel_left] using hG.sum_degree_excess
    rw [Fin.sum_univ_add] at hTotal
    change (∑ seed : Fin d, (G.degree (order (e (.inl seed))) - d)) + (∑ i, excess i) =
      d * (L - 1) at hTotal
    omega
  have hCapacity : d * (L - 1) + d = d * L := by
    rw [← Nat.mul_succ, show (L - 1).succ = L by omega]
  let extra := d * L - ∑ i, excess i
  have hExtra : 0 < extra := by
    dsimp [extra]
    omega
  let duration : Fin L → ℕ := fun i => excess i + if i = last then extra else 0
  have hTotal : (∑ i, duration i) = d * L := by
    simp only [duration, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp [extra]
    omega
  have hDuration {i : Fin L} (hi : i ≠ last) : duration i = excess i := by
    simp [duration, hi]
  obtain ⟨labelOrder, hLabelLast, hPerm, _, hWrapped⟩ :=
    exists_label_order_with_wrapper_bound hL duration last hTotal
  have hLastPositive : 0 < (duration ∘ labelOrder) last := by
    change 0 < duration (labelOrder (lastPosition L hL))
    rw [hLabelLast]
    change 0 < excess last + (if last = last then extra else 0)
    rw [ite_eq_left rfl]
    exact lt_of_lt_of_le hExtra (Nat.le_add_left _ _)
  obtain ⟨retire, _, hExpiry, hActive, _, _⟩ :=
    exists_schedule_graph (d := d) hL (duration ∘ labelOrder) hPerm hWrapped
  let wrapped := Finset.univ.filter fun i => 0 < endpointQuotient (duration ∘ labelOrder) i
  let unmatched := ((Finset.univ : Finset (Fin d)).disjSum (wrapped.erase last)).map e.toEmbedding
  let f := e.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin d)) labelOrder).trans (e.trans order))
  refine ⟨graphOfSchedule retire, unmatched, f, graphOfSchedule_isDTree retire
    (fun i => hActive i.val), ?_, ?_⟩
  · have hOther : (wrapped.erase last).card ≤ d - 1 :=
      card_other_wrapped_le hL (duration ∘ labelOrder) hLastPositive hWrapped
    change (((Finset.univ : Finset (Fin d)).disjSum (wrapped.erase last)).map
      e.toEmbedding).card ≤ 2 * d - 1
    rw [Finset.card_map, Finset.card_disjSum, Finset.card_fin]
    omega
  · intro v hv
    obtain ⟨u, rfl⟩ := e.surjective v
    have hUnmatched : u ∉ (Finset.univ : Finset (Fin d)).disjSum (wrapped.erase last) := by
      intro hu
      apply hv
      exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
    cases u with
    | inl seed =>
      exact (hUnmatched (Finset.inl_mem_disjSum.mpr (Finset.mem_univ seed))).elim
    | inr i =>
      have hMatch : f (e (.inr i)) = arrival (labelOrder i) := by simp [f, arrival]
      rw [hMatch, graphOfSchedule_degree retire (.inr i)]
      by_cases hi : i = last
      · subst i
        rw [show labelOrder last = last from hLabelLast, hLastDegree]
        exact scheduleGraph_degree_last retire hL (hActive last.val).1
      · have hiLabel : labelOrder i ≠ last := fun heq =>
          hi (labelOrder.injective (heq.trans hLabelLast.symm))
        have hQuotient : endpointQuotient (duration ∘ labelOrder) i = 0 := by
          by_contra hne
          exact hUnmatched (Finset.inr_mem_disjSum.mpr (Finset.mem_erase.mpr
            ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩⟩))
        rw [scheduleGraph_degree_unwrapped (duration ∘ labelOrder) retire hExpiry i
          (hActive i.val).1 hQuotient]
        change d + duration (labelOrder i) = G.degree (arrival (labelOrder i))
        rw [hDuration hiLabel]
        exact Nat.add_sub_of_le (hOrder.degree_ge hn _)

/-- Every maximal `d`-degenerate graph admits a `d`-tree comparison at all widths. -/
private theorem exists_dTree_degree_match (hd : 0 < d) (hn : d < n)
    {G : SimpleGraph (Fin n)} (hG : IsMaximalDegenerate G d) :
    ∃ (H : SimpleGraph (Fin n)) (unmatched : Finset (Fin n)) (f : Fin n ≃ Fin n),
      IsDTree H d ∧ unmatched.card ≤ 2 * d - 1 ∧
        ∀ v ∉ unmatched, H.degree v = G.degree (f v) := by
  revert G
  rw [show n = d + (n - d) by omega]
  intro G hG
  exact exists_dTree_degree_match_add hd (by omega) hG

/-- The finite upper comparison on the paper's range. -/
private theorem mt_le_md_add_of_pos (hd : 0 < d) (hn : d < n) (k : ℕ) :
    MT n d k ≤ MD n d k + (2 * d - 1) := by
  obtain ⟨G, hG, hMin⟩ := exists_minimal_maximalDegenerate hn.le k
  obtain ⟨H, unmatched, f, hH, hUnmatched, hDegree⟩ := exists_dTree_degree_match hd hn hG
  rw [← hMin]
  exact (mt_le_degreeSpread hH k).trans
    (H.degreeSpread_le_add_of_degree_match G unmatched f f.injective.injOn hDegree k _
      hUnmatched)

private theorem mt_eq_md_self (n k : ℕ) : MT n n k = MD n n k := by
  have hTop : IsDTree (⊤ : SimpleGraph (Fin n)) n := by
    refine ⟨le_rfl, Equiv.refl _, ?_, ?_⟩
    · intro i
      have hRow : backNeighbors (⊤ : SimpleGraph (Fin n)) (Equiv.refl _) i =
          earlierVertices (Equiv.refl _) i := by
        ext v
        simp only [mem_backNeighbors, mem_earlierVertices, Equiv.refl_symm, Equiv.refl_apply,
          SimpleGraph.top_adj]
        exact ⟨And.right, fun hv => ⟨ne_of_gt hv, hv⟩⟩
      rw [hRow, card_earlierVertices, min_eq_right i.isLt.le]
    · intro i hi
      exact (Nat.not_le_of_lt i.isLt hi).elim
  have eq_top {G : SimpleGraph (Fin n)} (hG : IsMaximalDegenerate G n) : G = ⊤ := by
    by_contra hne
    exact hG.2 ⊤ (lt_of_le_of_ne le_top hne) hTop.isMaximalDegenerate.1
  obtain ⟨G, hG, hMinG⟩ := exists_minimal_dTree (d := n) (n := n) le_rfl k
  obtain ⟨H, hH, hMinH⟩ := exists_minimal_maximalDegenerate (d := n) (n := n) le_rfl k
  rw [← hMinG, ← hMinH, eq_top hG.isMaximalDegenerate, eq_top hH]

private theorem mt_md_zero (n k : ℕ) : MT n 0 k = n ∧ MD n 0 k = n := by
  have eq_bot {G : SimpleGraph (Fin n)} (hG : IsMaximalDegenerate G 0) : G = ⊥ := by
    obtain ⟨order, hOrder⟩ := isMaximalDegenerate_iff_exists_saturatedOrder.mp hG
    have hRow (i : Fin n) : backNeighbors G order i = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [hOrder i, min_eq_left (Nat.zero_le i.val)]
    have no_adj_of_lt {u v : Fin n} (hAdj : G.Adj u v) (hlt : order.symm u < order.symm v) :
        False := by
      have hu : u ∈ backNeighbors G order (order.symm v) :=
        mem_backNeighbors.mpr ⟨by simpa only [Equiv.apply_symm_apply] using hAdj.symm, hlt⟩
      rw [hRow] at hu
      exact Finset.notMem_empty _ hu
    refine le_antisymm ?_ bot_le
    intro u v huv
    rcases lt_or_gt_of_ne (fun h => huv.ne (order.symm.injective h)) with hlt | hlt
    · exact (no_adj_of_lt huv hlt).elim
    · exact (no_adj_of_lt huv.symm hlt).elim
  have hWindow : (⊥ : SimpleGraph (Fin n)).degreeWindow k 0 = Finset.univ := by
    ext v
    simp [SimpleGraph.degreeWindow]
  have hSpread : (⊥ : SimpleGraph (Fin n)).degreeSpread k = n := by
    refine le_antisymm (SimpleGraph.degreeSpread_le_iff.mpr ?_) ?_
    · exact fun a => card_finset_fin_le ((⊥ : SimpleGraph (Fin n)).degreeWindow k a)
    · have hCard := SimpleGraph.card_degreeWindow_le_degreeSpread (⊥ : SimpleGraph (Fin n)) k 0
      simpa only [hWindow, Finset.card_fin] using hCard
  obtain ⟨G, hG, hMinG⟩ := exists_minimal_dTree (Nat.zero_le n) k
  obtain ⟨H, hH, hMinH⟩ := exists_minimal_maximalDegenerate (Nat.zero_le n) k
  constructor
  · rw [← hMinG, eq_bot hG.isMaximalDegenerate, hSpread]
  · rw [← hMinH, eq_bot hH, hSpread]

/-- The uniform additive comparison. If `n < d`, the `d`-tree infimum is zero. -/
theorem mt_le_md_add (k : ℕ) :
    MT n d k ≤ MD n d k + (2 * d - 1) := by
  rcases lt_or_ge n d with hnd | hn
  · have hEmpty : dTreeSpreads n d k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      change ∃ G : SimpleGraph (Fin n), IsDTree G d ∧ G.degreeSpread k = s at hs
      obtain ⟨G, hG, _⟩ := hs
      exact (Nat.not_le_of_lt hnd) hG.1
    rw [MT, hEmpty, Nat.sInf_empty]
    exact Nat.zero_le _
  rcases eq_or_lt_of_le hn with heq | hlt
  · subst n
    exact (mt_eq_md_self d k).le.trans (Nat.le_add_right _ _)
  · rcases eq_or_ne d 0 with rfl | hd
    · obtain ⟨hMT, hMD⟩ := mt_md_zero n k
      exact (hMT.trans hMD.symm).le.trans (Nat.le_add_right _ _)
    · exact mt_le_md_add_of_pos (Nat.pos_of_ne_zero hd) hlt k

end CaroZarb

end FiniteComparison

noncomputable section NormalizedLimits

open Filter
open scoped Classical Topology

namespace CaroZarb

/-- A gluing estimate on positive lengths suffices for both normalized limits.
The normalization in the conclusion uses the full order of the graph. -/
private theorem exists_normalized_limits_of_gluing {d : ℕ} (hd : 0 < d) (k : ℕ)
    (hGlue : ∀ L R : ℕ, 0 < L → 0 < R →
      MT (d + L + R) d k ≤ MT (d + L) d k + MT (d + R) d k + d) :
    ∃ c : ℝ,
      Tendsto (fun n : ℕ => (MT n d k : ℝ) / n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (MD n d k : ℝ) / n) atTop (𝓝 c) := by
  let f : ℕ → ℝ := fun L => if L = 0 then 0 else (↑(MT (d + L) d k + d) : ℝ)
  have hSub : Subadditive f := by
    intro L R
    rcases eq_or_ne L 0 with rfl | hL
    · simp [f]
    rcases eq_or_ne R 0 with rfl | hR
    · simp [f]
    have hLR : L + R ≠ 0 := by omega
    have hBound : MT (d + (L + R)) d k + d ≤
        (MT (d + L) d k + d) + (MT (d + R) d k + d) := by
      rw [← Nat.add_assoc d L R]
      have h := hGlue L R (Nat.pos_of_ne_zero hL) (Nat.pos_of_ne_zero hR)
      omega
    simp only [f, ite_eq_right hL, ite_eq_right hR, ite_eq_right hLR, ← Nat.cast_add]
    exact Nat.cast_le.mpr hBound
  have hBelow : BddBelow (Set.range fun L : ℕ => f L / L) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨L, rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg L)
    by_cases hL : L = 0
    · simp [f, hL]
    · simpa only [f, ite_eq_right hL] using (Nat.cast_nonneg (α := ℝ) (MT (d + L) d k + d))
  have hFekete := hSub.tendsto_lim hBelow
  have hShift : Tendsto (fun L : ℕ => d + L) atTop atTop := by
    simpa only [Nat.add_comm d] using (tendsto_add_atTop_nat d)
  have hConstant (a : ℝ) :
      Tendsto (fun L : ℕ => a / (↑(d + L) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat a).comp hShift
  have hWeight : Tendsto (fun L : ℕ => (L : ℝ) / (↑(d + L) : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun L : ℕ => (1 : ℝ) - d / (↑(d + L) : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hConstant d)
    apply h.congr
    intro L
    have hOrder : (↑(d + L) : ℝ) ≠ 0 := by
      exact_mod_cast (show d + L ≠ 0 by omega)
    calc
      1 - (d : ℝ) / (↑(d + L) : ℝ) = ((↑(d + L) : ℝ) - d) / (↑(d + L) : ℝ) := by
        rw [sub_div, div_self hOrder]
      _ = (L : ℝ) / (↑(d + L) : ℝ) := by
        rw [Nat.cast_add, add_comm (d : ℝ) (L : ℝ), add_sub_cancel_right]
  have hMT : Tendsto (fun L : ℕ => (MT (d + L) d k : ℝ) / (↑(d + L) : ℝ))
      atTop (𝓝 hSub.lim) := by
    have h := (hFekete.mul hWeight).sub (hConstant d)
    rw [mul_one, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
    have hLength : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    change f L / L * ((L : ℝ) / (↑(d + L) : ℝ)) - d / (↑(d + L) : ℝ) =
      (MT (d + L) d k : ℝ) / (↑(d + L) : ℝ)
    rw [div_mul_div_cancel₀ hLength, ← sub_div]
    simp only [f, ite_eq_right hL.ne', Nat.cast_add, add_sub_cancel_right]
  have hMD : Tendsto (fun L : ℕ => (MD (d + L) d k : ℝ) / (↑(d + L) : ℝ))
      atTop (𝓝 hSub.lim) := by
    have hLower : Tendsto
        (fun L : ℕ => (MT (d + L) d k : ℝ) / (↑(d + L) : ℝ) -
          (↑(2 * d - 1) : ℝ) / (↑(d + L) : ℝ)) atTop (𝓝 hSub.lim) := by
      simpa only [sub_zero] using hMT.sub (hConstant (↑(2 * d - 1) : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hMT ?_ ?_
    · refine Eventually.of_forall fun L => ?_
      have hCompare : (MT (d + L) d k : ℝ) ≤
          (MD (d + L) d k : ℝ) + (↑(2 * d - 1) : ℝ) := by
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr (mt_le_md_add (d := d) (n := d + L) k)
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hCompare) (Nat.cast_nonneg _)
    · exact Eventually.of_forall fun L => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (md_le_mt (Nat.le_add_right d L) k)) (Nat.cast_nonneg _)
  refine ⟨hSub.lim, ?_, ?_⟩
  · refine (hMT.comp (tendsto_sub_atTop_nat d)).congr' ?_
    filter_upwards [eventually_ge_atTop d] with n hn
    change (MT (d + (n - d)) d k : ℝ) / (↑(d + (n - d)) : ℝ) = (MT n d k : ℝ) / n
    rw [Nat.add_sub_of_le hn]
  · refine (hMD.comp (tendsto_sub_atTop_nat d)).congr' ?_
    filter_upwards [eventually_ge_atTop d] with n hn
    change (MD (d + (n - d)) d k : ℝ) / (↑(d + (n - d)) : ℝ) = (MD n d k : ℝ) / n
    rw [Nat.add_sub_of_le hn]

private theorem neighborSet_sup_map_of_notMem_range {V W U : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (e : V ↪ U) (f : W ↪ U) (v : V) (hv : e v ∉ Set.range f) :
    (G.map e ⊔ H.map f).neighborSet (e v) = e '' G.neighborSet v := by
  rw [← G.neighborSet_map e v]
  ext w
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj]
  constructor
  · intro h
    rcases h with hG | hH
    · exact hG
    · obtain ⟨x, _, _, hx, _⟩ := (SimpleGraph.map_adj f H (e v) w).mp hH
      exact (hv ⟨x, hx⟩).elim
  · exact Or.inl

private theorem backNeighbors_eq_map_of_neighborSet {n m : ℕ}
    {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)} {o : Fin n ≃ Fin n}
    {e : Fin n ↪ Fin m} {i : Fin n}
    (hNeighbors : J.neighborSet (e (o i)) = e '' G.neighborSet (o i))
    (hEarlier : ∀ w, e w < e (o i) ↔ o.symm w < i) :
    backNeighbors J (Equiv.refl _) (e (o i)) = (backNeighbors G o i).map e := by
  ext v
  simp only [mem_backNeighbors, Equiv.refl_symm, Equiv.refl_apply]
  rw [← J.mem_neighborSet (e (o i)) v, hNeighbors, Set.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hlt⟩
    exact ⟨w, mem_backNeighbors.mpr
      ⟨(G.mem_neighborSet (o i) w).mp hw, (hEarlier w).mp hlt⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hadj, hlt⟩ := mem_backNeighbors.mp hw
    exact ⟨⟨w, (G.mem_neighborSet (o i) w).mpr hadj, rfl⟩, (hEarlier w).mpr hlt⟩

private theorem card_and_clique_of_mapped_row {d n m : ℕ}
    {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)} {o : Fin n ≃ Fin n}
    {e : Fin n ↪ Fin m} {i : Fin n} {j : Fin m}
    (hSat : IsSaturatedOrder G d o) (hi : d ≤ i.val)
    (hClique : G.IsClique (backNeighbors G o i : Set (Fin n)))
    (hRow : backNeighbors J (Equiv.refl _) j = (backNeighbors G o i).map e)
    (hAdj : ∀ ⦃v w⦄, G.Adj v w → J.Adj (e v) (e w)) :
    (backNeighbors J (Equiv.refl _) j).card = d ∧
      J.IsClique (backNeighbors J (Equiv.refl _) j : Set (Fin m)) := by
  rw [hRow]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_map, hSat i, min_eq_left hi]
  · intro v hv w hw hne
    have hvMap : v ∈ (backNeighbors G o i).map e := hv
    have hwMap : w ∈ (backNeighbors G o i).map e := hw
    obtain ⟨v', hvBack, rfl⟩ := Finset.mem_map.mp hvMap
    obtain ⟨w', hwBack, rfl⟩ := Finset.mem_map.mp hwMap
    exact hAdj (hClique hvBack hwBack (fun h => hne (congrArg e h)))

private theorem seed_backNeighbors_eq_earlierVertices {d n m : ℕ}
    {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
    {o : Fin n ≃ Fin n} {e : Fin n ↪ Fin m}
    (hd : d ≤ n) (hSat : IsSaturatedOrder G d o)
    (hPosition : ∀ i : Fin n, (e (o i)).val = i.val)
    (hAdj : ∀ ⦃v w⦄, G.Adj v w → J.Adj (e v) (e w))
    (v : Fin m) (hv : v.val < d) :
    backNeighbors J (Equiv.refl _) v = earlierVertices (Equiv.refl _) v := by
  ext w
  simp only [mem_backNeighbors, mem_earlierVertices, Equiv.refl_apply, Equiv.refl_symm]
  refine ⟨And.right, fun hlt => ⟨?_, hlt⟩⟩
  have hw : w.val < v.val := Fin.lt_def.mp hlt
  let i : Fin n := ⟨v.val, hv.trans_le hd⟩
  let j : Fin n := ⟨w.val, hw.trans (hv.trans_le hd)⟩
  have hj : o j ∈ backNeighbors G o i := by
    rw [hSat.backNeighbors_eq_earlierVertices (i := i) hv.le,
      mem_earlierVertices, o.symm_apply_apply]
    exact Fin.lt_def.mpr hw
  have hadj : J.Adj (e (o i)) (e (o j)) := hAdj (mem_backNeighbors.mp hj).1
  have hvi : e (o i) = v := Fin.ext (hPosition i)
  have hwj : e (o j) = w := Fin.ext (hPosition j)
  simpa only [hvi, hwj] using hadj

private theorem mem_degreeWindow_of_neighborSet_image {V U : Type*}
    [Fintype V] [Fintype U] {G : SimpleGraph V} {J : SimpleGraph U}
    {e : V ↪ U} {u : V} {v : U} {k a : ℕ}
    (hNeighbors : J.neighborSet v = e '' G.neighborSet u)
    (hv : v ∈ J.degreeWindow k a) : u ∈ G.degreeWindow k a := by
  -- Set cardinality avoids identifying the Decidable instances used by the neighbor finsets.
  have hDegree : J.degree v = G.degree u := calc
    J.degree v = (J.neighborSet v).ncard := (J.ncard_neighborSet v).symm
    _ = (e '' G.neighborSet u).ncard := congrArg Set.ncard hNeighbors
    _ = (G.neighborSet u).ncard := Set.ncard_image_of_injective _ e.injective
    _ = G.degree u := G.ncard_neighborSet u
  unfold SimpleGraph.degreeWindow at hv ⊢
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
  rw [← hDegree]
  exact (Finset.mem_filter.mp hv).2

private theorem card_degreeWindow_le_add_of_nonseed_neighbors {d n p m : ℕ}
    (hd : d ≤ m) {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin p)}
    {J : SimpleGraph (Fin m)} {e : Fin n ↪ Fin m} {f : Fin p ↪ Fin m}
    (hMatch : ∀ v : Fin m, d ≤ v.val →
      (∃ u : Fin n, e u = v ∧ J.neighborSet v = e '' G.neighborSet u) ∨
      (∃ u : Fin p, f u = v ∧ J.neighborSet v = f '' H.neighborSet u))
    (k a : ℕ) :
    (J.degreeWindow k a).card ≤ (G.degreeWindow k a).card + (H.degreeWindow k a).card + d := by
  let seed : Fin d ↪ Fin m := Fin.castLEEmb hd
  let seeds := (Finset.univ : Finset (Fin d)).map seed
  let leftWindow := (G.degreeWindow k a).map e
  let rightWindow := (H.degreeWindow k a).map f
  have hCover : J.degreeWindow k a ⊆ (leftWindow ∪ rightWindow) ∪ seeds := by
    intro v hv
    by_cases h : d ≤ v.val
    · apply Finset.mem_union_left
      rcases hMatch v h with ⟨u, hu, hNeighbors⟩ | ⟨u, hu, hNeighbors⟩
      · apply Finset.mem_union_left
        change v ∈ (G.degreeWindow k a).map e
        have hWindow : u ∈ G.degreeWindow k a :=
          mem_degreeWindow_of_neighborSet_image (e := e) hNeighbors hv
        exact Finset.mem_map.mpr ⟨u, hWindow, hu⟩
      · apply Finset.mem_union_right
        change v ∈ (H.degreeWindow k a).map f
        have hWindow : u ∈ H.degreeWindow k a :=
          mem_degreeWindow_of_neighborSet_image (e := f) hNeighbors hv
        exact Finset.mem_map.mpr ⟨u, hWindow, hu⟩
    · apply Finset.mem_union_right
      let u : Fin d := ⟨v.val, lt_of_not_ge h⟩
      change v ∈ (Finset.univ : Finset (Fin d)).map seed
      exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, Fin.ext rfl⟩
  calc
    (J.degreeWindow k a).card ≤ ((leftWindow ∪ rightWindow) ∪ seeds).card :=
      Finset.card_le_card hCover
    _ ≤ (leftWindow ∪ rightWindow).card + seeds.card := Finset.card_union_le _ _
    _ ≤ leftWindow.card + rightWindow.card + seeds.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by simp only [leftWindow, rightWindow, seeds, Finset.card_map, Finset.card_fin]

/-- The second tree uses the common seed positions and appends its other vertices
after all positions of the first tree. -/
private def rightPosition (d L R : ℕ) : Fin (d + R) ↪ Fin (d + L + R) where
  toFun i := (⟨if i.val < d then i.val else L + i.val, by
    have hi := i.isLt
    split <;> omega⟩ : Fin (d + L + R))
  inj' := by
    intro i j hij
    apply Fin.ext
    have h : (if i.val < d then i.val else L + i.val) =
        (if j.val < d then j.val else L + j.val) := congrArg Fin.val hij
    by_cases hi : i.val < d <;> by_cases hj : j.val < d <;> simp [hi, hj] at h <;> omega

private theorem rightPosition_val (d L R : ℕ) (i : Fin (d + R)) :
    (rightPosition d L R i).val = if i.val < d then i.val else L + i.val := rfl

private theorem rightPosition_strictMono (d L R : ℕ) :
    StrictMono (rightPosition d L R) := by
  intro i j hij
  change i.val < j.val at hij
  change (rightPosition d L R i).val < (rightPosition d L R j).val
  simp only [rightPosition_val]
  by_cases hi : i.val < d <;> by_cases hj : j.val < d <;> simp [hi, hj] <;> omega

/-- Glue the ordered trees along their first `d` vertices. Each window in the
union is covered by the two original windows and the common seeds. -/
private theorem exists_glued_dTree {d L R : ℕ}
    {G : SimpleGraph (Fin (d + L))} {H : SimpleGraph (Fin (d + R))}
    (hG : IsDTree G d) (hH : IsDTree H d) :
    ∃ J : SimpleGraph (Fin (d + L + R)), IsDTree J d ∧
      ∀ k a : ℕ, (J.degreeWindow k a).card ≤ (G.degreeWindow k a).card +
        (H.degreeWindow k a).card + d := by
  obtain ⟨hdG, oG, hSatG, hCliqueG⟩ := hG
  obtain ⟨_, oH, hSatH, hCliqueH⟩ := hH
  have hdJ : d ≤ d + L + R := hdG.trans (Nat.le_add_right (d + L) R)
  let left : Fin (d + L) ↪ Fin (d + L + R) := Fin.castAddEmb R
  let right : Fin (d + R) ↪ Fin (d + L + R) := rightPosition d L R
  -- Both maps send starting-clique vertex i to position i.
  let eG : Fin (d + L) ↪ Fin (d + L + R) := oG.symm.toEmbedding.trans left
  let eH : Fin (d + R) ↪ Fin (d + L + R) := oH.symm.toEmbedding.trans right
  let J : SimpleGraph (Fin (d + L + R)) := G.map eG ⊔ H.map eH
  have hLeft (i : Fin (d + L)) : eG (oG i) = left i :=
    congrArg left (oG.symm_apply_apply i)
  have hRight (i : Fin (d + R)) : eH (oH i) = right i :=
    congrArg right (oH.symm_apply_apply i)
  have hAdjG : ∀ ⦃v w : Fin (d + L)⦄, G.Adj v w → J.Adj (eG v) (eG w) := by
    intro v w h
    exact (SimpleGraph.sup_adj (G.map eG) (H.map eH) (eG v) (eG w)).mpr
      (Or.inl ((SimpleGraph.map_adj_apply (G := G) (f := eG)).mpr h))
  have hAdjH : ∀ ⦃v w : Fin (d + R)⦄, H.Adj v w → J.Adj (eH v) (eH w) := by
    intro v w h
    exact (SimpleGraph.sup_adj (G.map eG) (H.map eH) (eH v) (eH w)).mpr
      (Or.inr ((SimpleGraph.map_adj_apply (G := H) (f := eH)).mpr h))
  have hNeighborsG (i : Fin (d + L)) (hi : d ≤ i.val) :
      J.neighborSet (eG (oG i)) = eG '' G.neighborSet (oG i) := by
    have hAbsent : eG (oG i) ∉ Set.range eH := by
      rw [hLeft i]
      rintro ⟨w, hw⟩
      have heq : (rightPosition d L R (oH.symm w)).val = i.val := congrArg Fin.val hw
      rw [rightPosition_val] at heq
      have hBound := i.isLt
      split at heq <;> omega
    exact neighborSet_sup_map_of_notMem_range G H eG eH (oG i) hAbsent
  have hNeighborsH (i : Fin (d + R)) (hi : d ≤ i.val) :
      J.neighborSet (eH (oH i)) = eH '' H.neighborSet (oH i) := by
    have hAbsent : eH (oH i) ∉ Set.range eG := by
      rw [hRight i]
      rintro ⟨w, hw⟩
      have heq : (oG.symm w).val = (rightPosition d L R i).val := congrArg Fin.val hw
      rw [rightPosition_val, ite_eq_right (Nat.not_lt_of_ge hi)] at heq
      have hBound := (oG.symm w).isLt
      omega
    rw [show J = H.map eH ⊔ G.map eG from sup_comm _ _]
    exact neighborSet_sup_map_of_notMem_range H G eH eG (oH i) hAbsent
  have hNonseed (v : Fin (d + L + R)) (hv : d ≤ v.val) :
      (∃ i : Fin (d + L), d ≤ i.val ∧ eG (oG i) = v) ∨
      (∃ i : Fin (d + R), d ≤ i.val ∧ eH (oH i) = v) := by
    by_cases h : v.val < d + L
    · let i : Fin (d + L) := ⟨v.val, h⟩
      exact Or.inl ⟨i, hv, (hLeft i).trans (Fin.ext rfl)⟩
    · have hBound := v.isLt
      let i : Fin (d + R) := ⟨v.val - L, by omega⟩
      have hi : d ≤ i.val := by
        change d ≤ v.val - L
        omega
      refine Or.inr ⟨i, hi, (hRight i).trans (Fin.ext ?_)⟩
      change (rightPosition d L R i).val = v.val
      rw [rightPosition_val, ite_eq_right (Nat.not_lt_of_ge hi)]
      change L + (v.val - L) = v.val
      omega
  have hRows (v : Fin (d + L + R)) (hv : d ≤ v.val) :
      (backNeighbors J (Equiv.refl _) v).card = d ∧
        J.IsClique (backNeighbors J (Equiv.refl _) v : Set (Fin (d + L + R))) := by
    rcases hNonseed v hv with ⟨i, hi, hPos⟩ | ⟨i, hi, hPos⟩
    · have hEarlier (w : Fin (d + L)) : eG w < eG (oG i) ↔ oG.symm w < i := by
        rw [hLeft i]
        change (oG.symm w).val < i.val ↔ oG.symm w < i
        exact Fin.lt_def.symm
      have hRow : backNeighbors J (Equiv.refl _) (eG (oG i)) = (backNeighbors G oG i).map eG :=
        backNeighbors_eq_map_of_neighborSet (J := J) (G := G) (e := eG) (o := oG) (i := i)
          (hNeighborsG i hi) hEarlier
      rw [← hPos]
      exact card_and_clique_of_mapped_row (J := J) hSatG hi (hCliqueG i hi) hRow hAdjG
    · have hEarlier (w : Fin (d + R)) : eH w < eH (oH i) ↔ oH.symm w < i := by
        rw [hRight i]
        change rightPosition d L R (oH.symm w) < rightPosition d L R i ↔ oH.symm w < i
        exact (rightPosition_strictMono d L R).lt_iff_lt
      have hRow : backNeighbors J (Equiv.refl _) (eH (oH i)) = (backNeighbors H oH i).map eH :=
        backNeighbors_eq_map_of_neighborSet (J := J) (G := H) (e := eH) (o := oH) (i := i)
          (hNeighborsH i hi) hEarlier
      rw [← hPos]
      exact card_and_clique_of_mapped_row (J := J) hSatH hi (hCliqueH i hi) hRow hAdjH
  have hLeftPosition (i : Fin (d + L)) : (eG (oG i)).val = i.val :=
    congrArg Fin.val (hLeft i)
  have hSatJ : IsSaturatedOrder J d (Equiv.refl (Fin (d + L + R))) := by
    intro v
    by_cases hv : d ≤ v.val
    · rw [(hRows v hv).1, min_eq_left hv]
    · have hRow :
          backNeighbors J (Equiv.refl _) v = earlierVertices (Equiv.refl _) v :=
        seed_backNeighbors_eq_earlierVertices (J := J) (e := eG) hdG hSatG
          hLeftPosition hAdjG v (lt_of_not_ge hv)
      rw [hRow, card_earlierVertices, min_eq_right (lt_of_not_ge hv).le]
  have hMatch (v : Fin (d + L + R)) (hv : d ≤ v.val) :
      (∃ u : Fin (d + L), eG u = v ∧ J.neighborSet v = eG '' G.neighborSet u) ∨
      (∃ u : Fin (d + R), eH u = v ∧ J.neighborSet v = eH '' H.neighborSet u) := by
    rcases hNonseed v hv with ⟨i, hi, hPos⟩ | ⟨i, hi, hPos⟩
    · refine Or.inl ⟨oG i, hPos, ?_⟩
      rw [← hPos]
      exact hNeighborsG i hi
    · refine Or.inr ⟨oH i, hPos, ?_⟩
      rw [← hPos]
      exact hNeighborsH i hi
  have hTree : IsDTree J d :=
    ⟨hdJ, Equiv.refl (Fin (d + L + R)), hSatJ, fun v hv => (hRows v hv).2⟩
  exact ⟨J, hTree,
    card_degreeWindow_le_add_of_nonseed_neighbors (J := J) (e := eG) (f := eH) hdJ hMatch⟩

/-- The optimal spread under gluing is subadditive up to the number of seeds. -/
private theorem mt_add_le (d L R k : ℕ) :
    MT (d + L + R) d k ≤ MT (d + L) d k + MT (d + R) d k + d := by
  obtain ⟨G, hG, hMinG⟩ := exists_minimal_dTree (Nat.le_add_right d L) k
  obtain ⟨H, hH, hMinH⟩ := exists_minimal_dTree (Nat.le_add_right d R) k
  obtain ⟨J, hJ, hWindow⟩ := exists_glued_dTree (d := d) (L := L) (R := R) hG hH
  apply (mt_le_degreeSpread hJ k).trans
  rw [← hMinG, ← hMinH]
  apply (SimpleGraph.degreeSpread_le_iff (G := J) (k := k)).mpr
  intro a
  exact (hWindow k a).trans (Nat.add_le_add_right
    (Nat.add_le_add (G.card_degreeWindow_le_degreeSpread k a)
      (H.card_degreeWindow_le_degreeSpread k a)) d)

/-- The normalized optimal spreads over `d`-trees and maximal `d`-degenerate
graphs converge to the same real number. -/
theorem exists_normalized_limits {d : ℕ} (k : ℕ) :
    ∃ c : ℝ,
      Tendsto (fun n : ℕ => (MT n d k : ℝ) / n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (MD n d k : ℝ) / n) atTop (𝓝 c) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hRatio : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
      refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      exact (div_self hn').symm
    refine ⟨1, ?_, ?_⟩
    · exact hRatio.congr fun n => by
        rw [(mt_md_zero n k).1]
    · exact hRatio.congr fun n => by
        rw [(mt_md_zero n k).2]
  · exact exists_normalized_limits_of_gluing (Nat.pos_of_ne_zero hd) k
      (fun L R _ _ => mt_add_le d L R k)

end CaroZarb

end NormalizedLimits
