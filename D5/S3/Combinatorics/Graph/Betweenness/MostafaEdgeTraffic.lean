/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Compare native geodesic traffic along a bypassed degree-two chain. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaPerfectReversal

/-! Fractions of shortest walks give an edge traffic comparison along
a degree-two chain with a bypass. -/

open SimpleGraph Finset MostafaGeometry
open scoped BigOperators Sym2

namespace MostafaSpearmanGraph

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The exact fraction of shortest walks from s to t that traverse e. -/
private def edgeFraction (e : Sym2 V) (s t : V) : ℚ := by
  classical
  let paths := geodesics G s t
  exact ((paths.filter fun p => e ∈ p.edges).card : ℚ) / paths.card

/-- The exact fraction of shortest walks from x to t with first step x to y. -/
private def firstEdgeFraction (x y t : V) : ℚ := by
  classical
  let paths := geodesics G x t
  exact ((paths.filter fun p => ¬p.Nil ∧ p.snd = y).card : ℚ) / paths.card

private theorem edgeFraction_swap (e : Sym2 V) (a b : V) :
    edgeFraction G e a b = edgeFraction G e b a := by
  classical
  have hrev (p : G.Walk a b) :
      p.reverse ∈ geodesics G b a ↔ p ∈ geodesics G a b := by
    simp only [mem_geodesics, Walk.length_reverse, dist_comm (G := G) (u := b) (v := a)]
  have hrev' (p : G.Walk b a) :
      p.reverse ∈ geodesics G a b ↔ p ∈ geodesics G b a := by
    simpa only [Walk.reverse_reverse] using (hrev p.reverse).symm
  have hden : (geodesics G a b).card = (geodesics G b a).card :=
    card_bij' (fun p _ => p.reverse) (fun p _ => p.reverse)
      (fun p hp => (hrev p).mpr hp) (fun p hp => (hrev' p).mpr hp)
      (fun p _ => p.reverse_reverse) (fun p _ => p.reverse_reverse)
  have hnum : ((geodesics G a b).filter fun p => e ∈ p.edges).card =
      ((geodesics G b a).filter fun p => e ∈ p.edges).card := by
    refine card_bij' (fun p _ => p.reverse) (fun p _ => p.reverse) ?_ ?_
      (fun p _ => p.reverse_reverse) (fun p _ => p.reverse_reverse)
    · intro p hp
      simpa only [mem_filter, hrev, Walk.edges_reverse, List.mem_reverse] using hp
    · intro p hp
      simpa only [mem_filter, hrev', Walk.edges_reverse, List.mem_reverse] using hp
  unfold edgeFraction
  dsimp only
  rw [hnum, hden]

private def unorderedPairs (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact S.sym2.filter fun e => ¬e.IsDiag

omit [Fintype V] in
private theorem mem_unorderedPairs {S : Finset V} {a b : V} :
    s(a, b) ∈ unorderedPairs S ↔ a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  simp only [unorderedPairs, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc]

private def unorderedEdgeFraction (e : Sym2 V) : Sym2 V → ℚ :=
  Sym2.lift ⟨edgeFraction G e, edgeFraction_swap G e⟩

private def unorderedVertexFraction (x : V) : Sym2 V → ℚ := by
  classical
  exact Sym2.lift ⟨pathFraction G x, pathFraction_swap (G := G) x⟩

/-- The edge score sums once per unordered pair of distinct endpoints. -/
private def edgeBetweenness (e : Sym2 V) : ℚ :=
  ∑ p ∈ unorderedPairs univ, unorderedEdgeFraction G e p

/-- The traffic oriented from x along xy, summed once per target other than x. -/
private def firstEdgeTraffic (x y : V) : ℚ := by
  classical
  exact ∑ t ∈ univ.erase x, firstEdgeFraction G x y t

private theorem edgeFraction_at_start (x y t : V) :
    edgeFraction G s(x, y) x t = firstEdgeFraction G x y t := by
  classical
  have hfilter : ((geodesics G x t).filter fun p => s(x, y) ∈ p.edges) =
      ((geodesics G x t).filter fun p => ¬p.Nil ∧ p.snd = y) := by
    apply filter_congr
    intro p hp
    rw [(p.isPath_of_length_eq_dist (mem_geodesics.mp hp)).mk_start_mem_edges_iff]
    exact ⟨fun ⟨h, hn⟩ => ⟨hn, h.symm⟩, fun ⟨hn, h⟩ => ⟨h.symm, hn⟩⟩
  unfold edgeFraction firstEdgeFraction
  dsimp only
  rw [hfilter]

/-- Partition the edge score into pairs away from x and pairs incident to x. -/
private theorem edgeBetweenness_eq_sum_away_add_firstEdgeTraffic (x y : V) :
    letI : DecidableEq V := Classical.decEq V
    edgeBetweenness G s(x, y) =
      (∑ p ∈ unorderedPairs (univ.erase x), unorderedEdgeFraction G s(x, y) p) +
        firstEdgeTraffic G x y := by
  classical
  let incident := (univ.erase x).image (fun t => s(x, t))
  have hpartition : unorderedPairs (univ : Finset V) =
      unorderedPairs (univ.erase x) ∪ incident := by
    ext p
    induction p using Sym2.ind with
    | _ a b =>
      simp only [mem_unorderedPairs, mem_union, mem_univ, true_and, mem_erase, incident,
        mem_image, and_true, Sym2.eq_iff]
      constructor
      · intro hab
        by_cases ha : a = x
        · subst a
          exact Or.inr ⟨b, hab.symm, Or.inl ⟨rfl, rfl⟩⟩
        by_cases hb : b = x
        · subst b
          exact Or.inr ⟨a, hab, Or.inr ⟨rfl, rfl⟩⟩
        exact Or.inl ⟨ha, hb, hab⟩
      · rintro (⟨_, _, hab⟩ | ⟨t, ht, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
        · exact hab
        · exact ht.symm
        · exact ht
  have hdisjoint : Disjoint (unorderedPairs (univ.erase x)) incident := by
    rw [Finset.disjoint_left]
    intro p hp hi
    obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    exact (mem_erase.mp (mem_unorderedPairs.mp hp).1).1 rfl
  rw [edgeBetweenness, hpartition, sum_union hdisjoint]
  congr 1
  change (∑ p ∈ (univ.erase x).image (fun t => s(x, t)), unorderedEdgeFraction G s(x, y) p) = _
  rw [sum_image (fun _ _ _ _ h => Sym2.congr_right.mp h), firstEdgeTraffic]
  exact sum_congr rfl fun t _ => edgeFraction_at_start G x y t

private theorem edgeFraction_le_pathFraction (x y a b : V) :
    letI : DecidableEq V := Classical.decEq V
    edgeFraction G s(x, y) a b ≤ pathFraction G x a b := by
  classical
  unfold edgeFraction pathFraction throughCount
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : ((geodesics G a b).filter fun p => s(x, y) ∈ p.edges) ⊆
      ((geodesics G a b).filter fun p => x ∈ p.support) := by
    intro p hp
    obtain ⟨hgeo, he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hgeo, p.fst_mem_support_of_mem_edges he⟩
  exact_mod_cast card_le_card hsub

omit [Fintype V] [DecidableRel G.Adj] in
/-- At an internal vertex a simple path uses exactly its predecessor and successor. -/
private theorem exists_path_neighbors {x a b : V} (ha : a ≠ x) (hb : b ≠ x)
    {p : G.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) :
    ∃ l r : V, l ≠ r ∧ ∀ y : V, s(x, y) ∈ p.edges ↔ y = l ∨ y = r := by
  obtain ⟨i, hi, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hi0 : 0 < i := by
    by_contra! h
    have hi' : i = 0 := Nat.eq_zero_of_le_zero h
    exact ha (by simpa [hi'] using hi)
  have hiL : i < p.length := by
    refine lt_of_le_of_ne hlen fun h => hb ?_
    simpa [h] using hi
  have hstep : i - 1 + 1 = i := by omega
  let l := p.getVert (i - 1)
  let r := p.getVert (i + 1)
  have hlr : l ≠ r := by
    intro he
    have h := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
      (show i + 1 ≤ p.length by omega) he
    omega
  have hleft : s(x, l) ∈ p.edges :=
    p.mk_mem_edges_iff_exists.mpr ⟨i - 1, by omega, by rw [hstep, hi, Sym2.eq_swap]⟩
  have hright : s(x, r) ∈ p.edges :=
    p.mk_mem_edges_iff_exists.mpr ⟨i, hiL, by rw [hi]⟩
  refine ⟨l, r, hlr, fun y => ⟨?_, ?_⟩⟩
  · intro he
    obtain ⟨j, hj, heq⟩ := p.mk_mem_edges_iff_exists.mp he
    rcases Sym2.eq_iff.mp heq with ⟨hxj, hyj⟩ | ⟨hyj, hxj⟩
    · have hji : j = i := hp.getVert_injOn hj.le hlen (hxj.trans hi.symm)
      exact Or.inr (by simpa only [hji, r] using hyj.symm)
    · have hji : j + 1 = i :=
        hp.getVert_injOn (Nat.succ_le_of_lt hj) hlen (hxj.trans hi.symm)
      have hj' : j = i - 1 := by omega
      exact Or.inl (by simpa only [hj', l] using hyj.symm)
  · rintro (rfl | rfl)
    · exact hleft
    · exact hright

private theorem neighborFinset_eq_pair {x l r : V} (hd : G.degree x = 2)
    (hl : G.Adj x l) (hr : G.Adj x r) (hlr : l ≠ r) :
    letI : DecidableEq V := Classical.decEq V
    G.neighborFinset x = {l, r} := by
  classical
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    rcases mem_insert.mp hz with h | h
    · exact (G.mem_neighborFinset x z).mpr (h.symm ▸ hl)
    · exact (G.mem_neighborFinset x z).mpr ((mem_singleton.mp h).symm ▸ hr)
  · simp [hlr, hd]

/-- At degree two, a simple path through x as an internal vertex uses every incident edge. -/
private theorem mem_edges_of_degree_two {x y a b : V} (hxy : G.Adj x y) (hd : G.degree x = 2)
    (ha : a ≠ x) (hb : b ≠ x) {p : G.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) :
    s(x, y) ∈ p.edges := by
  classical
  obtain ⟨l, r, hlr, hpath⟩ := exists_path_neighbors G ha hb hp hx
  have hneighbors := neighborFinset_eq_pair G hd
    (p.adj_of_mem_edges ((hpath l).mpr (Or.inl rfl)))
    (p.adj_of_mem_edges ((hpath r).mpr (Or.inr rfl))) hlr
  have hy : y ∈ ({l, r} : Finset V) := hneighbors ▸ (G.mem_neighborFinset x y).mpr hxy
  exact (hpath y).mpr ((mem_insert.mp hy).imp_right mem_singleton.mp)

private theorem edgeFraction_eq_pathFraction_of_degree_two {x y a b : V}
    (hxy : G.Adj x y) (hd : G.degree x = 2) (ha : a ≠ x) (hb : b ≠ x) :
    letI : DecidableEq V := Classical.decEq V
    edgeFraction G s(x, y) a b = pathFraction G x a b := by
  classical
  have hfilter : ((geodesics G a b).filter fun p => s(x, y) ∈ p.edges) =
      ((geodesics G a b).filter fun p => x ∈ p.support) := by
    apply filter_congr
    intro p hp
    exact ⟨p.fst_mem_support_of_mem_edges, mem_edges_of_degree_two G hxy hd ha hb
      (p.isPath_of_length_eq_dist (mem_geodesics.mp hp))⟩
  unfold edgeFraction pathFraction throughCount
  dsimp only
  rw [hfilter]

/-- Edge betweenness is at most the vertex score plus the first-edge traffic. -/
private theorem edgeBetweenness_le_betweenness_add_firstEdgeTraffic (x y : V) :
    edgeBetweenness G s(x, y) ≤ betweenness G x + firstEdgeTraffic G x y := by
  classical
  rw [edgeBetweenness_eq_sum_away_add_firstEdgeTraffic]
  rw [add_le_add_iff_right]
  change _ ≤ ∑ p ∈ unorderedPairs (univ.erase x), unorderedVertexFraction G x p
  apply sum_le_sum
  intro p _
  induction p using Sym2.ind with
  | _ a b => exact edgeFraction_le_pathFraction G x y a b

/-- At a degree-two endpoint, edge betweenness equals the vertex score plus its traffic. -/
private theorem edgeBetweenness_eq_betweenness_add_firstEdgeTraffic_of_degree_two {x y : V}
    (hxy : G.Adj x y) (hd : G.degree x = 2) :
    edgeBetweenness G s(x, y) = betweenness G x + firstEdgeTraffic G x y := by
  classical
  rw [edgeBetweenness_eq_sum_away_add_firstEdgeTraffic]
  congr 1
  change _ = ∑ p ∈ unorderedPairs (univ.erase x), unorderedVertexFraction G x p
  apply sum_congr rfl
  intro p hp
  induction p using Sym2.ind with
  | _ a b =>
    obtain ⟨ha, hb, _⟩ := mem_unorderedPairs.mp hp
    exact edgeFraction_eq_pathFraction_of_degree_two G hxy hd
      (mem_erase.mp ha).1 (mem_erase.mp hb).1

/-- Across an edge into a degree-two vertex, the traffic difference is bounded by the
difference of the original vertex scores. -/
private theorem firstEdgeTraffic_sub_le_betweenness_sub_of_degree_two {x y : V}
    (hxy : G.Adj x y) (hd : G.degree y = 2) :
    firstEdgeTraffic G y x - firstEdgeTraffic G x y ≤ betweenness G x - betweenness G y := by
  have h := edgeBetweenness_le_betweenness_add_firstEdgeTraffic G x y
  rw [Sym2.eq_swap,
    edgeBetweenness_eq_betweenness_add_firstEdgeTraffic_of_degree_two G hxy.symm hd] at h
  linarith

/-- For a reachable target distinct from x, the first-step fractions over the neighbors of x
sum to one. -/
private theorem sum_firstEdgeFraction_eq_one {x t : V} (hne : x ≠ t) (hr : G.Reachable x t) :
    ∑ y ∈ G.neighborFinset x, firstEdgeFraction G x y t = 1 := by
  classical
  let paths := geodesics G x t
  have hnil (p : G.Walk x t) : ¬p.Nil := Walk.not_nil_of_ne hne
  have hmap : (paths : Set (G.Walk x t)).MapsTo Walk.snd (G.neighborFinset x) :=
    fun p _ => (G.mem_neighborFinset x p.snd).mpr (p.adj_snd (hnil p))
  have hpartition : paths.card =
      ∑ y ∈ G.neighborFinset x, (paths.filter fun p => p.snd = y).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hcounts : (∑ y ∈ G.neighborFinset x,
      ((paths.filter fun p => p.snd = y).card : ℚ)) = (paths.card : ℚ) := by
    exact_mod_cast hpartition.symm
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hpos : 0 < paths.card := card_pos.mpr ⟨p, mem_geodesics.mpr hp⟩
  have hden : (paths.card : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hfilter (y : V) : (paths.filter fun p => ¬p.Nil ∧ p.snd = y) =
      (paths.filter fun p => p.snd = y) :=
    filter_congr fun p _ => (and_iff_right (hnil p))
  change (∑ y ∈ G.neighborFinset x,
    ((paths.filter fun p => ¬p.Nil ∧ p.snd = y).card : ℚ) / paths.card) = 1
  simp only [hfilter, div_eq_mul_inv, ← sum_mul]
  change (∑ y ∈ G.neighborFinset x, ((paths.filter fun p => p.snd = y).card : ℚ)) *
    (paths.card : ℚ)⁻¹ = 1
  rw [hcounts, mul_inv_cancel₀ hden]

/-- In a connected graph the total outgoing first-edge traffic at x counts all other vertices. -/
private theorem sum_firstEdgeTraffic_eq_card_sub_one (hG : G.Connected) (x : V) :
    ∑ y ∈ G.neighborFinset x, firstEdgeTraffic G x y = (Fintype.card V : ℚ) - 1 := by
  classical
  simp only [firstEdgeTraffic]
  rw [sum_comm]
  have hpoint : ∀ t ∈ univ.erase x, (∑ y ∈ G.neighborFinset x, firstEdgeFraction G x y t) = 1 :=
    fun t ht => sum_firstEdgeFraction_eq_one G (mem_erase.mp ht).1.symm (hG x t)
  rw [sum_congr rfl hpoint]
  simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ x), card_univ]
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [Nat.cast_sub hcard, Nat.cast_one]

/-- At a degree-two vertex the two outgoing traffic values are complementary. -/
private theorem firstEdgeTraffic_add_eq_card_sub_one_of_degree_two (hG : G.Connected)
    {x y z : V} (hd : G.degree x = 2) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) :
    firstEdgeTraffic G x y + firstEdgeTraffic G x z = (Fintype.card V : ℚ) - 1 := by
  classical
  have hn := neighborFinset_eq_pair G hd hxy hxz hyz
  have hsum := sum_firstEdgeTraffic_eq_card_sub_one G hG x
  simpa [hn, hyz] using hsum

/-- With the original simultaneous reversal hypotheses, the high-to-low traffic exceeds
the low-to-high traffic along an edge whose low endpoint has degree two. -/
private theorem firstEdgeTraffic_lt_of_reverses_of_degree_two [LinearOrder V]
    (hrev : MostafaPerfectReversal.Reverses G) {x y : V}
    (hxy : G.Adj x y) (hd : G.degree y = 2) (hlt : G.degree y < G.degree x) :
    firstEdgeTraffic G y x < firstEdgeTraffic G x y := by
  obtain ⟨_, _, hpos, _, _, htau, _⟩ := hrev
  have hb := MostafaPerfectReversal.strict_cross_class
    (fun v => G.degree v) (betweenness G) hpos htau hlt
  have hq := firstEdgeTraffic_sub_le_betweenness_sub_of_degree_two G hxy hd
  linarith

/-- The forward traffic along a walk, including the traffic at the terminal vertex
in all directions except back along the last edge. -/
private def chainForwardTraffic {a b : V} (p : G.Walk a b) (i : ℕ) : ℚ :=
  if i < p.length then firstEdgeTraffic G (p.getVert i) (p.getVert (i + 1))
  else (Fintype.card V : ℚ) - 1 - firstEdgeTraffic G b p.penultimate

/-- A walk of length at least two whose degree-two boundary neighbors are strictly
lower in degree than its endpoints violates forward traffic monotonicity under reversal. -/
private theorem not_monotoneOn_chainForwardTraffic_of_reverses [LinearOrder V]
    (hG : G.Connected) (hrev : MostafaPerfectReversal.Reverses G)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hsnd : G.degree p.snd = 2) (hpen : G.degree p.penultimate = 2)
    (ha : G.degree p.snd < G.degree a) (hb : G.degree p.penultimate < G.degree b) :
    ¬ MonotoneOn (chainForwardTraffic G p) (Set.Iic p.length) := by
  intro hmono
  have hn : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hfirst := p.adj_snd hn
  have hlast := p.adj_penultimate hn
  have hltFirst := firstEdgeTraffic_lt_of_reverses_of_degree_two G hrev hfirst hsnd ha
  have hltLast := firstEdgeTraffic_lt_of_reverses_of_degree_two G hrev hlast.symm hpen hb
  have hne : a ≠ p.getVert 2 := by
    intro he
    have hidx := hp.getVert_injOn
      (show 0 ≤ p.length from Nat.zero_le _) (show 2 ≤ p.length from hlen)
      (by simpa only [Walk.getVert_zero] using he)
    omega
  have hadjNext : G.Adj p.snd (p.getVert 2) := p.adj_getVert_succ (i := 1) (by omega)
  have hsum := firstEdgeTraffic_add_eq_card_sub_one_of_degree_two G hG hsnd hfirst.symm hadjNext hne
  have h0 : chainForwardTraffic G p 0 = firstEdgeTraffic G a p.snd := by
    simp [chainForwardTraffic, show 0 < p.length by omega]
  have h1 : chainForwardTraffic G p 1 = firstEdgeTraffic G p.snd (p.getVert 2) := by
    simp [chainForwardTraffic, show 1 < p.length by omega]
  have hprev : chainForwardTraffic G p (p.length - 1) =
      firstEdgeTraffic G p.penultimate b := by
    simp [chainForwardTraffic, show p.length - 1 < p.length by omega,
      show p.length - 1 + 1 = p.length by omega]
  have hend : chainForwardTraffic G p p.length =
      (Fintype.card V : ℚ) - 1 - firstEdgeTraffic G b p.penultimate := by
    simp [chainForwardTraffic]
  have hleft := hmono (show (0 : ℕ) ≤ p.length from Nat.zero_le _)
    (show p.length - 1 ≤ p.length from Nat.sub_le _ _) (Nat.zero_le (p.length - 1))
  have hright := hmono (show (1 : ℕ) ≤ p.length by omega) (show p.length ≤ p.length from le_rfl)
    (show (1 : ℕ) ≤ p.length by omega)
  rw [h0, hprev] at hleft
  rw [h1, hend] at hright
  linarith

/-- The actual shortest-walk family with a specified first edge. -/
private def firstGeodesics (x y t : V) : Finset (G.Walk x t) := by
  classical
  exact (geodesics G x t).filter fun p => ¬p.Nil ∧ p.snd = y

private theorem mem_firstGeodesics {x y t : V} {p : G.Walk x t} :
    p ∈ firstGeodesics G x y t ↔
      p.length = G.dist x t ∧ ¬p.Nil ∧ p.snd = y := by
  classical
  simp [firstGeodesics, mem_geodesics]

private theorem firstEdgeFraction_eq_count (x y t : V) :
    letI : DecidableEq V := Classical.decEq V
    firstEdgeFraction G x y t =
      ((firstGeodesics G x y t).card : ℚ) / (geodesics G x t).card := by
  classical
  rfl

/-- Removing the first edge gives exactly the shortest walks from its other
endpoint when the distance drops by one. -/
private theorem firstGeodesics_eq_image_cons {x y t : V} (hxy : G.Adj x y)
    (h : G.dist x t = G.dist y t + 1) :
    letI : DecidableEq V := Classical.decEq V
    firstGeodesics G x y t =
      (geodesics G y t).image (fun p => Walk.cons hxy p) := by
  classical
  ext p
  rw [mem_firstGeodesics, mem_image]
  constructor
  · rintro ⟨hl, hn, hs⟩
    have hne : x ≠ t := fun he =>
      hn (Walk.length_eq_zero_iff.mp (by simpa [he] using hl))
    obtain ⟨z, hxz, r, rfl⟩ := Walk.exists_eq_cons_of_ne hne p
    have hz : z = y := by simpa using hs
    subst z
    exact ⟨r, mem_geodesics.mpr (by simp at hl; omega), rfl⟩
  · rintro ⟨r, hr, rfl⟩
    simp [mem_geodesics.mp hr, h]

private theorem firstGeodesics_card_of_dist {x y t : V} (hxy : G.Adj x y)
    (h : G.dist x t = G.dist y t + 1) :
    letI : DecidableEq V := Classical.decEq V
    (firstGeodesics G x y t).card = (geodesics G y t).card := by
  classical
  rw [firstGeodesics_eq_image_cons G hxy h, card_image_of_injective]
  intro p q hpq
  simpa using hpq

/-- A geodesic beginning with xy necessarily has a shortest suffix. -/
private theorem dist_eq_of_mem_firstGeodesics {x y t : V} {p : G.Walk x t}
    (hp : p ∈ firstGeodesics G x y t) :
    G.dist x t = G.dist y t + 1 := by
  classical
  obtain ⟨hl, hn, hs⟩ := mem_firstGeodesics G |>.mp hp
  have hne : x ≠ t := fun he =>
    hn (Walk.length_eq_zero_iff.mp (by simpa [he] using hl))
  obtain ⟨z, hxz, r, rfl⟩ := Walk.exists_eq_cons_of_ne hne p
  have hz : z = y := by simpa using hs
  subst z
  have hsub : r.IsSubwalk (Walk.cons hxz r) := by
    exact ⟨Walk.cons hxz Walk.nil, Walk.nil, by simp⟩
  have hr := length_eq_dist_of_subwalk hl hsub
  simpa [hr] using hl.symm

private theorem firstEdgeFraction_eq_zero_of_dist {x y t : V}
    (h : G.dist x t ≠ G.dist y t + 1) :
    firstEdgeFraction G x y t = 0 := by
  classical
  have he : firstGeodesics G x y t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact h (dist_eq_of_mem_firstGeodesics G hp)
  simp [firstEdgeFraction_eq_count, he]

private theorem firstEdgeFraction_le_one (hG : G.Connected) (x y t : V) :
    firstEdgeFraction G x y t ≤ 1 := by
  classical
  have hd : (0 : ℚ) < (geodesics G x t).card := by
    exact_mod_cast geodesics_card_pos hG x t
  rw [firstEdgeFraction_eq_count, div_le_iff₀ hd, one_mul]
  exact_mod_cast (card_filter_le _ _ : (firstGeodesics G x y t).card ≤
    (geodesics G x t).card)

private theorem firstEdgeFraction_self (x y : V) : firstEdgeFraction G x y x = 0 := by
  apply firstEdgeFraction_eq_zero_of_dist G
  simp

private theorem firstEdgeFraction_add_reverse_le_one (hG : G.Connected) (x y t : V) :
    firstEdgeFraction G x y t + firstEdgeFraction G y x t ≤ 1 := by
  by_cases h : G.dist x t = G.dist y t + 1
  · rw [firstEdgeFraction_eq_zero_of_dist G (x := y) (y := x) (t := t) (by omega), add_zero]
    exact firstEdgeFraction_le_one G hG x y t
  · rw [firstEdgeFraction_eq_zero_of_dist G h, zero_add]
    exact firstEdgeFraction_le_one G hG y x t

omit [Fintype V] [DecidableRel G.Adj] in
/-- Appending one edge to a shortest walk is injective. -/
private theorem concat_injective {x u v : V} (huv : G.Adj u v) :
    Function.Injective (fun p : G.Walk x u => p.concat huv) := by
  intro p q hpq
  apply Walk.ext_support
  have h := congrArg Walk.support hpq
  simpa [Walk.support_concat] using h

/-- The two families (prepend xy, append uv) inject disjointly into geodesics
from x to v under the displayed distance conditions. -/
private theorem geodesics_card_ge_add_of_cross {x y u v : V}
    (hxy : G.Adj x y) (huv : G.Adj u v)
    (hfirst : G.dist x v = G.dist y v + 1)
    (hlast : G.dist x v = G.dist x u + 1)
    (haway : G.dist x u ≠ G.dist y u + 1)
    (hpos : 0 < G.dist x u) :
    letI : DecidableEq V := Classical.decEq V
    (geodesics G y v).card + (geodesics G x u).card ≤
      (geodesics G x v).card := by
  classical
  let A := (geodesics G y v).image (fun p => Walk.cons hxy p)
  let B := (geodesics G x u).image (fun p => p.concat huv)
  have hA : A = firstGeodesics G x y v := (firstGeodesics_eq_image_cons G hxy hfirst).symm
  have hAsub : A ⊆ geodesics G x v := by
    rw [hA]
    exact filter_subset _ _
  have hBsub : B ⊆ geodesics G x v := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact mem_geodesics.mpr (by simp [mem_geodesics.mp hq, hlast])
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hpB
    have hqpos : 0 < q.length := by rw [mem_geodesics.mp hq]; exact hpos
    have hnq : ¬q.Nil := Walk.not_nil_iff_lt_length.mpr hqpos
    have hs : (q.concat huv).snd = q.snd := by
      change (q.concat huv).getVert 1 = q.getVert 1
      rw [Walk.concat_eq_append, Walk.getVert_append' q]
      simp [show 1 ≤ q.length by omega]
    rw [hA] at hpA
    obtain ⟨_, _, hs'⟩ := mem_firstGeodesics G |>.mp hpA
    exact haway (dist_eq_of_mem_firstGeodesics G
      (mem_firstGeodesics G |>.mpr ⟨mem_geodesics.mp hq, hnq, hs.symm.trans hs'⟩))
  have hcard := card_le_card (union_subset hAsub hBsub)
  rw [card_union_of_disjoint hd] at hcard
  rw [hA, firstGeodesics_card_of_dist G hxy hfirst] at hcard
  simpa [B, card_image_of_injective _ (concat_injective G huv)] using hcard

/-- At two adjacent antipodes of the oriented edge xy, their sum of opposing
fractions is at most one. The bound comes from the two disjoint injections. -/
private theorem firstEdgeFraction_cross_add_le_one (hG : G.Connected) {x y u v : V}
    (hxy : G.Adj x y) (huv : G.Adj u v) {k : ℕ} (hk : 0 < k)
    (hxu : G.dist x u = k + 1) (hyu : G.dist y u = k)
    (hxv : G.dist x v = k) (hyv : G.dist y v = k + 1) :
    firstEdgeFraction G x y u + firstEdgeFraction G y x v ≤ 1 := by
  classical
  have hA := geodesics_card_ge_add_of_cross G hxy huv.symm
    (x := x) (y := y) (u := v) (v := u) (by omega) (by omega) (by omega) (by omega)
  have hB := geodesics_card_ge_add_of_cross G hxy.symm huv
    (x := y) (y := x) (u := u) (v := v) (by omega) (by omega) (by omega) (by omega)
  let A : ℚ := (geodesics G y u).card
  let B : ℚ := (geodesics G x v).card
  have hApos : 0 < A := by dsimp [A]; exact_mod_cast geodesics_card_pos hG y u
  have hBpos : 0 < B := by dsimp [B]; exact_mod_cast geodesics_card_pos hG x v
  have hsumpos : 0 < A + B := by linarith
  have hdenA : A + B ≤ ((geodesics G x u).card : ℚ) := by dsimp [A, B]; exact_mod_cast hA
  have hdenB : A + B ≤ ((geodesics G y v).card : ℚ) := by
    rw [add_comm]
    dsimp [A, B]
    exact_mod_cast hB
  rw [firstEdgeFraction_eq_count, firstEdgeFraction_eq_count,
    firstGeodesics_card_of_dist G hxy (by omega),
    firstGeodesics_card_of_dist G hxy.symm (by omega)]
  change A / _ + B / _ ≤ 1
  calc
    _ ≤ A / (A + B) + B / (A + B) :=
      add_le_add
        (div_le_div_of_nonneg_left hApos.le hsumpos hdenA)
        (div_le_div_of_nonneg_left hBpos.le hsumpos hdenB)
    _ = 1 := by rw [← add_div, div_self hsumpos.ne']


/-- Self-target traffic vanishes, so a common summation domain may be used. -/
private theorem firstEdgeTraffic_eq_sum_univ (x y : V) :
    firstEdgeTraffic G x y = ∑ t : V, firstEdgeFraction G x y t := by
  classical
  unfold firstEdgeTraffic
  rw [← sum_erase_add univ _ (mem_univ x), firstEdgeFraction_self G x y, add_zero]

/-- An equidistant target saves one unit in the sum of opposing traffic. -/
private theorem traffic_add_reverse_le_of_equidistant (hG : G.Connected) {x y t : V}
    (h : G.dist x t = G.dist y t) :
    firstEdgeTraffic G x y + firstEdgeTraffic G y x ≤ (Fintype.card V : ℚ) - 1 := by
  classical
  let f : V → ℚ := fun u => firstEdgeFraction G x y u + firstEdgeFraction G y x u
  have ht : f t = 0 := by
    dsimp [f]
    rw [firstEdgeFraction_eq_zero_of_dist G (by omega),
      firstEdgeFraction_eq_zero_of_dist G (by omega), add_zero]
  rw [firstEdgeTraffic_eq_sum_univ G, firstEdgeTraffic_eq_sum_univ G, ← sum_add_distrib]
  change (∑ u : V, f u) ≤ _
  rw [← sum_erase_add univ f (mem_univ t), ht, add_zero]
  calc
    _ ≤ ∑ _u ∈ (univ : Finset V).erase t, (1 : ℚ) :=
      sum_le_sum fun u _ => firstEdgeFraction_add_reverse_le_one G hG x y u
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ t), card_univ]
      rw [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨t⟩), Nat.cast_one]

/-- Two adjacent antipodal targets together save one unit in the opposing
traffic sum, by the exact shortest-walk family inequality. -/
private theorem traffic_add_reverse_le_of_cross (hG : G.Connected) {x y u v : V}
    (hxy : G.Adj x y) (huv : G.Adj u v) {k : ℕ} (hk : 0 < k)
    (hxu : G.dist x u = k + 1) (hyu : G.dist y u = k)
    (hxv : G.dist x v = k) (hyv : G.dist y v = k + 1) :
    firstEdgeTraffic G x y + firstEdgeTraffic G y x ≤ (Fintype.card V : ℚ) - 1 := by
  classical
  let f : V → ℚ := fun t => firstEdgeFraction G x y t + firstEdgeFraction G y x t
  have hsum : f u + f v ≤ 1 := by
    dsimp [f]
    rw [firstEdgeFraction_eq_zero_of_dist G (x := y) (y := x) (t := u) (by omega),
      firstEdgeFraction_eq_zero_of_dist G (x := x) (y := y) (t := v) (by omega),
      add_zero, zero_add]
    exact firstEdgeFraction_cross_add_le_one G hG hxy huv hk hxu hyu hxv hyv
  have hv : v ∈ (univ : Finset V).erase u := mem_erase.mpr ⟨huv.ne.symm, mem_univ _⟩
  have hcard : 2 ≤ Fintype.card V := by
    have hc := card_le_univ ({u, v} : Finset V)
    simpa [huv.ne] using hc
  rw [firstEdgeTraffic_eq_sum_univ G, firstEdgeTraffic_eq_sum_univ G, ← sum_add_distrib]
  change (∑ t : V, f t) ≤ _
  rw [← sum_erase_add univ f (mem_univ u), ← sum_erase_add _ f hv]
  have hbound : (∑ t ∈ ((univ : Finset V).erase u).erase v, f t) ≤
      (Fintype.card V : ℚ) - 2 := by
    calc
      _ ≤ ∑ _t ∈ ((univ : Finset V).erase u).erase v, (1 : ℚ) :=
        sum_le_sum fun t _ => firstEdgeFraction_add_reverse_le_one G hG x y t
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hv,
          card_erase_of_mem (mem_univ u), card_univ]
        rw [Nat.cast_sub (show 1 ≤ Fintype.card V - 1 by omega),
          Nat.cast_sub (show 1 ≤ Fintype.card V by omega), Nat.cast_one]
        ring
  linarith


omit [Fintype V] [DecidableRel G.Adj] in
/-- A shortest walk from x either avoids xy or traverses it in its first step.
The two alternatives are actual walks in the graph with xy deleted. -/
private theorem dist_eq_min_delete_edge {x y t : V} (hxy : G.Adj x y)
    (hrx : (G.deleteEdges {s(x, y)}).Reachable x t)
    (hry : (G.deleteEdges {s(x, y)}).Reachable y t) :
    G.dist x t =
      min ((G.deleteEdges {s(x, y)}).dist x t)
        ((G.deleteEdges {s(x, y)}).dist y t + 1) := by
  classical
  let H := G.deleteEdges {s(x, y)}
  obtain ⟨px, hpx⟩ := hrx.exists_walk_length_eq_dist
  obtain ⟨py, hpy⟩ := hry.exists_walk_length_eq_dist
  have hxle : G.dist x t ≤ H.dist x t := by
    simpa [hpx] using G.dist_le (px.mapLe (G.deleteEdges_le {s(x, y)}))
  have hyle : G.dist x t ≤ H.dist y t + 1 := by
    simpa [hpy] using G.dist_le (Walk.cons hxy (py.mapLe (G.deleteEdges_le {s(x, y)})))
  apply le_antisymm (le_min hxle hyle)
  obtain ⟨p, hp⟩ := (px.mapLe (G.deleteEdges_le {s(x, y)})).reachable.exists_walk_length_eq_dist
  have hpath := p.isPath_of_length_eq_dist hp
  by_cases he : s(x, y) ∈ p.edges
  · obtain ⟨hs, hn⟩ := hpath.mk_start_mem_edges_iff.mp he
    have hne : x ≠ t := fun he =>
      hn (Walk.length_eq_zero_iff.mp (by simpa [he] using hp))
    obtain ⟨z, hxz, r, rfl⟩ := Walk.exists_eq_cons_of_ne hne p
    have hz : z = y := by simpa using hs.symm
    subst z
    have hr : s(x, y) ∉ r.edges := ((Walk.isTrail_cons _ _).mp hpath.isTrail).2
    have h := H.dist_le (r.toDeleteEdge s(x, y) hr)
    have hlen : (r.toDeleteEdge s(x, y) hr).length = r.length :=
      r.length_transfer _
    rw [hlen] at h
    simp only [Walk.length_cons] at hp
    exact (min_le_right _ _).trans (by omega)
  · have h := H.dist_le (p.toDeleteEdge s(x, y) he)
    have hlen : (p.toDeleteEdge s(x, y) he).length = p.length :=
      p.length_transfer _
    rw [hlen] at h
    exact (min_le_left _ _).trans (by omega)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Distances to a vertex of a shortest alternate walk are the minimum
of the two routes, either without or with the original edge. -/
private theorem dist_to_shortest_alternate_walk {x y : V} (hxy : G.Adj x y)
    (q : (G.deleteEdges {s(x, y)}).Walk x y)
    (hq : q.length = (G.deleteEdges {s(x, y)}).dist x y)
    {j : ℕ} (hj : j ≤ q.length) :
    G.dist x (q.getVert j) = min j (q.length - j + 1) ∧
      G.dist y (q.getVert j) = min (q.length - j) (j + 1) := by
  have hx := length_eq_dist_of_subwalk hq (q.isSubwalk_take j)
  have hy := length_eq_dist_of_subwalk hq (q.isSubwalk_drop j)
  simp only [Walk.take_length, Nat.min_eq_left hj] at hx
  simp only [Walk.drop_length] at hy
  have hy' := hy.trans dist_comm
  have h1 := dist_eq_min_delete_edge G hxy (q.take j).reachable (q.drop j).reverse.reachable
  have h2 := dist_eq_min_delete_edge G hxy.symm
    (by simpa only [Sym2.eq_swap (a := y) (b := x)] using (q.drop j).reverse.reachable)
    (by simpa only [Sym2.eq_swap (a := y) (b := x)] using (q.take j).reachable)
  rw [Sym2.eq_swap (a := y) (b := x)] at h2
  exact ⟨by rw [h1, ← hx, ← hy'], by rw [h2, ← hx, ← hy']⟩

/-- Across any edge with an alternate endpoint walk, the sum of native
first-edge traffic in the two directions is at most |V|-1. -/
private theorem traffic_add_reverse_le_of_alternate_walk (hG : G.Connected)
    {x y : V} (hxy : G.Adj x y)
    (hr : (G.deleteEdges {s(x, y)}).Reachable x y) :
    firstEdgeTraffic G x y + firstEdgeTraffic G y x ≤ (Fintype.card V : ℚ) - 1 := by
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have hlen : 2 ≤ q.length := by
    have hpos : 0 < q.length := by
      by_contra! h
      exact hxy.ne (Walk.eq_of_length_eq_zero (by omega : q.length = 0))
    by_contra! h
    have hdist : (G.deleteEdges {s(x, y)}).dist x y = 1 := by omega
    have hadj := dist_eq_one_iff_adj.mp hdist
    exact (deleteEdges_adj.mp hadj).2 (Set.mem_singleton _)
  let k := q.length / 2
  have hk : 0 < k := by dsimp [k]; omega
  have hj : k ≤ q.length := by dsimp [k]; omega
  have hj' : k + 1 ≤ q.length := by dsimp [k]; omega
  have hv := dist_to_shortest_alternate_walk G hxy q hq hj
  by_cases hpar : q.length % 2 = 0
  · have hn : q.length = 2 * k := by dsimp [k]; omega
    apply traffic_add_reverse_le_of_equidistant G hG (t := q.getVert k)
    rw [hv.1, hv.2]
    omega
  · have hn : q.length = 2 * k + 1 := by dsimp [k]; omega
    have hu := dist_to_shortest_alternate_walk G hxy q hq hj'
    have hadj : G.Adj (q.getVert (k + 1)) (q.getVert k) :=
      (G.deleteEdges_le _) (q.adj_getVert_succ (i := k) (by omega)).symm
    exact traffic_add_reverse_le_of_cross G hG hxy hadj hk
      (by rw [hu.1]; omega) (by rw [hu.2]; omega)
      (by rw [hv.1]; omega) (by rw [hv.2]; omega)


omit [Fintype V] [DecidableRel G.Adj] in
/-- An outside bypass of a simple chain provides an alternate walk for
every chain edge. The alternate walk is the reversed prefix, the bypass,
and the reversed suffix, transferred to the edge-deleted graph. -/
private theorem chain_edge_reachable_delete_of_bypass {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) (hlen : 2 ≤ p.length) (q : G.Walk a b)
    (havoid : ∀ j, 0 < j → j < p.length → p.getVert j ∉ q.support)
    {i : ℕ} (hi : i < p.length) :
    (G.deleteEdges {s(p.getVert i, p.getVert (i + 1))}).Reachable
      (p.getVert i) (p.getVert (i + 1)) := by
  let e := s(p.getVert i, p.getVert (i + 1))
  have hprefix : p.getVert (i + 1) ∉ (p.take i).support := by
    intro hm
    obtain ⟨j, hj, hjlen⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    rw [Walk.take_length, Nat.min_eq_left hi.le] at hjlen
    rw [Walk.take_getVert, Nat.min_eq_right hjlen] at hj
    have he := hp.getVert_injOn (show j ≤ p.length by omega)
      (show i + 1 ≤ p.length by omega) hj
    omega
  have hsuffix : p.getVert i ∉ (p.drop (i + 1)).support := by
    intro hm
    obtain ⟨j, hj, hjlen⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    rw [Walk.drop_length] at hjlen
    rw [Walk.drop_getVert] at hj
    have he := hp.getVert_injOn (show i + 1 + j ≤ p.length by omega)
      hi.le hj
    omega
  have heprefix : e ∉ (p.take i).edges := fun he =>
    hprefix ((p.take i).snd_mem_support_of_mem_edges he)
  have hesuffix : e ∉ (p.drop (i + 1)).edges := fun he =>
    hsuffix ((p.drop (i + 1)).fst_mem_support_of_mem_edges he)
  have heq : e ∉ q.edges := by
    intro he
    by_cases h0 : i = 0
    · exact havoid (i + 1) (by omega) (by omega) (q.snd_mem_support_of_mem_edges he)
    · exact havoid i (by omega) hi (q.fst_mem_support_of_mem_edges he)
  let r := ((p.take i).reverse.append q).append (p.drop (i + 1)).reverse
  have her : e ∉ r.edges := by
    simp only [r, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
    exact fun he => he.elim (fun h => h.elim heprefix heq) hesuffix
  exact ⟨r.toDeleteEdge e her⟩

/-- Native forward traffic is monotone along a degree-two chain whenever each
chain edge admits an alternate walk. The terminal value is the native
complementary traffic already used by the reversal obstruction. -/
private theorem chainForwardTraffic_monotoneOn_of_alternate_edges (hG : G.Connected)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hdeg : ∀ j, 0 < j → j < p.length → G.degree (p.getVert j) = 2)
    (halt : ∀ i, i < p.length →
      (G.deleteEdges {s(p.getVert i, p.getVert (i + 1))}).Reachable
        (p.getVert i) (p.getVert (i + 1))) :
    MonotoneOn (chainForwardTraffic G p) (Set.Iic p.length) := by
  apply monotoneOn_of_le_succ Set.ordConnected_Iic
  intro i _ hi his
  change i ≤ p.length at hi
  change i + 1 ≤ p.length at his
  change chainForwardTraffic G p i ≤ chainForwardTraffic G p (i + 1)
  have hil : i < p.length := by omega
  have hadj := p.adj_getVert_succ hil
  have htraffic := traffic_add_reverse_le_of_alternate_walk G hG hadj (halt i hil)
  by_cases hnext : i + 1 < p.length
  · have hd := hdeg (i + 1) (by omega) hnext
    have hne : p.getVert i ≠ p.getVert (i + 1 + 1) := fun he => by
      have he' := hp.getVert_injOn hi (show i + 1 + 1 ≤ p.length by omega) he
      omega
    have hsum := firstEdgeTraffic_add_eq_card_sub_one_of_degree_two G hG
      hd hadj.symm (p.adj_getVert_succ hnext) hne
    simp only [chainForwardTraffic, hil, hnext, ite_true]
    linarith
  · have heq : i + 1 = p.length := by omega
    have hx : p.getVert i = p.penultimate := by
      congr 1
      omega
    have hy : p.getVert (i + 1) = b := by simp [heq]
    simp only [chainForwardTraffic, hil, hnext, ite_true, ite_false]
    rw [hx, hy] at htraffic ⊢
    linarith

/-- Native forward traffic monotonicity on a simple chain of length at least
two, with degree two at every interior vertex and an outside bypass.
In particular the bypass may be the shortest one in the induced graph
obtained by deleting the chain interior. -/
private theorem chainForwardTraffic_monotoneOn_of_bypass (hG : G.Connected)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hdeg : ∀ j, 0 < j → j < p.length → G.degree (p.getVert j) = 2)
    (q : G.Walk a b)
    (havoid : ∀ j, 0 < j → j < p.length → p.getVert j ∉ q.support) :
    MonotoneOn (chainForwardTraffic G p) (Set.Iic p.length) :=
  chainForwardTraffic_monotoneOn_of_alternate_edges G hG hp hdeg
    (fun _ hi => chain_edge_reachable_delete_of_bypass G hp hlen q havoid hi)

/-- A simple chain of degree-two vertices with a bypass forbids perfect reversal
when both endpoints have degree greater than two. -/
theorem not_reverses_of_chain_bypass [LinearOrder V] (hG : G.Connected)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hdeg : ∀ j, 0 < j → j < p.length → G.degree (p.getVert j) = 2)
    (ha : 2 < G.degree a) (hb : 2 < G.degree b) (q : G.Walk a b)
    (havoid : ∀ j, 0 < j → j < p.length → p.getVert j ∉ q.support) :
    ¬ MostafaPerfectReversal.Reverses G := by
  intro hrev
  have hsnd : G.degree p.snd = 2 := hdeg 1 (by omega) (by omega)
  have hpen : G.degree p.penultimate = 2 :=
    hdeg (p.length - 1) (by omega) (by omega)
  exact not_monotoneOn_chainForwardTraffic_of_reverses G hG hrev hp hlen hsnd hpen
    (by simpa [hsnd] using ha) (by simpa [hpen] using hb)
    (chainForwardTraffic_monotoneOn_of_bypass G hG hp hlen hdeg q havoid)

end

end MostafaSpearmanGraph
