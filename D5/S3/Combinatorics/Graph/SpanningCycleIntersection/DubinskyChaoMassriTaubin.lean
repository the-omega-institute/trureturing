/- GID: D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Star]
   utility: none
   digest: The sharp spanning-tree cycle intersection bound and comparison at fixed order and size. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Dubinsky–Chao–Massri–Taubin spanning-tree comparison

*Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*,
arXiv:2404.17428v1, Definitions 14–15 and Conjecture 17.
Dubinsky–Massri–Taubin, *Three aspects of the MSTCI problem*,
arXiv:2301.07643v2, Definitions 19–20 and Conjecture 22.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace DubinskyChaoMassriTaubin

variable {V W : Type*} {G T : SimpleGraph V}

noncomputable local instance (priority := 2000) edgeFintype [Fintype V] (X : SimpleGraph V) :
    Fintype X.edgeSet := Fintype.ofFinite _

/-- The trees on the full vertex type whose edges belong to the ambient graph. -/
def SpanningTree (G : SimpleGraph V) := {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

/-- The ambient edges outside the tree. -/
noncomputable def chords [Fintype V] (G T : SimpleGraph V) : Finset (Sym2 V) :=
  G.edgeFinset \ T.edgeFinset

private noncomputable def treePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).exists.choose

private theorem treePath_isPath (hT : T.IsTree) (u v : V) : (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).exists.choose_spec

private theorem treePath_eq (hT : T.IsTree) {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    treePath hT u v = p :=
  (hT.existsUnique_path u v).unique (treePath_isPath hT u v) hp

private noncomputable def chordPath (hT : T.IsTree) (c : Sym2 V) :
    T.Walk c.out.1 c.out.2 :=
  treePath hT c.out.1 c.out.2

/-- The edges of the fundamental cycle formed by adding a chord to its tree path. -/
noncomputable def fundamentalCycle (hT : T.IsTree) (c : Sym2 V) : Finset (Sym2 V) :=
  insert c (chordPath hT c).edges.toFinset

/-- The unordered pair of first and last edges of the tree path of a chord. -/
noncomputable def terminalPair (hT : T.IsTree) (c : Sym2 V) : Finset (Sym2 V) :=
  let p := chordPath hT c
  {s(c.out.1, p.snd), s(p.penultimate, c.out.2)}

private theorem first_ne_last {u v : V} (p : T.Walk u v) (hp : p.IsPath)
    (hlen : 2 ≤ p.length) : s(u, p.snd) ≠ s(p.penultimate, v) := by
  cases p with
  | nil => simp at hlen
  | cons h p =>
    have hp' : ¬ p.Nil := by
      rw [Walk.not_nil_iff_lt_length]
      simp only [Walk.length_cons] at hlen
      omega
    have hn := List.nodup_cons.mp hp.isTrail.edges_nodup
    intro he
    rw [Walk.snd_cons, Walk.penultimate_cons_of_not_nil h p hp'] at he
    apply hn.1
    change s(u, _) ∈ p.edges
    rw [he]
    exact p.mk_penultimate_end_mem_edges hp'

private theorem tail_reachable {u v : V} (p : T.Walk u v) (hp : p.IsPath)
    (hn : ¬ p.Nil) {x : V} (hx : x ∈ p.tail.support) :
    (T.deleteEdges {s(u, p.snd)}).Reachable p.snd x := by
  cases p with
  | nil => exact (hn Walk.Nil.nil).elim
  | cons h p =>
    rw [Walk.tail_cons] at hx
    have hx' : x ∈ p.support := by simpa using hx
    rw [Walk.snd_cons]
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p.takeUntil x hx', ?_⟩
    exact fun he => (List.nodup_cons.mp hp.isTrail.edges_nodup).1
      (p.edges_takeUntil_subset_edges hx' he)

private theorem same_start_of_terminal_edge {u v u' v' : V}
    (p : T.Walk u v) (p' : T.Walk u' v')
    (hT : T.IsAcyclic) (hp : p.IsPath) (hp' : p'.IsPath)
    (hn : ¬ p.Nil) (hn' : ¬ p'.Nil)
    (hfirst : s(u, p.snd) = s(u', p'.snd))
    {b : Sym2 V} (hb : b ≠ s(u, p.snd))
    (hbp : b ∈ p.edges) (hbp' : b ∈ p'.edges) : u = u' := by
  rcases Sym2.eq_iff.mp hfirst with h | ⟨hu, hv⟩
  · exact h.1
  have mem_tail {a z : V} (w : T.Walk a z) (hne : b ≠ s(a, w.snd))
      (hmem : b ∈ w.edges) : b ∈ w.tail.edges := by
    cases w with
    | nil => simp at hmem
    | cons h w =>
      rw [Walk.edges_tail, Walk.edges_cons, List.tail_cons]
      rw [Walk.edges_cons, List.mem_cons] at hmem
      exact hmem.resolve_left (by rwa [Walk.snd_cons] at hne)
  have hr := tail_reachable p hp hn
    (Walk.mem_support_of_mem_edges (mem_tail p hb hbp) (Sym2.out_fst_mem b))
  have hr' := tail_reachable p' hp' hn'
    (Walk.mem_support_of_mem_edges (mem_tail p' (hfirst ▸ hb) hbp') (Sym2.out_fst_mem b))
  have hbridge := isAcyclic_iff_forall_isBridge.mp hT
    (p.edges_subset_edgeSet (p.mk_start_snd_mem_edges hn))
  rw [isBridge_iff] at hbridge
  rw [← hfirst, ← hu] at hr'
  exact (hbridge (hr'.trans hr.symm)).elim

private theorem terminal_edges_determine_endpoints {u v u' v' : V}
    (p : T.Walk u v) (p' : T.Walk u' v') (hT : T.IsAcyclic)
    (hp : p.IsPath) (hp' : p'.IsPath) (hlen : 2 ≤ p.length) (hlen' : 2 ≤ p'.length)
    (hs : ({s(u, p.snd), s(p.penultimate, v)} : Finset (Sym2 V)) =
          {s(u', p'.snd), s(p'.penultimate, v')}) : s(u, v) = s(u', v') := by
  have oriented {a b : V} (q : T.Walk a b) (hq : q.IsPath) (hlq : 2 ≤ q.length)
      (hf : s(u, p.snd) = s(a, q.snd))
      (hl : s(p.penultimate, v) = s(q.penultimate, b)) : u = a ∧ v = b := by
    have hn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hnq : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    refine ⟨same_start_of_terminal_edge p q hT hp hq hn hnq hf
      (first_ne_last p hp hlen).symm (p.mk_penultimate_end_mem_edges hn)
      (hl ▸ q.mk_penultimate_end_mem_edges hnq), ?_⟩
    apply same_start_of_terminal_edge p.reverse q.reverse hT
      ((p.isPath_reverse_iff).mpr hp) ((q.isPath_reverse_iff).mpr hq)
      (by simp [hn]) (by simp [hnq])
    · rw [Walk.snd_reverse, Walk.snd_reverse, Sym2.eq_swap (a := v), Sym2.eq_swap (a := b)]
      exact hl
    · rw [Walk.snd_reverse, Sym2.eq_swap (a := v)]
      exact first_ne_last p hp hlen
    · simpa [Walk.edges_reverse] using p.mk_start_snd_mem_edges hn
    · simpa [Walk.edges_reverse, hf] using q.mk_start_snd_mem_edges hnq
  have hpne := first_ne_last p hp hlen
  have he₁ : s(u, p.snd) = s(u', p'.snd) ∨ s(u, p.snd) = s(p'.penultimate, v') := by
    have hm := Finset.mem_insert_self s(u, p.snd) {s(p.penultimate, v)}
    rw [hs] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have he₂ : s(p.penultimate, v) = s(u', p'.snd) ∨
      s(p.penultimate, v) = s(p'.penultimate, v') := by
    have hm : s(p.penultimate, v) ∈ ({s(u, p.snd), s(p.penultimate, v)} : Finset _) := by simp
    rw [hs] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases he₁ with hf | hl
  · exact Sym2.eq_iff.mpr (.inl (oriented p' hp' hlen' hf
      (he₂.resolve_left fun he => hpne (hf.trans he.symm))))
  · refine Sym2.eq_iff.mpr (.inr (oriented p'.reverse
      (p'.isPath_reverse_iff.mpr hp') (by simpa) ?_ ?_))
    · rwa [Walk.snd_reverse, Sym2.eq_swap (a := v')]

    · rw [Walk.penultimate_reverse, Sym2.eq_swap (a := p'.snd)]
      exact he₂.resolve_right fun he => hpne (hl.trans he.symm)

private theorem chordPath_length [Fintype V] (hT : T.IsTree) {c : Sym2 V}
    (hc : c ∈ chords G T) : 2 ≤ (chordPath hT c).length := by
  have hmem := Finset.mem_sdiff.mp hc
  have hG : G.Adj c.out.1 c.out.2 := by
    have := SimpleGraph.mem_edgeFinset.mp hmem.1
    rwa [← Sym2.mk_fst_out_snd_out c, mem_edgeSet] at this
  have hn := Walk.not_nil_iff_lt_length.mp
    (Walk.not_nil_of_ne (p := chordPath hT c) hG.ne)
  by_contra! h
  have ht := Walk.adj_of_length_eq_one (p := chordPath hT c) (by omega)
  exact hmem.2 (SimpleGraph.mem_edgeFinset.mpr (by simpa only
    [Sym2.mk_fst_out_snd_out] using (show s(c.out.1, c.out.2) ∈ T.edgeSet from ht)))

private theorem terminalPair_injOn [Fintype V] (hT : T.IsTree) :
    Set.InjOn (terminalPair hT) (chords G T : Set (Sym2 V)) := by
  intro c hc d hd h
  simpa only [Sym2.mk_fst_out_snd_out] using
    terminal_edges_determine_endpoints (chordPath hT c) (chordPath hT d) hT.isAcyclic
      (treePath_isPath hT _ _) (treePath_isPath hT _ _)
      (chordPath_length hT hc) (chordPath_length hT hd) h


private theorem terminalPair_card [Fintype V] (hT : T.IsTree) {c : Sym2 V}
    (hc : c ∈ chords G T) : (terminalPair hT c).card = 2 := by
  exact Finset.card_pair (first_ne_last _ (treePath_isPath hT _ _) (chordPath_length hT hc))

private theorem terminalPair_subset_edges [Fintype V] (hT : T.IsTree) {c : Sym2 V}
    (hc : c ∈ chords G T) :
    terminalPair hT c ⊆ (chordPath hT c).edges.toFinset := by
  have hn : ¬(chordPath hT c).Nil :=
    Walk.not_nil_iff_lt_length.mpr (lt_of_lt_of_le (by decide) (chordPath_length hT hc))
  intro e he
  simp only [terminalPair, Finset.mem_insert, Finset.mem_singleton] at he
  rw [List.mem_toFinset]
  rcases he with rfl | rfl
  · exact Walk.mk_start_snd_mem_edges hn
  · exact Walk.mk_penultimate_end_mem_edges hn

private theorem terminalPair_subset_tree [Fintype V] (hT : T.IsTree) {c : Sym2 V}
    (hc : c ∈ chords G T) : terminalPair hT c ⊆ T.edgeFinset :=
  fun _ he => SimpleGraph.mem_edgeFinset.mpr
    ((chordPath hT c).edges_subset_edgeSet (List.mem_toFinset.mp
      (terminalPair_subset_edges hT hc he)))

/-- The intersecting unordered pairs of distinct chords, indexed by their fundamental cycles. -/
noncomputable def intersectingPairs [Fintype V] (G T : SimpleGraph V) (hT : T.IsTree) :
    Finset (Finset (Sym2 V)) :=
  ((chords G T).powersetCard 2).filter fun pair =>
    ∃ e ∈ T.edgeFinset, ∀ c ∈ pair, e ∈ fundamentalCycle hT c

/-- The number of intersecting unordered pairs of fundamental cycles of a spanning tree. -/
noncomputable def score [Fintype V] (G : SimpleGraph V) (T : SpanningTree G) : ℕ :=
  (intersectingPairs G T.1 T.2.2).card

private noncomputable def terminalFiber [Fintype V] (G : SimpleGraph V) (hT : T.IsTree)
    (e : Sym2 V) : Finset (Sym2 V) :=
  (chords G T).filter fun c => e ∈ terminalPair hT c

private theorem sum_terminalFiber_card [Fintype V] (hT : T.IsTree) :
    ∑ e ∈ T.edgeFinset, (terminalFiber G hT e).card = 2 * (chords G T).card := by
  calc
    _ = ∑ e ∈ T.edgeFinset, ∑ c ∈ chords G T, if e ∈ terminalPair hT c then (1 : ℕ) else 0 := by
      simp only [terminalFiber, Finset.sum_boole, Nat.cast_id]
    _ = ∑ c ∈ chords G T, ∑ e ∈ T.edgeFinset, if e ∈ terminalPair hT c then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _c ∈ chords G T, 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_boole, show T.edgeFinset.filter (· ∈ terminalPair hT c) = terminalPair hT c from by
        ext e
        simpa only [Finset.mem_filter, and_iff_right_iff_imp] using
          (fun h : e ∈ terminalPair hT c => terminalPair_subset_tree hT hc h)]
      exact terminalPair_card hT hc
    _ = _ := by simp [Nat.mul_comm]

private noncomputable def terminalPairs [Fintype V] (G : SimpleGraph V) (hT : T.IsTree) :
    Finset (Finset (Sym2 V)) :=
  T.edgeFinset.biUnion fun e => (terminalFiber G hT e).powersetCard 2

private theorem terminalPairs_subset [Fintype V] (hT : T.IsTree) :
    terminalPairs G hT ⊆ intersectingPairs G T hT := by
  intro pair hp
  obtain ⟨e, he, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hcard⟩, e, he, ?_⟩
  · exact fun c hc => (Finset.mem_filter.mp (hsub hc)).1
  · intro c hc
    obtain ⟨hchord, hterm⟩ := Finset.mem_filter.mp (hsub hc)
    exact Finset.mem_insert_of_mem (terminalPair_subset_edges hT hchord hterm)

private theorem card_terminalPairs [Fintype V] (hT : T.IsTree) :
    (terminalPairs G hT).card =
      ∑ e ∈ T.edgeFinset, ((terminalFiber G hT e).card).choose 2 := by
  unfold terminalPairs
  rw [Finset.card_biUnion]
  · simp only [Finset.card_powersetCard]
  · intro e _ f _ hef
    apply Finset.disjoint_left.mpr
    intro pair he hf
    obtain ⟨hse, htwo⟩ := Finset.mem_powersetCard.mp he
    have hsf := (Finset.mem_powersetCard.mp hf).1
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp htwo
    have samePair (x : Sym2 V) (hx : x ∈ ({c, d} : Finset _)) :
        ({e, f} : Finset _) = terminalPair hT x := by
      obtain ⟨hchord, hxe⟩ := Finset.mem_filter.mp (hse hx)
      have hxf := (Finset.mem_filter.mp (hsf hx)).2
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [terminalPair_card hT hchord,
        Finset.card_pair hef])
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hxe
      · exact hxf
    exact hcd (terminalPair_injOn hT (Finset.mem_filter.mp (hse (by simp))).1
      (Finset.mem_filter.mp (hse (by simp))).1 ((samePair c (by simp)).symm.trans
        (samePair d (by simp))))

/-- The published lower bound with `N` tree edges and `ν` chords. -/
def lowerBound (N ν : ℕ) : ℕ :=
  let q := 2 * ν / N
  let r := 2 * ν % N
  N * q.choose 2 + q * r

private theorem twice_choose (d : ℕ) :
    2 * (d.choose 2 : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
  cases d with
  | zero => norm_num
  | succ d =>
    have h : Nat.choose (d + 1) 2 * 2 = (d + 1) * d := by
      simpa using Nat.choose_succ_right_eq (d + 1) 1
    have h' : (Nat.choose (d + 1) 2 : ℤ) * 2 = ((d : ℤ) + 1) * (d : ℤ) := by
      exact_mod_cast h
    push_cast
    linarith

private theorem choose_support (q d : ℕ) :
    (q.choose 2 : ℤ) + q * ((d : ℤ) - q) ≤ (d.choose 2 : ℤ) := by
  have h : 0 ≤ ((d : ℤ) - q) * ((d : ℤ) - q - 1) := by
    by_cases hd : d ≤ q
    · have hle : (d : ℤ) ≤ q := by exact_mod_cast hd
      exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · have hle : (q : ℤ) < d := by exact_mod_cast Nat.lt_of_not_ge hd
      exact mul_nonneg (by omega) (by omega)
  nlinarith only [h, twice_choose d, twice_choose q]

private theorem choose_support_eq (q d : ℕ) (h : d = q ∨ d = q + 1) :
    (q.choose 2 : ℤ) + q * ((d : ℤ) - q) = (d.choose 2 : ℤ) := by
  rcases h with rfl | rfl
  · simp
  · simp [Nat.choose_succ_succ', add_comm]

private theorem balanced_sum {ι : Type*} (s : Finset ι) (d : ι → ℕ) (ν : ℕ)
    (hsum : ∑ i ∈ s, d i = 2 * ν) :
    lowerBound s.card ν ≤ ∑ i ∈ s, (d i).choose 2 ∧
      ((∀ i ∈ s, d i = 2 * ν / s.card ∨ d i = 2 * ν / s.card + 1) →
        lowerBound s.card ν = ∑ i ∈ s, (d i).choose 2) := by
  let q := 2 * ν / s.card
  let r := 2 * ν % s.card
  have hdiv : 2 * ν = s.card * q + r := by
    simpa [q, r, Nat.add_comm] using (Nat.mod_add_div (2 * ν) s.card).symm
  have hsum' : ∑ i ∈ s, (d i : ℤ) = (s.card : ℤ) * q + r := by
    exact_mod_cast hsum.trans hdiv
  have hid : (lowerBound s.card ν : ℤ) =
      ∑ i ∈ s, ((q.choose 2 : ℤ) + q * ((d i : ℤ) - q)) := by
    change ((s.card * q.choose 2 + q * r : ℕ) : ℤ) = _
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hsum', Nat.cast_add, Nat.cast_mul]
    ring
  constructor
  · have h := Finset.sum_le_sum (s := s) (fun i _ => choose_support q (d i))
    rw [← hid] at h
    exact_mod_cast h
  · intro hb
    have h := Finset.sum_congr (s₁ := s) rfl (fun i hi => choose_support_eq q (d i) (hb i hi))
    rw [← hid] at h
    exact_mod_cast h

private theorem card_chords [Fintype V] (S : SpanningTree G) :
    (chords G S.1).card = G.edgeFinset.card - (Fintype.card V - 1) := by
  have hsize := S.2.2.card_edgeFinset
  rw [chords, Finset.card_sdiff_of_subset (edgeFinset_mono S.2.1)]
  omega

private theorem spanning_tree_bound [Fintype V] (S : SpanningTree G) :
    lowerBound (Fintype.card V - 1) (G.edgeFinset.card - (Fintype.card V - 1)) ≤ score G S := by
  have hs : S.1.edgeFinset.card = Fintype.card V - 1 := by
    have := S.2.2.card_edgeFinset
    omega
  rw [← card_chords S, ← hs]
  exact ((balanced_sum _ _ _ (sum_terminalFiber_card (G := G) S.2.2)).1.trans_eq
    (card_terminalPairs (G := G) S.2.2).symm).trans (Finset.card_le_card (terminalPairs_subset S.2.2))


private theorem chord_mem_edgeSet [Fintype V] {c : Sym2 V} (hc : c ∈ chords G T) :
    c ∈ G.edgeSet :=
  SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp hc).1

private theorem chord_notMem_tree [Fintype V] {c : Sym2 V} (hc : c ∈ chords G T) :
    c ∉ T.edgeSet :=
  fun h => (Finset.mem_sdiff.mp hc).2 (SimpleGraph.mem_edgeFinset.mpr h)

private theorem starPath [Fintype V] {u : V} {c : Sym2 V}
    (hc : c ∈ chords G (starGraph u)) :
    terminalPair (isTree_starGraph u) c = {s(c.out.1, u), s(u, c.out.2)} ∧
    (chordPath (isTree_starGraph u) c).edges.toFinset = {s(c.out.1, u), s(u, c.out.2)} := by
  have ha : G.Adj c.out.1 c.out.2 := by
    change s(c.out.1, c.out.2) ∈ G.edgeSet
    rw [Sym2.mk_fst_out_snd_out]
    exact chord_mem_edgeSet hc
  have hnot : ¬(starGraph u).Adj c.out.1 c.out.2 := by
    change s(c.out.1, c.out.2) ∉ (starGraph u).edgeSet
    rw [Sym2.mk_fst_out_snd_out]
    exact chord_notMem_tree hc
  have h₁ : c.out.1 ≠ u := fun h => hnot (starGraph_adj.mpr ⟨ha.ne, .inl h⟩)
  have h₂ : c.out.2 ≠ u := fun h => hnot (starGraph_adj.mpr ⟨ha.ne, .inr h⟩)
  let p := Walk.cons (starGraph_center_adj' h₁.symm)
    (Walk.cons (starGraph_center_adj h₂.symm) .nil)
  have hp : p.IsPath := by simp [p, Walk.isPath_def, h₁, h₂.symm, ha.ne]
  have heq : chordPath (isTree_starGraph u) c = p :=
    treePath_eq (isTree_starGraph u) p hp
  constructor
  · simp [terminalPair, heq, p]
  · simp [heq, p, Walk.edges_cons]

private theorem starFiber_card [Fintype V] (hu : G.IsUniversal u) {x : V} (hx : x ≠ u) :
    (terminalFiber G (isTree_starGraph u) s(u, x)).card = G.degree x - 1 := by
  have hin : (starGraph u).incidenceFinset x ⊆ G.incidenceFinset x := by
    simp only [SimpleGraph.incidenceFinset_eq_filter]
    exact Finset.filter_subset_filter _ (edgeFinset_mono (starGraph_le_iff.mpr hu))
  have hf : terminalFiber G (isTree_starGraph u) s(u, x) =
      G.incidenceFinset x \ (starGraph u).incidenceFinset x := by
    ext c
    simp only [terminalFiber, Finset.mem_filter, SimpleGraph.incidenceFinset_eq_filter,
      Finset.mem_sdiff, chords]
    constructor
    · rintro ⟨⟨hG, hstar⟩, ht⟩
      have hc : c ∈ chords G (starGraph u) := Finset.mem_sdiff.mpr ⟨hG, hstar⟩
      rw [(starPath hc).1] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at ht
      have hxc : x ∈ c := by
        rw [← Sym2.mk_fst_out_snd_out c, Sym2.mem_iff]
        rcases ht with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩)
        · exact (hx h).elim
        · exact .inl h
        · exact .inr h
        · exact (hx h).elim
      exact ⟨⟨hG, hxc⟩, fun h => hstar (by simpa only [SimpleGraph.mem_edgeFinset] using h.1)⟩
    · rintro ⟨⟨hG, hxc⟩, hstar⟩
      have hnon : c ∉ (starGraph u).edgeSet := fun h => hstar ⟨SimpleGraph.mem_edgeFinset.mpr h, hxc⟩
      have hc : c ∈ chords G (starGraph u) := Finset.mem_sdiff.mpr ⟨hG, fun h => hnon (SimpleGraph.mem_edgeFinset.mp h)⟩
      refine ⟨⟨hG, fun h => hnon (SimpleGraph.mem_edgeFinset.mp h)⟩, ?_⟩
      rw [(starPath hc).1]
      rw [← Sym2.mk_fst_out_snd_out c, Sym2.mem_iff] at hxc
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      exact hxc.elim (fun h => .inl (.inr ⟨True.intro, h⟩)) (fun h => .inr (.inl ⟨True.intro, h⟩))
  rw [hf, Finset.card_sdiff_of_subset hin, card_incidenceFinset_eq_degree,
    card_incidenceFinset_eq_degree, degree_starGraph_of_ne_center hx]

private theorem star_terminalPairs [Fintype V] (u : V) :
    terminalPairs G (isTree_starGraph u) = intersectingPairs G (starGraph u) (isTree_starGraph u) := by
  apply Finset.Subset.antisymm (terminalPairs_subset _)
  intro pair hp
  obtain ⟨hp, e, he, hshare⟩ := Finset.mem_filter.mp hp
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
  refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩⟩
  intro c hc
  have hchord := hsub hc
  have hne : e ≠ c := fun h => chord_notMem_tree hchord (h ▸ SimpleGraph.mem_edgeFinset.mp he)
  have hmem := hshare c hc
  rw [fundamentalCycle, Finset.mem_insert] at hmem
  exact Finset.mem_filter.mpr ⟨hchord, by
    rw [(starPath hchord).1, ← (starPath hchord).2]
    exact hmem.resolve_left hne⟩

/-- A universal vertex whose other vertices have degrees `q + 1` or `q + 2`
in the original graph, with `q` from the published division. -/
def NuRegular [Fintype V] (G : SimpleGraph V) : Prop :=
  let q := 2 * (G.edgeFinset.card - (Fintype.card V - 1)) / (Fintype.card V - 1)
  ∃ u : V, G.IsUniversal u ∧ ∀ x ≠ u, G.degree x = q + 1 ∨ G.degree x = q + 2

private def starTree {u : V} (hu : G.IsUniversal u) : SpanningTree G :=
  ⟨starGraph u, starGraph_le_iff.mpr hu, isTree_starGraph u⟩

private theorem star_score [Fintype V] {u : V} (hu : G.IsUniversal u)
    (hreg : ∀ x ≠ u,
      let q := 2 * (G.edgeFinset.card - (Fintype.card V - 1)) / (Fintype.card V - 1)
      G.degree x = q + 1 ∨ G.degree x = q + 2) :
    score G (starTree hu) =
      lowerBound (Fintype.card V - 1) (G.edgeFinset.card - (Fintype.card V - 1)) := by
  have hs : (starTree hu).1.edgeFinset.card = Fintype.card V - 1 := by
    have := (starTree hu).2.2.card_edgeFinset
    omega
  have hc := card_chords (starTree hu)
  change (starGraph u).edgeFinset.card = _ at hs
  change (chords G (starGraph u)).card = _ at hc
  rw [← hc, ← hs]
  change (intersectingPairs G (starGraph u) (isTree_starGraph u)).card = _
  rw [← star_terminalPairs, card_terminalPairs]
  refine ((balanced_sum _ _ _ (sum_terminalFiber_card (G := G) (isTree_starGraph u))).2 ?_).symm
  have balanced (x : V) (hx : x ≠ u) :
      let q := 2 * (chords G (starGraph u)).card / (starGraph u).edgeFinset.card
      (terminalFiber G (isTree_starGraph u) s(u, x)).card = q ∨
        (terminalFiber G (isTree_starGraph u) s(u, x)).card = q + 1 := by
    dsimp only
    rw [starFiber_card hu hx, hs, hc]
    let q := 2 * (G.edgeFinset.card - (Fintype.card V - 1)) / (Fintype.card V - 1)
    change G.degree x - 1 = q ∨ G.degree x - 1 = q + 1
    have h : G.degree x = q + 1 ∨ G.degree x = q + 2 := hreg x hx
    rcases h with h | h
    · left
      rw [h]
      exact Nat.add_sub_cancel _ _
    · right
      rw [h]
      exact Nat.succ_sub_one (q + 1)
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : (starGraph u).Adj a b := SimpleGraph.mem_edgeFinset.mp he
    obtain ⟨hne, ha | hb⟩ := starGraph_adj.mp hab
    · subst a
      exact balanced b hne.symm
    · subst b
      rw [Sym2.eq_swap]
      exact balanced a hne

/-- The least score attained by a spanning tree. The totalized value is zero
when the spanning tree type is empty. -/
noncomputable def mstci [Fintype V] (G : SimpleGraph V) : ℕ :=
  if h : ∃ j, ∃ S : SpanningTree G, score G S = j then Nat.find h else 0

private theorem mstci_le_score [Fintype V] (S : SpanningTree G) : mstci G ≤ score G S := by
  have h : ∃ j, ∃ S : SpanningTree G, score G S = j := ⟨_, S, rfl⟩
  rw [mstci, dite_eq_left h]
  exact Nat.find_min' h ⟨S, rfl⟩

private theorem mstci_attained [Fintype V] (hG : G.Connected) :
    ∃ S : SpanningTree G, score G S = mstci G := by
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  have h : ∃ j, ∃ S : SpanningTree G, score G S = j := ⟨_, ⟨T, hle, hT⟩, rfl⟩
  rw [mstci, dite_eq_left h]
  exact Nat.find_spec h

private theorem score_eq_zero_of_card [Fintype V] (S : SpanningTree G)
    (hm : G.edgeFinset.card = Fintype.card V - 1) : score G S = 0 := by
  have h := card_chords S
  rw [hm, Nat.sub_self, Finset.card_eq_zero] at h
  simp [score, intersectingPairs, h]

private theorem mstci_tree [Fintype V] (hG : G.IsTree) : mstci G = 0 := by
  have hm := hG.card_edgeFinset
  have hs := score_eq_zero_of_card (⟨G, le_rfl, hG⟩ : SpanningTree G) (by omega)
  exact Nat.eq_zero_of_le_zero (hs ▸ mstci_le_score (⟨G, le_rfl, hG⟩ : SpanningTree G))

private theorem mstci_one_vertex [Fintype V] (hV : Fintype.card V = 1) : mstci G = 0 := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have h : G = starGraph u := by
    ext a b
    have hab := Subsingleton.elim a b
    simp [hab]
  exact mstci_tree (h ▸ isTree_starGraph u)

/-- Conjecture 17 of arXiv:2404.17428v1 and Conjecture 22 of arXiv:2301.07643v2. -/
theorem result [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : NuRegular G) (hH : H.Connected) (hn : Fintype.card V = Fintype.card W)
    (hm : G.edgeSet.ncard = H.edgeSet.ncard) : mstci G ≤ mstci H := by
  have hm' : G.edgeFinset.card = H.edgeFinset.card := by
    simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using hm
  by_cases h₁ : Fintype.card V = 1
  · rw [mstci_one_vertex (G := G) h₁, mstci_one_vertex (G := H) (hn ▸ h₁)]
  obtain ⟨u, hu, hreg⟩ := hG
  obtain ⟨S, hS⟩ := mstci_attained hH
  have hstar := star_score hu hreg
  obtain ⟨M, hM⟩ := mstci_attained ((starTree hu).2.2.connected.mono (starTree hu).2.1)
  have hmin : mstci G = score G (starTree hu) := by
    refine le_antisymm (mstci_le_score _) ?_
    rw [hstar, ← hM]
    exact spanning_tree_bound M
  calc
    mstci G = lowerBound (Fintype.card V - 1) (G.edgeFinset.card - (Fintype.card V - 1)) :=
      hmin.trans hstar
    _ = lowerBound (Fintype.card W - 1) (H.edgeFinset.card - (Fintype.card W - 1)) := by rw [hn, hm']
    _ ≤ mstci H := hS ▸ spanning_tree_bound S

end DubinskyChaoMassriTaubin
