/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal000.terminal9_0_usable
   digest: Spanning, cut, and assignment checks certify connectivity, nonisomorphism, and absence of a local edge-moving involution. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.CutCertificates

namespace AndresRezan.ConnectedCensus

open SimpleGraph

/-- Adjacency tested by looking up the two orientations in the supplied edge list. -/
def adjacent {n : ℕ} (l : Labels n) (u v : Fin n) : Bool :=
  u != v && (l.contains (u, v) || l.contains (v, u))

theorem adjacent_iff {n : ℕ} (l : Labels n) (u v : Fin n) :
    adjacent l u v = true ↔ (graphOf l).Adj u v := by
  simp only [adjacent, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true,
    List.contains_iff_mem, graphOf, fromEdgeSet_adj, Finset.mem_coe, edgesOf,
    List.mem_toFinset, List.mem_map]
  rw [and_comm]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact ⟨⟨(u,v), h, rfl⟩, hn⟩
    · exact ⟨⟨(v,u), h, Sym2.eq_swap⟩, hn⟩
  · rintro ⟨⟨⟨a,b⟩, hab, hs⟩, hn⟩
    rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Or.inl hab, hn⟩
    · exact ⟨Or.inr hab, hn⟩

/-- Each listed edge adds a vertex adjacent to one already reachable from the root. -/
def reachFrom {n : ℕ} (l : Labels n) (s : List (Fin n)) : Labels n → List (Fin n)
  | [] => s
  | (u,v) :: es =>
    if s.contains u && adjacent l u v then reachFrom l (v :: s) es
    else s

theorem reachFrom_sound {n : ℕ} (l : Labels n) (root : Fin n)
    (s : List (Fin n)) (es : Labels n)
    (h : ∀ u ∈ s, (graphOf l).Reachable root u) :
    ∀ v ∈ reachFrom l s es, (graphOf l).Reachable root v := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    unfold reachFrom
    split
    · rename_i he
      rw [Bool.and_eq_true] at he
      obtain ⟨hu, huv⟩ := he
      apply ih
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (h u (List.contains_iff_mem.mp hu)).trans ((adjacent_iff ..).mp huv).reachable
      · exact h w hw
    · exact h

theorem connected_of_spanning {n : ℕ} (l : Labels n) (root : Fin n) (es : Labels n)
    (h : (List.finRange n).all (reachFrom l [root] es).contains = true) :
    (graphOf l).Connected := by
  apply (connected_iff_exists_forall_reachable (G := graphOf l)).mpr
  refine ⟨root, fun v => reachFrom_sound l root [root] es ?_ v ?_⟩
  · intro u hu
    have he : u = root := List.mem_singleton.mp hu
    exact he ▸ Reachable.rfl
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ (List.mem_finRange v))

theorem disconnected_of_edge_cut {n : ℕ} (l : Labels n) (s : List (Fin n)) (u v : Fin n)
    (hu : u ∈ s) (hv : v ∉ s)
    (hcut : l.all (fun e => s.contains e.1 == s.contains e.2) = true) :
    ¬ (graphOf l).Connected := by
  intro hc
  obtain ⟨w⟩ := hc.preconnected u v
  have hw {a b} (p : (graphOf l).Walk a b) : a ∈ s → b ∈ s := by
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
      intro ha
      apply ih
      have he := (adjacent_iff ..).mpr hab
      rw [adjacent, Bool.and_eq_true, Bool.or_eq_true] at he
      rcases he.2 with hab' | hba'
      · have h := beq_iff_eq.mp (List.all_eq_true.mp hcut (a,b) (List.contains_iff_mem.mp hab'))
        exact List.contains_iff_mem.mp (h.symm.trans (List.contains_iff_mem.mpr ha))
      · have h := beq_iff_eq.mp (List.all_eq_true.mp hcut (b,a) (List.contains_iff_mem.mp hba'))
        exact List.contains_iff_mem.mp (h.trans (List.contains_iff_mem.mpr ha))
  exact hv (hw w hu)

/-- Search for an injective assignment obeying a compatibility check on each pair. -/
def assignment {n m : ℕ} (allowed : Fin n × Fin m → Fin n × Fin m → Bool)
    (images : List (Fin m)) (assigned : List (Fin n × Fin m)) : List (Fin n) → Bool
  | [] => true
  | u :: todo => images.any fun v =>
      assigned.all (fun p => v != p.2 && allowed (u,v) p) &&
        assignment allowed images ((u,v) :: assigned) todo

theorem assignment_of_injective {n m : ℕ}
    (allowed : Fin n × Fin m → Fin n × Fin m → Bool)
    (f : Fin n → Fin m) (hinj : Function.Injective f)
    (hok : ∀ a b, allowed (a, f a) (b, f b) = true)
    (todo : List (Fin n)) (hd : todo.Nodup)
    (assigned : List (Fin n × Fin m))
    (hmap : ∀ p ∈ assigned, p.2 = f p.1 ∧ p.1 ∉ todo) :
    assignment allowed (List.finRange m) assigned todo = true := by
  induction todo generalizing assigned with
  | nil => rfl
  | cons u todo ih =>
    obtain ⟨hu, hd⟩ := List.nodup_cons.mp hd
    apply List.any_eq_true.mpr
    refine ⟨f u, List.mem_finRange _, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply List.all_eq_true.mpr
      rintro ⟨a,b⟩ hm
      obtain ⟨hb, ha⟩ := hmap _ hm
      change b = f a at hb
      subst b
      change a ∉ u :: todo at ha
      rw [Bool.and_eq_true]
      exact ⟨bne_iff_ne.mpr fun he => ha (hinj he ▸ List.mem_cons_self),
        hok u a⟩
    · apply ih hd
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨rfl, hu⟩
      · exact ⟨(hmap p hp).1, fun h => (hmap p hp).2 (List.mem_cons_of_mem _ h)⟩

/-- Necessary pair conditions for an adjacency-preserving bijection. -/
def isoSearch {n m : ℕ} (a : Labels n) (b : Labels m) : Bool :=
  assignment (fun p q => adjacent a p.1 q.1 == adjacent b p.2 q.2)
    (List.finRange m) [] (List.finRange n)

theorem isoSearch_of_iso {n m : ℕ} {a : Labels n} {b : Labels m}
    (i : graphOf a ≃g graphOf b) : isoSearch a b = true := by
  apply assignment_of_injective _ i i.toEquiv.injective _ _ (List.nodup_finRange n)
  · simp
  · intro u v
    apply beq_iff_eq.mpr
    exact Bool.eq_iff_iff.mpr ((adjacent_iff ..).trans (i.map_adj_iff.symm.trans (adjacent_iff ..).symm))

/-- Prune an involution as soon as an assigned pair violates adjacency, involutivity,
    or the requirement that an unordered edge move. -/
def witnessSearch {n : ℕ} (l : Labels n) : Bool :=
  assignment (fun p q =>
    (adjacent l p.1 q.1 == adjacent l p.2 q.2) &&
    ((p.2 == q.1) == (q.2 == p.1)) &&
    (!adjacent l p.1 q.1 ||
      !(((p.2 == p.1) && (q.2 == q.1)) || ((p.2 == q.1) && (q.2 == p.1)))))
    (List.finRange n) [] (List.finRange n)

theorem witnessSearch_of_hasEdgeFree {n : ℕ} {l : Labels n}
    (h : HasEdgeFree (graphOf l)) : witnessSearch l = true := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨hinv, hmove⟩ := (edgeFree_iff_endpoints i).mp hi
  apply assignment_of_injective _ i i.toEquiv.injective _ _ (List.nodup_finRange n)
  · simp
  · intro u v
    have hAdj : adjacent l u v = adjacent l (i u) (i v) :=
      Bool.eq_iff_iff.mpr ((adjacent_iff ..).trans (i.map_adj_iff.symm.trans (adjacent_iff ..).symm))
    have hInv : (i u == v) = (i v == u) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor <;> intro h
      · rw [← h, hinv]
      · rw [← h, hinv]
    change ((adjacent l u v == adjacent l (i u) (i v)) &&
      ((i u == v) == (i v == u)) &&
      (!adjacent l u v || !(((i u == u) && (i v == v)) || ((i u == v) && (i v == u))))) = true
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨beq_iff_eq.mpr hAdj, beq_iff_eq.mpr hInv⟩, ?_⟩
    cases ha : adjacent l u v
    · rfl
    · have hm := hmove ((adjacent_iff l u v).mp ha)
      simp
      tauto

theorem localFast_false_of_search {n : ℕ} {l : Labels n}
    (h : witnessSearch l = false) : localFast l = false := by
  cases hl : localFast l with
  | false => rfl
  | true => exact Bool.noConfusion (h.symm.trans (witnessSearch_of_hasEdgeFree ((localFast_iff l).mp hl)))

theorem usable_of_connected {n : ℕ} [Nontrivial (Fin n)] (l : Labels n)
    (hc : (graphOf l).Connected) (he : edgeCount l ≤ 8) (hl : localFast l = true) :
    usableFast 8 l = true := by
  refine (usableFast_iff 8 l).mpr ⟨hc, ?_, he, Or.inr ((localFast_iff l).mp hl)⟩
  intro u
  have hm : u ∈ (graphOf l).support := hc.preconnected.support_eq_univ ▸ Set.mem_univ u
  exact hm

theorem unusable_of_disconnected {n : ℕ} (l : Labels n) (h : ¬ (graphOf l).Connected) :
    usableFast 8 l = false := by simp [usableFast, h]


/-- Intrinsic eligibility for a connected component at a given edge budget. -/
def TerminalEligible {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ (∀ u, ∃ v, G.Adj u v) ∧ Nat.card G.edgeSet ≤ d ∧
    (2 * Nat.card G.edgeSet ≤ d ∨ HasEdgeFree G)

theorem terminalEligible_of_iso {n : ℕ} {d : ℕ} {G H : SimpleGraph (Fin n)}
    (i : G ≃g H) (h : TerminalEligible d G) : TerminalEligible d H := by
  have he : Nat.card G.edgeSet = Nat.card H.edgeSet := Nat.card_congr i.mapEdgeSet
  refine ⟨h.1.map i.toHom i.toEquiv.surjective, ?_, he ▸ h.2.2.1, ?_⟩
  · intro u
    obtain ⟨v, hv⟩ := h.2.1 (i.symm u)
    exact ⟨i v, by simpa only [i.apply_symm_apply] using i.map_adj_iff.mpr hv⟩
  · exact h.2.2.2.imp (fun h' => he ▸ h') (hasEdgeFree_of_iso i)

theorem usableFast_iff_eligible {n : ℕ} (d : ℕ) (l : Labels n) :
    usableFast d l = true ↔ TerminalEligible d (graphOf l) := by
  rw [TerminalEligible, ← edgeCount_eq]
  exact usableFast_iff d l

/-- Isomorphism classes represented by a list of labelled graphs. -/
def Represented {n : ℕ} (G : SimpleGraph (Fin n)) (ls : List (Labels n)) : Prop :=
  ∃ a ∈ ls, Nonempty (G ≃g graphOf a)

/-- Terminal coverage preserves precisely the eligible isomorphism classes of the input. -/
def TerminalCovers {n : ℕ} (d : ℕ) (ls selected : List (Labels n)) : Prop :=
  ∀ G : SimpleGraph (Fin n), Represented G selected ↔
    TerminalEligible d G ∧ Represented G ls

theorem terminalCovers_filter {n d : ℕ} (ls : List (Labels n)) :
    TerminalCovers d ls (ls.filter (usableFast d)) := by
  intro G
  constructor
  · rintro ⟨a, ha, ⟨i⟩⟩
    obtain ⟨hm, hu⟩ := List.mem_filter.mp ha
    exact ⟨terminalEligible_of_iso i.symm ((usableFast_iff_eligible d a).mp hu),
      a, hm, ⟨i⟩⟩
  · rintro ⟨h, a, ha, ⟨i⟩⟩
    exact ⟨a, List.mem_filter.mpr ⟨ha, (usableFast_iff_eligible d a).mpr
      (terminalEligible_of_iso i h)⟩, ⟨i⟩⟩

theorem represented_append {n : ℕ} (G : SimpleGraph (Fin n)) (a b : List (Labels n)) :
    Represented G (a ++ b) ↔ Represented G a ∨ Represented G b := by
  constructor
  · rintro ⟨l, hl, hi⟩
    rcases List.mem_append.mp hl with h | h
    · exact Or.inl ⟨l, h, hi⟩
    · exact Or.inr ⟨l, h, hi⟩
  · rintro (⟨l, hl, hi⟩ | ⟨l, hl, hi⟩)
    · exact ⟨l, List.mem_append_left _ hl, hi⟩
    · exact ⟨l, List.mem_append_right _ hl, hi⟩

theorem terminalCovers_append {n d : ℕ} {a b c e : List (Labels n)}
    (h₁ : TerminalCovers d a c) (h₂ : TerminalCovers d b e) :
    TerminalCovers d (a ++ b) (c ++ e) := by
  intro G
  rw [represented_append, represented_append, h₁ G, h₂ G]
  tauto

end AndresRezan.ConnectedCensus
