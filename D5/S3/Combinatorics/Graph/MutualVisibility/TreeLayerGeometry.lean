/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: Branch hull and occupied outside components in tree visibility layers. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.Model
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! The fixed-cardinality layer is induced from the original mutual-visibility graph.
Its slides preserve the branch hull and the occupied components outside it. -/

set_option autoImplicit false

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayer

section

/-! ## Branch geometry and slide invariants -/

open scoped symmDiff
open D5.S3.Combinatorics.Graph.MutualVisibility (Visible MixedMove Configuration reconfiguration)

variable {V : Type*} [DecidableEq V]

private abbrev Delete (H : SimpleGraph V) (v : V) := H.induce {z : V | z ≠ v}

omit [DecidableEq V] in
private theorem delete_reachable_iff_path_avoids {H : SimpleGraph V} (hH : H.IsTree)
    {v : V} (a b : {z : V // z ≠ v}) {p : H.Walk a.val b.val} (hp : p.IsPath) :
    (Delete H v).Reachable a b ↔ v ∉ p.support := by
  constructor
  · intro hr
    obtain ⟨q, hq⟩ := hr.exists_isPath
    let f := (SimpleGraph.Embedding.induce (G := H) {z : V | z ≠ v}).toHom
    have hmap : (q.map f).IsPath := hq.map Subtype.val_injective
    have heq : q.map f = p := congrArg Subtype.val
      ((hH.isAcyclic.subsingleton_path _ _).elim ⟨q.map f, hmap⟩ ⟨p, hp⟩)
    intro hv
    have hm : v ∈ (q.map f).support := heq ▸ hv
    rw [Walk.support_map] at hm
    obtain ⟨w, _, hw⟩ := List.mem_map.mp hm
    exact w.property hw
  · intro hv
    have hs : ∀ z ∈ p.support, z ∈ ({z : V | z ≠ v} : Set V) :=
      fun z hz he => hv (he ▸ hz)
    exact (p.induce _ hs).reachable

variable [Fintype V]

private noncomputable def occupied (H : SimpleGraph V) (S : Finset V) (v : V) :
    Finset (Delete H v).ConnectedComponent := by
  classical
  exact (Finset.univ.filter fun w : {z : V // z ≠ v} => w.val ∈ S).image
    (Delete H v).connectedComponentMk

private theorem mem_occupied {H : SimpleGraph V} {S : Finset V} {v : V}
    {c : (Delete H v).ConnectedComponent} :
    c ∈ occupied H S v ↔ ∃ w : {z : V // z ≠ v},
      w.val ∈ S ∧ (Delete H v).connectedComponentMk w = c := by
  classical
  simp [occupied]

private theorem occupied_insert_self (H : SimpleGraph V) (R : Finset V) (v : V) :
    occupied H (insert v R) v = occupied H R v := by
  ext c
  simp [mem_occupied, Finset.mem_insert]

private theorem occupied_insert_of_ne (H : SimpleGraph V) (R : Finset V) {x v : V} (hx : x ≠ v) :
    (by
      classical
      exact occupied H (insert x R) v = insert ((Delete H v).connectedComponentMk ⟨x, hx⟩)
        (occupied H R v)) := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨w, hw, hcw⟩ := mem_occupied.mp hc
    rcases Finset.mem_insert.mp hw with he | hw
    · have hwx : w = ⟨x, hx⟩ := Subtype.ext he
      exact Finset.mem_insert.mpr (Or.inl (hcw.symm.trans (congrArg _ hwx)))
    · exact Finset.mem_insert_of_mem (mem_occupied.mpr ⟨w, hw, hcw⟩)
  · intro hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact mem_occupied.mpr ⟨⟨x, hx⟩, Finset.mem_insert_self _ _, rfl⟩
    · obtain ⟨w, hw, hcw⟩ := mem_occupied.mp hc
      exact mem_occupied.mpr ⟨w, Finset.mem_insert_of_mem hw, hcw⟩

private theorem occupied_card_le_one_of_mem {H : SimpleGraph V} {S : Finset V} {v : V}
    (hH : H.IsTree) (hv : v ∈ S) (hs : Visible H S) : (occupied H S v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c hc d hd
  obtain ⟨a, ha, rfl⟩ := mem_occupied.mp hc
  obtain ⟨b, hb, rfl⟩ := mem_occupied.mp hd
  by_cases hab : a.val = b.val
  · rw [(Subtype.ext hab : a = b)]
  obtain ⟨p, hlen, havoid⟩ := hs a.val ha b.val hb hab
  apply SimpleGraph.ConnectedComponent.sound
  apply (delete_reachable_iff_path_avoids hH a b (p.isPath_of_length_eq_dist hlen)).mpr
  intro hm
  exact (havoid v hm hv).elim (fun h => a.property h.symm) (fun h => b.property h.symm)

/-- Vertices with tokens in at least three branches of the deleted-vertex tree. -/
noncomputable def branchVertices (H : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => 3 ≤ (occupied H S v).card

/-- The union of paths joining pairs of vertices of the given set, including trivial paths. -/
def pathHull (H : SimpleGraph V) (B : Finset V) : Set V :=
  {v | ∃ a ∈ B, ∃ b ∈ B, ∃ p : H.Walk a b, p.IsPath ∧ v ∈ p.support}

private theorem slide_occupied_eq_off_endpoints {H : SimpleGraph V} {x y v : V}
    (hxy : H.Adj x y) (hx : x ≠ v) (hy : y ≠ v) (R : Finset V) :
    occupied H (insert x R) v = occupied H (insert y R) v := by
  have he := SimpleGraph.ConnectedComponent.sound
    (show (Delete H v).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy).reachable
  rw [occupied_insert_of_ne H R hx, occupied_insert_of_ne H R hy, he]

private theorem occupied_card_le_two_at_slide_endpoint {H : SimpleGraph V} (hH : H.IsTree)
    {x y : V} (hxy : x ≠ y) (R : Finset V) (hS : Visible H (insert x R)) :
    (occupied H (insert y R) x).card ≤ 2 := by
  classical
  have h := occupied_card_le_one_of_mem hH (Finset.mem_insert_self x R) hS
  rw [occupied_insert_self] at h
  rw [occupied_insert_of_ne H R hxy.symm]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ h)

private theorem branchVertices_eq_of_slide {H : SimpleGraph V} (hH : H.IsTree)
    {x y : V} (hxy : H.Adj x y) (R : Finset V)
    (hS : Visible H (insert x R)) (hT : Visible H (insert y R)) :
    branchVertices H (insert x R) = branchVertices H (insert y R) := by
  classical
  ext v
  simp only [branchVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : x = v
  · subst v
    have hs := occupied_card_le_one_of_mem hH (Finset.mem_insert_self x R) hS
    have ht := occupied_card_le_two_at_slide_endpoint hH hxy.ne R hS
    omega
  by_cases hy : y = v
  · subst v
    have hs := occupied_card_le_two_at_slide_endpoint hH hxy.ne.symm R hT
    have ht := occupied_card_le_one_of_mem hH (Finset.mem_insert_self y R) hT
    omega
  rw [slide_occupied_eq_off_endpoints hxy hx hy R]

omit [Fintype V] in
private theorem mixedMove_same_card_iff_slide {H : SimpleGraph V} {S T : Finset V}
    (hcard : S.card = T.card) :
    MixedMove H S T ↔ ∃ x y, H.Adj x y ∧ x ∉ S ∩ T ∧ y ∉ S ∩ T ∧
      S = insert x (S ∩ T) ∧ T = insert y (S ∩ T) := by
  classical
  constructor
  · rintro ⟨_, h | ⟨x, y, hx, hy, hxy⟩⟩
    · have hdisj : Disjoint (S \ T) (T \ S) :=
        Finset.disjoint_left.mpr fun z hz hz' =>
          (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp hz').1
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj] at h
      have := Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard
      omega
    · have hx' := Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)
      have hy' := Finset.mem_sdiff.mp (hy.symm ▸ Finset.mem_singleton_self y)
      refine ⟨x, y, hxy, by simp [hx'.2], by simp [hy'.2], ?_, ?_⟩
      · ext z
        by_cases hz : z ∈ T
        · have hzx : z ≠ x := fun he => hx'.2 (he ▸ hz)
          simp [hz, hzx]
        · have he : z ∈ S ↔ z = x := by
            simpa only [Finset.mem_sdiff, hz, not_false_eq_true, and_true,
              Finset.mem_singleton] using Finset.ext_iff.mp hx z
          simpa [hz] using he
      · ext z
        by_cases hz : z ∈ S
        · have hzy : z ≠ y := fun he => hy'.2 (he ▸ hz)
          simp [hz, hzy]
        · have he : z ∈ T ↔ z = y := by
            simpa only [Finset.mem_sdiff, hz, not_false_eq_true, and_true,
              Finset.mem_singleton] using Finset.ext_iff.mp hy z
          simpa [hz] using he
  · rintro ⟨x, y, hxy, hx, hy, hs, ht⟩
    have hxS : x ∈ S := hs.symm ▸ Finset.mem_insert_self _ _
    have hyT : y ∈ T := ht.symm ▸ Finset.mem_insert_self _ _
    have hxT : x ∉ T := fun h => hx (Finset.mem_inter.mpr ⟨hxS, h⟩)
    have hyS : y ∉ S := fun h => hy (Finset.mem_inter.mpr ⟨h, hyT⟩)
    refine ⟨fun h => hxT (h ▸ hxS), Or.inr ⟨x, y, ?_, ?_, hxy⟩⟩
    · ext z
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · intro hz
        exact (Finset.mem_insert.mp (hs ▸ hz.1)).resolve_right
          (fun hh => hz.2 (Finset.mem_inter.mp hh).2)
      · rintro rfl
        exact ⟨hxS, hxT⟩
    · ext z
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · intro hz
        exact (Finset.mem_insert.mp (ht ▸ hz.1)).resolve_right
          (fun hh => hz.2 (Finset.mem_inter.mp hh).1)
      · rintro rfl
        exact ⟨hyT, hyS⟩

private theorem branchVertices_eq_of_mixedMove {H : SimpleGraph V} (hH : H.IsTree)
    {S T : Finset V} (hS : Visible H S) (hT : Visible H T) (hcard : S.card = T.card)
    (hm : MixedMove H S T) : branchVertices H S = branchVertices H T := by
  obtain ⟨x, y, hxy, _, _, hs, ht⟩ := (mixedMove_same_card_iff_slide hcard).mp hm
  simpa only [← hs, ← ht] using branchVertices_eq_of_slide hH hxy (S ∩ T)
    (hs ▸ hS) (ht ▸ hT)

private theorem branchHull_eq_of_mixedMove {H : SimpleGraph V} (hH : H.IsTree)
    {S T : Finset V} (hS : Visible H S) (hT : Visible H T) (hcard : S.card = T.card)
    (hm : MixedMove H S T) :
    pathHull H (branchVertices H S) = pathHull H (branchVertices H T) :=
  congrArg (pathHull H) (branchVertices_eq_of_mixedMove hH hS hT hcard hm)

omit [DecidableEq V] [Fintype V] in
private theorem rooted_edge_iff_delete_reachable {H : SimpleGraph V} (hH : H.IsTree)
    {v n t : V} (hn : H.Adj v n) (ht : t ≠ v) {p : H.Walk v t} (hp : p.IsPath) :
    s(v, n) ∈ p.edges ↔ (Delete H v).Reachable ⟨n, hn.ne.symm⟩ ⟨t, ht⟩ := by
  constructor
  · intro he
    cases p with
    | nil => exact (ht rfl).elim
    | @cons _ u _ h q =>
      have hnu : n = u := by simpa using hp.eq_snd_of_mem_edges he
      subst n
      obtain ⟨_, hv⟩ := (Walk.cons_isPath_iff h q).mp hp
      have hs : ∀ z ∈ q.support, z ∈ ({z : V | z ≠ v} : Set V) :=
        fun z hz heq => hv (heq ▸ hz)
      exact (q.induce _ hs).reachable
  · intro hr
    obtain ⟨q, hq⟩ := hr.exists_isPath
    let f := (SimpleGraph.Embedding.induce (G := H) {z : V | z ≠ v}).toHom
    have hmap : (q.map f).IsPath := hq.map Subtype.val_injective
    have hv : v ∉ (q.map f).support := by
      rw [Walk.support_map]
      intro hm
      obtain ⟨w, _, he⟩ := List.mem_map.mp hm
      exact w.property he
    have heq : Walk.cons hn (q.map f) = p :=
      congrArg Subtype.val ((hH.isAcyclic.subsingleton_path _ _).elim
        ⟨_, hmap.cons hv⟩ ⟨_, hp⟩)
    have he : s(v, n) ∈ (Walk.cons hn (q.map f)).edges := List.mem_cons_self
    exact heq ▸ he

omit [DecidableEq V] [Fintype V] in
private theorem neighbor_component_bijective {H : SimpleGraph V} (hH : H.IsTree) (v : V) :
    Function.Bijective (fun n : H.neighborSet v =>
      (Delete H v).connectedComponentMk ⟨n.val, n.property.ne.symm⟩) := by
  constructor
  · intro n m hnm
    have hnm' := SimpleGraph.ConnectedComponent.exact hnm
    have hm : H.Adj v m.val := m.property
    have he := (rooted_edge_iff_delete_reachable hH n.property hm.ne.symm hm.isPath_toWalk).mpr hnm'
    exact Subtype.ext (hm.isPath_toWalk.eq_snd_of_mem_edges he)
  · intro c
    refine SimpleGraph.ConnectedComponent.ind ?_ c
    intro t
    obtain ⟨p, hp⟩ := hH.connected.exists_isPath v t.val
    have ht := t.property
    have hnil : ¬p.Nil := Walk.not_nil_of_ne ht.symm
    have hn := p.adj_snd hnil
    exact ⟨⟨p.snd, hn⟩, SimpleGraph.ConnectedComponent.sound
      ((rooted_edge_iff_delete_reachable hH hn ht hp).mp (p.mk_start_snd_mem_edges hnil))⟩

omit [DecidableEq V] [Fintype V] in
private theorem path_edge_iff_separates_token_endpoints {H : SimpleGraph V} (hH : H.IsTree)
    {v n a b : V} (hn : H.Adj v n) {p : H.Walk a b} (hp : p.IsPath) :
    s(v, n) ∈ p.edges ↔
      (∃ ha : a ≠ v, (Delete H v).Reachable ⟨n, hn.ne.symm⟩ ⟨a, ha⟩ ∧
        ∀ hb : b ≠ v, ¬(Delete H v).Reachable ⟨n, hn.ne.symm⟩ ⟨b, hb⟩) ∨
      (∃ hb : b ≠ v, (Delete H v).Reachable ⟨n, hn.ne.symm⟩ ⟨b, hb⟩ ∧
        ∀ ha : a ≠ v, ¬(Delete H v).Reachable ⟨n, hn.ne.symm⟩ ⟨a, ha⟩) := by
  classical
  suffices h : ∀ hv : v ∈ p.support,
      (s(v, n) ∈ p.edges ↔
        (∃ ha : a ≠ v, (Delete H v).Reachable ⟨n, hn.ne.symm⟩ ⟨a, ha⟩) ∨
        (∃ hb : b ≠ v, (Delete H v).Reachable ⟨n, hn.ne.symm⟩ ⟨b, hb⟩)) by
    constructor
    · intro he
      have hv := p.fst_mem_support_of_mem_edges he
      have hsep : ∀ ha : a ≠ v, ∀ hb : b ≠ v,
          ¬(Delete H v).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
        fun ha hb hr => (delete_reachable_iff_path_avoids hH _ _ hp).mp hr hv
      rcases (h hv).mp he with ⟨ha, hra⟩ | ⟨hb, hrb⟩
      · exact Or.inl ⟨ha, hra, fun hb hrb => hsep ha hb (hra.symm.trans hrb)⟩
      · exact Or.inr ⟨hb, hrb, fun ha hra => hsep ha hb (hra.symm.trans hrb)⟩
    · intro he
      have hv : v ∈ p.support := by
        by_contra hv
        have ha : a ≠ v := fun he => hv (he ▸ p.start_mem_support)
        have hb : b ≠ v := fun he => hv (he ▸ p.end_mem_support)
        have hr := (delete_reachable_iff_path_avoids hH ⟨a, ha⟩ ⟨b, hb⟩ hp).mpr hv
        rcases he with ⟨ha, hra, hnrb⟩ | ⟨hb, hrb, hnra⟩
        · exact hnrb hb (hra.trans hr)
        · exact hnra ha (hrb.trans hr.symm)
      apply (h hv).mpr
      exact he.imp (fun ⟨ha, hr, _⟩ => ⟨ha, hr⟩) (fun ⟨hb, hr, _⟩ => ⟨hb, hr⟩)
  intro hv
  have hl := hp.takeUntil hv
  have hr := hp.dropUntil hv
  have edge_iff {t : V} {q : H.Walk v t} (hq : q.IsPath) :
      s(v, n) ∈ q.edges ↔ ∃ ht : t ≠ v,
        (Delete H v).Reachable ⟨n, hn.ne.symm⟩ ⟨t, ht⟩ := by
    by_cases ht : t = v
    · subst t
      have hnil : q = .nil := congrArg Subtype.val
        ((hH.isAcyclic.subsingleton_path _ _).elim ⟨_, hq⟩ ⟨_, Walk.IsPath.nil⟩)
      simp [hnil]
    · exact (rooted_edge_iff_delete_reachable hH hn ht hq).trans
        ⟨fun h => ⟨ht, h⟩, fun ⟨_, h⟩ => h⟩
  have hsplit := congrArg Walk.edges (p.take_spec hv)
  rw [Walk.edges_append] at hsplit
  rw [← hsplit, List.mem_append, ← edge_iff hl.reverse, ← edge_iff hr]
  simp [Walk.edges_reverse]

/-- The graph of edges on simple token-to-token paths, with isolated vertices off the hull. -/
/-- Edges of the union of paths joining pairs of tokens. -/
def steiner (H : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj v n := ∃ a ∈ S, ∃ b ∈ S, ∃ p : H.Walk a b, p.IsPath ∧ s(v, n) ∈ p.edges
  symm := ⟨by
    rintro v n ⟨a, ha, b, hb, p, hp, he⟩
    exact ⟨a, ha, b, hb, p, hp, Sym2.eq_swap ▸ he⟩⟩
  loopless := ⟨by
    rintro v ⟨a, _, b, _, p, _, he⟩
    exact (p.adj_of_mem_edges he).ne rfl⟩

private theorem steiner_adj_iff_occupied {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} {v n : V} (hv : v ∈ pathHull H S) (hn : H.Adj v n) :
    (steiner H S).Adj v n ↔
      (Delete H v).connectedComponentMk ⟨n, hn.ne.symm⟩ ∈ occupied H S v := by
  classical
  constructor
  · rintro ⟨a, ha, b, hb, p, hp, he⟩
    rcases (path_edge_iff_separates_token_endpoints hH hn hp).mp he with
      ⟨hav, hr, _⟩ | ⟨hbv, hr, _⟩
    · exact mem_occupied.mpr ⟨⟨a, hav⟩, ha, SimpleGraph.ConnectedComponent.sound hr.symm⟩
    · exact mem_occupied.mpr ⟨⟨b, hbv⟩, hb, SimpleGraph.ConnectedComponent.sound hr.symm⟩
  · intro hc
    obtain ⟨t, ht, htc⟩ := mem_occupied.mp hc
    have hnt := (SimpleGraph.ConnectedComponent.exact htc).symm
    suffices hs : ∃ b ∈ S, ∀ hb : b ≠ v,
        ¬(Delete H v).Reachable ⟨n, hn.ne.symm⟩ ⟨b, hb⟩ by
      obtain ⟨b, hb, hnb⟩ := hs
      obtain ⟨p, hp⟩ := hH.connected.exists_isPath t.val b
      exact ⟨t.val, ht, b, hb, p, hp,
        (path_edge_iff_separates_token_endpoints hH hn hp).mpr (Or.inl ⟨t.property, hnt, hnb⟩)⟩
    by_cases hvs : v ∈ S
    · exact ⟨v, hvs, fun h => (h rfl).elim⟩
    obtain ⟨a, ha, b, hb, p, hp, hvp⟩ := hv
    have hav : a ≠ v := fun h => hvs (h ▸ ha)
    have hbv : b ≠ v := fun h => hvs (h ▸ hb)
    by_cases hna : (Delete H v).Reachable ⟨n, hn.ne.symm⟩ ⟨a, hav⟩
    · exact ⟨b, hb, fun _ hnb =>
        (delete_reachable_iff_path_avoids hH ⟨a, hav⟩ ⟨b, hbv⟩ hp).mp
          (hna.symm.trans hnb) hvp⟩
    · exact ⟨a, ha, fun _ => hna⟩

theorem steiner_degree_eq_occupied_card {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} {v : V} (hv : v ∈ pathHull H S) :
    Nat.card ((steiner H S).neighborSet v) = (occupied H S v).card := by
  classical
  let f (n : (steiner H S).neighborSet v) : H.neighborSet v :=
    ⟨n.val, by obtain ⟨a, _, b, _, p, _, he⟩ := n.property; exact p.adj_of_mem_edges he⟩
  let g (n : H.neighborSet v) :=
    (Delete H v).connectedComponentMk ⟨n.val, n.property.ne.symm⟩
  let e (n : (steiner H S).neighborSet v) : ↑(occupied H S v) :=
    ⟨g (f n), (steiner_adj_iff_occupied hH hv (f n).property).mp n.property⟩
  have hbij := neighbor_component_bijective hH v
  have he : Function.Bijective e := by
    constructor
    · intro a b hab
      have h : f a = f b := hbij.1 (congrArg Subtype.val hab)
      exact Subtype.ext (congrArg (fun n : H.neighborSet v => n.val) h)
    · intro c
      obtain ⟨n, hn⟩ := hbij.2 c.val
      have hmem : g n ∈ occupied H S v := by
        change g n = c.val at hn
        rw [hn]
        exact c.property
      have hns := (steiner_adj_iff_occupied hH hv n.property).mpr hmem
      exact ⟨⟨n.val, hns⟩, Subtype.ext hn⟩
  rw [Nat.card_congr (Equiv.ofBijective e he)]
  simp [Nat.card_eq_fintype_card]

theorem visible_iff_occupied_card_le_one {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} :
    Visible H S ↔ ∀ v ∈ S, (occupied H S v).card ≤ 1 := by
  constructor
  · intro h v hv
    exact occupied_card_le_one_of_mem hH hv h
  · intro h a ha b hb _
    obtain ⟨p, hd⟩ := hH.connected.exists_walk_length_eq_dist a b
    refine ⟨p, hd, fun v hp hv => ?_⟩
    by_contra! hab
    let a' : {z : V // z ≠ v} := ⟨a, hab.1.symm⟩
    let b' : {z : V // z ≠ v} := ⟨b, hab.2.symm⟩
    have hca : (Delete H v).connectedComponentMk a' ∈ occupied H S v :=
      mem_occupied.mpr ⟨a', ha, rfl⟩
    have hcb : (Delete H v).connectedComponentMk b' ∈ occupied H S v :=
      mem_occupied.mpr ⟨b', hb, rfl⟩
    have he := Finset.card_le_one.mp (h v hv) _ hca _ hcb
    exact (delete_reachable_iff_path_avoids hH a' b' (p.isPath_of_length_eq_dist hd)).mp
      (SimpleGraph.ConnectedComponent.exact he) hp

private theorem occupied_card_le_one_off_pathHull {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} {v : V} (hv : v ∉ pathHull H S) :
    (occupied H S v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c hc d hd
  obtain ⟨a, ha, rfl⟩ := mem_occupied.mp hc
  obtain ⟨b, hb, rfl⟩ := mem_occupied.mp hd
  obtain ⟨p, hp⟩ := hH.connected.exists_isPath a.val b.val
  exact SimpleGraph.ConnectedComponent.sound ((delete_reachable_iff_path_avoids hH a b hp).mpr
    (fun h => hv ⟨a.val, ha, b.val, hb, p, hp, h⟩))

theorem mem_branchVertices_iff_steiner_degree {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} {v : V} :
    v ∈ branchVertices H S ↔ 3 ≤ Nat.card ((steiner H S).neighborSet v) := by
  classical
  simp only [branchVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v ∈ pathHull H S
  · rw [steiner_degree_eq_occupied_card hH hv]
  · have hcard := occupied_card_le_one_off_pathHull hH hv
    have : IsEmpty ((steiner H S).neighborSet v) := ⟨by
      rintro ⟨n, a, ha, b, hb, p, hp, he⟩
      exact hv ⟨a, ha, b, hb, p, hp, p.fst_mem_support_of_mem_edges he⟩⟩
    have hzero : Nat.card ((steiner H S).neighborSet v) = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
    omega

omit [DecidableEq V] [Fintype V] in
theorem subset_pathHull (H : SimpleGraph V) (B : Finset V) : (↑B : Set V) ⊆ pathHull H B :=
  fun v hv => ⟨v, hv, v, hv, Walk.nil, Walk.IsPath.nil, Walk.start_mem_support _⟩

omit [DecidableEq V] [Fintype V] in
theorem pathHull_induce_preconnected {H : SimpleGraph V} (hH : H.IsTree) (B : Finset V) :
    (H.induce (pathHull H B)).Preconnected := by
  classical
  intro x y
  obtain ⟨a, ha, b, hb, p, hp, hxp⟩ := x.property
  obtain ⟨c, hc, d, hd, q, hq, hyq⟩ := y.property
  obtain ⟨r, hr⟩ := hH.connected.exists_isPath a c
  have hxa : (H.induce (pathHull H B)).Reachable ⟨a, subset_pathHull H B ha⟩ x :=
    ((p.takeUntil x.val hxp).induce (pathHull H B) (fun z hz =>
      ⟨a, ha, b, hb, p, hp, p.support_takeUntil_subset_support hxp hz⟩)).reachable
  have hac : (H.induce (pathHull H B)).Reachable
      ⟨a, subset_pathHull H B ha⟩ ⟨c, subset_pathHull H B hc⟩ :=
    (r.induce (pathHull H B) (fun z hz => ⟨a, ha, c, hc, r, hr, hz⟩)).reachable
  have hcy : (H.induce (pathHull H B)).Reachable ⟨c, subset_pathHull H B hc⟩ y :=
    ((q.takeUntil y.val hyq).induce (pathHull H B) (fun z hz =>
      ⟨c, hc, d, hd, q, hq, q.support_takeUntil_subset_support hyq hz⟩)).reachable
  exact hxa.symm.trans (hac.trans hcy)

omit [DecidableEq V] [Fintype V] in
theorem pathHull_least {H : SimpleGraph V} (hH : H.IsTree) {B : Finset V}
    {K : Set V} (hB : (↑B : Set V) ⊆ K) (hK : (H.induce K).Preconnected) :
    pathHull H B ⊆ K := by
  rintro v ⟨a, ha, b, hb, p, hp, hv⟩
  obtain ⟨q, hq⟩ := (hK ⟨a, hB ha⟩ ⟨b, hB hb⟩).exists_isPath
  let f := (SimpleGraph.Embedding.induce (G := H) K).toHom
  have hmap : (q.map f).IsPath := hq.map Subtype.val_injective
  have heq : q.map f = p := congrArg Subtype.val
    ((hH.isAcyclic.subsingleton_path _ _).elim ⟨q.map f, hmap⟩ ⟨p, hp⟩)
  have hm : v ∈ (q.map f).support := heq ▸ hv
  rw [Walk.support_map] at hm
  obtain ⟨w, _, hw⟩ := List.mem_map.mp hm
  exact hw ▸ w.property

private theorem branch_component_occupied_at_other_vertex {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} {a v : V} (ha : a ∈ branchVertices H S) (hav : a ≠ v) :
    (Delete H v).connectedComponentMk ⟨a, hav⟩ ∈ occupied H S v := by
  classical
  have ha' : 3 ≤ (occupied H S a).card := (Finset.mem_filter.mp ha).2
  let c := (Delete H a).connectedComponentMk ⟨v, hav.symm⟩
  obtain ⟨d, hd, hdc⟩ := Finset.exists_mem_ne (by omega : 1 < (occupied H S a).card) c
  obtain ⟨t, ht, htd⟩ := mem_occupied.mp hd
  have hneq : t.val ≠ v := by
    intro he
    apply hdc
    have hsub : t = ⟨v, hav.symm⟩ := Subtype.ext he
    rw [hsub] at htd
    exact htd.symm
  obtain ⟨p, hp⟩ := hH.connected.exists_isPath t.val v
  have hap : a ∈ p.support := by
    by_contra h
    have hr := (delete_reachable_iff_path_avoids hH t ⟨v, hav.symm⟩ hp).mpr h
    exact hdc (htd.symm.trans (SimpleGraph.ConnectedComponent.sound hr))
  have hr := (delete_reachable_iff_path_avoids hH ⟨t.val, hneq⟩ ⟨a, hav⟩
    (hp.takeUntil hap)).mpr (Walk.endpoint_notMem_support_takeUntil hp hap hav.symm)
  exact mem_occupied.mpr ⟨⟨t.val, hneq⟩, ht, SimpleGraph.ConnectedComponent.sound hr⟩

theorem branchHull_disjoint_tokens {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} (hS : Visible H S) :
    Disjoint (pathHull H (branchVertices H S)) (↑S : Set V) := by
  classical
  rw [Set.disjoint_left]
  intro v hv hvs
  have hsmall := occupied_card_le_one_of_mem hH hvs hS
  have hnb : v ∉ branchVertices H S := fun h => by
    have hlarge : 3 ≤ (occupied H S v).card := (Finset.mem_filter.mp h).2
    omega
  obtain ⟨a, ha, b, hb, p, hp, hvp⟩ := hv
  have hav : a ≠ v := fun h => hnb (h ▸ ha)
  have hbv : b ≠ v := fun h => hnb (h ▸ hb)
  have hac := branch_component_occupied_at_other_vertex hH ha hav
  have hbc := branch_component_occupied_at_other_vertex hH hb hbv
  have hr := SimpleGraph.ConnectedComponent.exact (Finset.card_le_one.mp hsmall _ hac _ hbc)
  exact (delete_reachable_iff_path_avoids hH ⟨a, hav⟩ ⟨b, hbv⟩ hp).mp hr hvp

/-- The induced graph on the complement of a vertex set. -/
abbrev Outside (H : SimpleGraph V) (K : Set V) := H.induce {z : V | z ∉ K}

/-- The number of tokens in a connected component of the complement. -/
noncomputable def outsideOccupancy (H : SimpleGraph V) (K : Set V) (S : Finset V)
    (c : (Outside H K).ConnectedComponent) : ℕ := by
  classical
  exact (S.filter fun z => ∃ hz : z ∉ K, (Outside H K).connectedComponentMk ⟨z, hz⟩ = c).card

omit [Fintype V] in
theorem outsideOccupancy_eq_of_slide {H : SimpleGraph V} {K : Set V} {R : Finset V}
    {x y : V} (hxy : H.Adj x y) (hx : x ∉ K) (hy : y ∉ K) (hxR : x ∉ R) (hyR : y ∉ R)
    (c : (Outside H K).ConnectedComponent) :
    outsideOccupancy H K (insert x R) c = outsideOccupancy H K (insert y R) c := by
  classical
  have he := SimpleGraph.ConnectedComponent.sound
    (show (Outside H K).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy).reachable
  let P (z : V) := ∃ hz : z ∉ K, (Outside H K).connectedComponentMk ⟨z, hz⟩ = c
  have hpx : P x ↔ P y :=
    ⟨fun ⟨_, h⟩ => ⟨hy, he.symm.trans h⟩, fun ⟨_, h⟩ => ⟨hx, he.trans h⟩⟩
  change ((insert x R).filter P).card = ((insert y R).filter P).card
  rw [Finset.filter_insert, Finset.filter_insert]
  by_cases h : P x
  · have h' := hpx.mp h
    simp only [ite_eq_left h, ite_eq_left h']
    rw [Finset.card_insert_of_notMem (fun hx => hxR (Finset.mem_filter.mp hx).1),
      Finset.card_insert_of_notMem (fun hy => hyR (Finset.mem_filter.mp hy).1)]
  · simp [h, hpx.not.mp h]

private theorem branchHull_outsideOccupancy_eq_of_mixedMove {H : SimpleGraph V} (hH : H.IsTree)
    {S T : Finset V} (hS : Visible H S) (hT : Visible H T) (hcard : S.card = T.card)
    (hm : MixedMove H S T)
    (c : (Outside H (pathHull H (branchVertices H S))).ConnectedComponent) :
    outsideOccupancy H (pathHull H (branchVertices H S)) S c =
    outsideOccupancy H (pathHull H (branchVertices H S)) T c := by
  obtain ⟨x, y, hxy, hxR, hyR, hs, ht⟩ := (mixedMove_same_card_iff_slide hcard).mp hm
  let K := pathHull H (branchVertices H S)
  have hx : x ∉ K := fun h =>
    Set.disjoint_left.mp (branchHull_disjoint_tokens hH hS) h
      (hs.symm ▸ Finset.mem_insert_self _ _)
  have hy : y ∉ K := fun h =>
    Set.disjoint_left.mp (branchHull_disjoint_tokens hH hT)
      (branchHull_eq_of_mixedMove hH hS hT hcard hm ▸ h)
      (ht.symm ▸ Finset.mem_insert_self _ _)
  simpa only [← hs, ← ht] using outsideOccupancy_eq_of_slide hxy hx hy hxR hyR c

/-- The induced layer on visible configurations of cardinality `k`. -/
omit [Fintype V] in
abbrev Layer (H : SimpleGraph V) (k : ℕ) :=
  (reconfiguration H).induce {S | S.val.card = k}

omit [Fintype V] in
theorem layer_adj_iff_slide {H : SimpleGraph V} {k : ℕ}
    (a b : {S : Configuration H // S.val.card = k}) :
    (Layer H k).Adj a b ↔
      ∃ x y, H.Adj x y ∧ x ∉ a.val.val ∩ b.val.val ∧ y ∉ a.val.val ∩ b.val.val ∧
        a.val.val = insert x (a.val.val ∩ b.val.val) ∧
        b.val.val = insert y (a.val.val ∩ b.val.val) :=
  mixedMove_same_card_iff_slide (a.property.trans b.property.symm)

theorem layer_component_branch_signature {H : SimpleGraph V} (hH : H.IsTree) {k : ℕ}
    {a b : {S : Configuration H //
      S.val.card = k}}
    (hc : (Layer H k).connectedComponentMk a = (Layer H k).connectedComponentMk b) :
    branchVertices H a.val.val = branchVertices H b.val.val ∧
    pathHull H (branchVertices H a.val.val) = pathHull H (branchVertices H b.val.val) ∧
    ∀ c : (Outside H (pathHull H (branchVertices H a.val.val))).ConnectedComponent,
      outsideOccupancy H (pathHull H (branchVertices H a.val.val)) a.val.val c =
      outsideOccupancy H (pathHull H (branchVertices H a.val.val)) b.val.val c := by
  have hr := ((Layer H k).reachable_iff_reflTransGen a b).mp
    (SimpleGraph.ConnectedComponent.exact hc)
  clear hc
  induction hr with
  | refl => exact ⟨rfl, rfl, fun _ => rfl⟩
  | @tail p q _ hadj ih =>
    have hm : MixedMove H p.val.val q.val.val := hadj
    have hcard := p.property.trans q.property.symm
    have hs := branchVertices_eq_of_mixedMove hH p.val.property q.val.property hcard hm
    have ho := branchHull_outsideOccupancy_eq_of_mixedMove hH p.val.property q.val.property hcard hm
    refine ⟨ih.1.trans hs, congrArg (pathHull H) (ih.1.trans hs), fun c => (ih.2.2 c).trans ?_⟩
    revert c
    rw [ih.2.1]
    exact ho

omit [DecidableEq V] [Fintype V] in
private theorem exists_attachment_of_walk {H : SimpleGraph V} {K : Set V} {u w : V}
    (p : H.Walk u w) (hw : w ∈ K) (hu : u ∉ K) :
    ∃ a : K, ∃ b : {z : V // z ∉ K}, H.Adj a.val b.val ∧
      (Outside H K).Reachable ⟨u, hu⟩ b := by
  classical
  induction p with
  | nil => exact (hu hw).elim
  | @cons u v w huv p ih =>
    by_cases hv : v ∈ K
    · exact ⟨⟨v, hv⟩, ⟨u, hu⟩, huv.symm, Reachable.rfl⟩
    · obtain ⟨a, b, hab, hr⟩ := ih hw hv
      have hstep : (Outside H K).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      exact ⟨a, b, hab, hstep.reachable.trans hr⟩

omit [DecidableEq V] [Fintype V] in
theorem outside_attachment_existsUnique {H : SimpleGraph V} (hH : H.IsTree)
    {K : Set V} (hk : K.Nonempty) (hK : (H.induce K).Preconnected)
    (c : (Outside H K).ConnectedComponent) :
    ∃! e : K × {z : V // z ∉ K},
      H.Adj e.1.val e.2.val ∧ (Outside H K).connectedComponentMk e.2 = c := by
  obtain ⟨t, rfl⟩ := Quot.exists_rep c
  obtain ⟨w, hw⟩ := hk
  obtain ⟨p⟩ := hH.connected t.val w
  obtain ⟨a, b, hab, hb⟩ := exists_attachment_of_walk p hw t.property
  refine ⟨⟨a, b⟩, ⟨hab, SimpleGraph.ConnectedComponent.sound hb.symm⟩, ?_⟩
  rintro ⟨d, e⟩ ⟨hde, he⟩
  have hbe := hb.symm.trans (SimpleGraph.ConnectedComponent.exact he).symm
  let j := H.induceHomOfLE (show {z : V | z ∉ K} ⊆ {z : V | z ≠ a.val} from
    fun z hz heq => hz (heq.symm ▸ a.property))
  have hbr : (Delete H a.val).Reachable ⟨b.val, hab.ne.symm⟩
      ⟨e.val, fun h => e.property (h.symm ▸ a.property)⟩ := hbe.map j.toHom
  have hda : d = a := by
    by_contra h
    have hd : d.val ≠ a.val := fun hv => h (Subtype.ext hv)
    have hed : (Delete H a.val).Adj
        ⟨e.val, fun h => e.property (h.symm ▸ a.property)⟩ ⟨d.val, hd⟩ :=
      hde.symm
    obtain ⟨q, hq⟩ := (hK a d).exists_isPath
    let f := (SimpleGraph.Embedding.induce (G := H) K).toHom
    have hmap : (q.map f).IsPath := hq.map Subtype.val_injective
    have hedge := (rooted_edge_iff_delete_reachable hH hab hd hmap).mpr
      (hbr.trans hed.reachable)
    have hmem := (q.map f).snd_mem_support_of_mem_edges hedge
    rw [Walk.support_map] at hmem
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem
    exact b.property (hz ▸ z.property)
  subst d
  have hc := SimpleGraph.ConnectedComponent.sound hbr
  have hne := (neighbor_component_bijective hH a.val).1
    (a₁ := (⟨b.val, hab⟩ : H.neighborSet a.val)) (a₂ := ⟨e.val, hde⟩) hc
  have heb : e = b := Subtype.ext ((congrArg Subtype.val hne).symm)
  cases heb
  rfl

omit [DecidableEq V] [Fintype V] in
private theorem path_eq_of_isPath {H : SimpleGraph V} (hH : H.IsTree)
    {a b : V} {p q : H.Walk a b} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hH.isAcyclic.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)

omit [DecidableEq V] [Fintype V] in
private theorem visible_path_member {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} (hS : Visible H S) {a b z : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {p : H.Walk a b} (hp : p.IsPath) (hz : z ∈ S) (hzp : z ∈ p.support) :
    z = a ∨ z = b := by
  obtain ⟨q, hq, hv⟩ := hS a ha b hb hab
  exact hv z (path_eq_of_isPath hH hp (q.isPath_of_length_eq_dist hq) ▸ hzp) hz

private theorem branch_on_path_of_three_tokens {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} (hS : Visible H S) {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {p : H.Walk x y} (hp : p.IsPath) :
    ∃ m ∈ p.support, m ∈ branchVertices H S := by
  classical
  obtain ⟨m, hm, hmin⟩ := p.support.toFinset.exists_min_image (H.dist z)
    ⟨x, List.mem_toFinset.mpr p.start_mem_support⟩
  have hmp := List.mem_toFinset.mp hm
  obtain ⟨q, hq, hd⟩ := hH.connected.exists_path_of_dist z m
  have hinter : ∀ w ∈ q.support, w ∈ p.support → w = m := by
    intro w hwq hwp
    by_contra hwm
    have he : H.dist z w + H.dist w m = H.dist z m := by
      have hl := length_eq_dist_of_subwalk hd (q.isSubwalk_takeUntil hwq)
      have hr := length_eq_dist_of_subwalk hd (q.isSubwalk_dropUntil hwq)
      rw [← hl, ← hr, ← Walk.length_append, q.take_spec hwq, hd]
    have hpos := (hH.connected w m).pos_dist_of_ne hwm
    have hle := hmin w (List.mem_toFinset.mpr hwp)
    omega
  have happend {t : V} {r : H.Walk m t} (hr : r.IsPath)
      (hsub : ∀ w ∈ r.support, w ∈ p.support) : (q.append r).IsPath := by
    refine (Walk.isPath_append q r).mpr ⟨hq, hr.tail, List.disjoint_left.mpr ?_⟩
    intro w hw hwr
    have hwm := hinter w hw (hsub w (List.mem_of_mem_tail hwr))
    have hnodup := hr.support_nodup
    rw [← List.cons_head_tail r.support_ne_nil, r.head_support] at hnodup
    exact (List.nodup_cons.mp hnodup).1 (hwm ▸ hwr)
  let rx := (p.takeUntil m hmp).reverse
  let ry := p.dropUntil m hmp
  have hqx : (q.append rx).IsPath :=
    happend (hp.takeUntil hmp).reverse (fun w hw => p.support_takeUntil_subset_support hmp (by
      simpa [rx] using hw))
  have hqy : (q.append ry).IsPath :=
    happend (hp.dropUntil hmp) (fun _ hw => p.support_dropUntil_subset_support hmp hw)
  have hxm : x ≠ m := by
    intro he
    have hw : x ∈ (q.append ry).support :=
      (Walk.mem_support_append_iff _ _).mpr (Or.inl (he.symm ▸ q.end_mem_support))
    exact (visible_path_member hH hS hz hy hyz.symm hqy hx hw).elim hxz hxy
  have hym : y ≠ m := by
    intro he
    have hw : y ∈ (q.append rx).support :=
      (Walk.mem_support_append_iff _ _).mpr (Or.inl (he.symm ▸ q.end_mem_support))
    exact (visible_path_member hH hS hz hx hxz.symm hqx hy hw).elim hyz hxy.symm
  have hzm : z ≠ m := fun he =>
    (visible_path_member hH hS hx hy hxy hp hz (he.symm ▸ hmp)).elim hxz.symm hyz.symm
  let X := (Delete H m).connectedComponentMk ⟨x, hxm⟩
  let Y := (Delete H m).connectedComponentMk ⟨y, hym⟩
  let Z := (Delete H m).connectedComponentMk ⟨z, hzm⟩
  have hX : X ∈ occupied H S m := mem_occupied.mpr ⟨⟨x, hxm⟩, hx, rfl⟩
  have hY : Y ∈ occupied H S m := mem_occupied.mpr ⟨⟨y, hym⟩, hy, rfl⟩
  have hZ : Z ∈ occupied H S m := mem_occupied.mpr ⟨⟨z, hzm⟩, hz, rfl⟩
  have hXY : X ≠ Y := fun he =>
    (delete_reachable_iff_path_avoids hH ⟨x, hxm⟩ ⟨y, hym⟩ hp).mp
      (SimpleGraph.ConnectedComponent.exact he) hmp
  have hZX : Z ≠ X := fun he =>
    (delete_reachable_iff_path_avoids hH ⟨z, hzm⟩ ⟨x, hxm⟩ hqx).mp
      (SimpleGraph.ConnectedComponent.exact he)
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl q.end_mem_support))
  have hZY : Z ≠ Y := fun he =>
    (delete_reachable_iff_path_avoids hH ⟨z, hzm⟩ ⟨y, hym⟩ hqy).mp
      (SimpleGraph.ConnectedComponent.exact he)
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl q.end_mem_support))
  refine ⟨m, hmp, ?_⟩
  have hc := Finset.two_lt_card_iff.mpr ⟨Z, X, Y, hZ, hX, hY, hZX, hZY, hXY⟩
  simp only [branchVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem branchHull_outsideOccupancy_le_one {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} (hS : Visible H S) (hB : (branchVertices H S).Nonempty)
    (c : (Outside H (pathHull H (branchVertices H S))).ConnectedComponent) :
    outsideOccupancy H (pathHull H (branchVertices H S)) S c ≤ 1 := by
  classical
  let K := pathHull H (branchVertices H S)
  obtain ⟨a, ha⟩ := hB
  have haK : a ∈ K := subset_pathHull H _ ha
  change (S.filter fun t => ∃ ht : t ∉ K, (Outside H K).connectedComponentMk ⟨t, ht⟩ = c).card ≤ 1
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨hxS, hxK, hxc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hyK, hyc⟩ := Finset.mem_filter.mp hy
  by_contra hxy
  let j := H.induceHomOfLE (show {z : V | z ∉ K} ⊆ {z : V | z ≠ a} from
    fun t ht he => ht (he.symm ▸ haK))
  let d := (Delete H a).connectedComponentMk (j ⟨x, hxK⟩)
  have hac : 3 ≤ (occupied H S a).card := (Finset.mem_filter.mp ha).2
  obtain ⟨e, he, hed⟩ := Finset.exists_mem_ne (by omega : 1 < (occupied H S a).card) d
  obtain ⟨z, hzS, hze⟩ := mem_occupied.mp he
  have hdz {t : V} : ∀ ht : t ∉ K, (Outside H K).connectedComponentMk ⟨t, ht⟩ = c → t ≠ z.val := by
    intro ht hc heq
    subst t
    have hr : (Outside H K).Reachable ⟨z.val, ht⟩ ⟨x, hxK⟩ :=
      SimpleGraph.ConnectedComponent.exact (hc.trans hxc.symm)
    have hd' : (Delete H a).connectedComponentMk z = d :=
      SimpleGraph.ConnectedComponent.sound (hr.map j.toHom)
    exact hed (hze.symm.trans hd')
  obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact
    (hxc.trans hyc.symm)).exists_isPath
  let f := (SimpleGraph.Embedding.induce (G := H) {t : V | t ∉ K}).toHom
  have hmap : (p.map f).IsPath := hp.map Subtype.val_injective
  obtain ⟨m, hm, hmB⟩ := branch_on_path_of_three_tokens hH hS hxS hyS hzS hxy
    (hdz hxK hxc) (hdz hyK hyc) hmap
  have hm' : m ∈ p.support.map f := (Walk.support_map f p) ▸ hm
  obtain ⟨w, _, hw⟩ := List.mem_map.mp hm'
  change w.val = m at hw
  exact w.property (hw.symm ▸ subset_pathHull H _ hmB)

theorem branchVertices_nonempty_iff_three_le_card {H : SimpleGraph V} (hH : H.IsTree)
    {S : Finset V} (hS : Visible H S) :
    (branchVertices H S).Nonempty ↔ 3 ≤ S.card := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    have hc : 3 ≤ (occupied H S m).card := (Finset.mem_filter.mp hm).2
    obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (occupied H S m).card)
    obtain ⟨a, ha, rfl⟩ := mem_occupied.mp hA
    obtain ⟨b, hb, rfl⟩ := mem_occupied.mp hB
    obtain ⟨c, hc, rfl⟩ := mem_occupied.mp hC
    exact Finset.two_lt_card_iff.mpr ⟨a.val, b.val, c.val, ha, hb, hc,
      fun he => hAB (congrArg _ (Subtype.ext he)),
      fun he => hAC (congrArg _ (Subtype.ext he)),
      fun he => hBC (congrArg _ (Subtype.ext he))⟩
  · intro h
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
    obtain ⟨p, hp⟩ := hH.connected.exists_isPath x y
    obtain ⟨m, _, hm⟩ := branch_on_path_of_three_tokens hH hS hx hy hz hxy hxz hyz hp
    exact ⟨m, hm⟩

end

end D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayer
