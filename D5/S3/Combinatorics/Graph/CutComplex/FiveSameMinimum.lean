/- GID: D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The five-set comparison and exchanges with a fixed minimum neighbor subset. -/

import D5.S3.Combinatorics.Graph.CutComplex.FourSameMinimum

/-!
# Five-cut exchanges with the same minimum neighbors

Within a minimum block, compare the neighbor subset and then the contact
subset by cardinality and lexicographic order. Compare the free vertices
using the block's free-vertex ranking.
-/

set_option autoImplicit false

namespace HexFive

open HexFour

variable {V : Type*} (G : SimpleGraph V)

private theorem induced_reach [DecidableEq V] {T : Finset V} {a b : V}
    (ha : a ∈ T) (hb : b ∈ T) (hab : G.Adj a b) :
    (G.induce (↑T : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  (show (G.induce (↑T : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab).reachable

private theorem disconnected_of_separation [DecidableEq V] {T : Finset V} {p : V → Prop}
    {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hpa : p a) (hpb : ¬ p b)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, p x → ¬ p y → ¬ G.Adj x y) :
    ¬ (G.induce (↑T : Set V)).Connected := by
  intro hConn
  let H := G.induce (↑T : Set V)
  have stays {x y : (↑T : Set V)} (h : Relation.ReflTransGen H.Adj x y) :
      p x.val → p y.val := by
    induction h with
    | refl => exact id
    | @tail x y _ hxy ih =>
      intro hstart
      by_contra hy
      exact hsep x.val x.property y.val y.property (ih hstart) hy hxy
  exact hpb (stays ((SimpleGraph.reachable_iff_reflTransGen (G := H) _ _).mp
    (hConn ⟨a, ha⟩ ⟨b, hb⟩)) hpa)

private theorem connected_insert_pair [DecidableEq V] {B : Finset V} {d x y : V}
    (hd : d ∈ B)
    (hB : (G.induce (↑B : Set V)).Connected)
    (hPair : ForbiddenTailPair G d x y) :
    (G.induce (↑(insert x (insert y B)) : Set V)).Connected := by
  let T := insert x (insert y B)
  have sub : B ⊆ T := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  let lift : G.induce (↑B : Set V) →g G.induce (↑T : Set V) :=
    ⟨fun a => ⟨a.val, sub a.property⟩, fun h => h⟩
  have toCore {v : V} (hv : v ∈ B) :
      (G.induce (↑T : Set V)).Reachable ⟨d, sub hd⟩ ⟨v, sub hv⟩ :=
    (hB ⟨d, hd⟩ ⟨v, hv⟩).map lift
  have hx : x ∈ T := Finset.mem_insert_self _ _
  have hy : y ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have both : (G.induce (↑T : Set V)).Reachable ⟨d, sub hd⟩ ⟨x, hx⟩ ∧
      (G.induce (↑T : Set V)).Reachable ⟨d, sub hd⟩ ⟨y, hy⟩ := by
    rcases hPair with ⟨hdx, hdy⟩ | ⟨hxy, hdx | hdy⟩
    · exact ⟨induced_reach G (sub hd) hx hdx, induced_reach G (sub hd) hy hdy⟩
    · have rx := induced_reach G (sub hd) hx hdx
      exact ⟨rx, rx.trans (induced_reach G hx hy hxy)⟩
    · have ry := induced_reach G (sub hd) hy hdy
      exact ⟨ry.trans (induced_reach G hy hx hxy.symm), ry⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨d, sub hd⟩, ?_⟩
  rintro ⟨v, hv⟩
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact both.1
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact both.2
  exact toCore hv

/-- Two fresh vertices with a single possible attachment to a connected core
give a connected induced graph exactly in the forbidden-pair configurations. -/
private theorem connected_insert_pair_iff_forbidden [DecidableEq V]
    {B : Finset V} {d x y : V} (hd : d ∈ B)
    (hB : (G.induce (↑B : Set V)).Connected)
    (hx : x ∉ B) (hy : y ∉ B)
    (hAttachX : ∀ b ∈ B, G.Adj b x → b = d)
    (hAttachY : ∀ b ∈ B, G.Adj b y → b = d) :
    (G.induce (↑(insert x (insert y B)) : Set V)).Connected ↔
      ForbiddenTailPair G d x y := by
  refine ⟨?_, connected_insert_pair G hd hB⟩
  intro hConn
  by_contra hForbid
  let T := insert x (insert y B)
  have hdT : d ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)
  have hxT : x ∈ T := Finset.mem_insert_self _ _
  have hyT : y ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  by_cases hxy : G.Adj x y
  · refine disconnected_of_separation G (p := (· ∈ B)) hdT hxT hd hx ?_ hConn
    intro a _ b hb ha hOutside hab
    rcases Finset.mem_insert.mp hb with rfl | hb
    · have had := hAttachX a ha hab
      exact hForbid (Or.inr ⟨hxy, Or.inl (had ▸ hab)⟩)
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · have had := hAttachY a ha hab
        exact hForbid (Or.inr ⟨hxy, Or.inr (had ▸ hab)⟩)
      · exact hOutside hb
  · have isolated {v w : V} (hv : v ∈ T) (hvB : v ∉ B)
        (hvw : ¬ G.Adj v w) (hV : T = insert v (insert w B))
        (hMiss : ∀ b ∈ B, ¬ G.Adj b v) : False := by
      refine disconnected_of_separation G (p := (· ≠ v)) hdT hv
        (fun he => hvB (he ▸ hd)) (not_not_intro rfl) ?_ hConn
      intro a ha b _ hav hb hab
      have hbv : b = v := not_ne_iff.mp hb
      subst b
      rw [hV] at ha
      have ha := (Finset.mem_insert.mp ha).resolve_left hav
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hvw hab.symm
      · exact hMiss a ha hab
    by_cases hdx : G.Adj d x
    · refine isolated hyT hy (fun h => hxy h.symm) (Finset.insert_comm _ _ _) ?_
      intro b hb hby
      have hbd := hAttachY b hb hby
      exact hForbid (Or.inl ⟨hdx, hbd ▸ hby⟩)
    · refine isolated hxT hx hxy rfl ?_
      intro b hb hbx
      exact hdx (hAttachX b hb hbx ▸ hbx)

@[simp] private theorem mem_minimumNeighbors {u x : V} {T : Finset V} :
    x ∈ minimumNeighbors G u T ↔ x ∈ T ∧ G.Adj u x := by
  classical
  simp [minimumNeighbors]

section Order

variable [LinearOrder V]

@[simp] private theorem mem_minimumTail {u x : V} {T : Finset V} :
    x ∈ minimumTail G u T ↔ x ∈ T ∧ x ≠ u ∧ ¬ G.Adj u x := by
  classical
  simp only [minimumTail, Finset.mem_filter, Finset.mem_erase]
  tauto

/-- A tail vertex touches the neighbor set when it has an edge to a member. -/
def Touches (C : Finset V) (x : V) : Prop :=
  ∃ b ∈ C, G.Adj b x

noncomputable def minimumContacts (u : V) (T : Finset V) : Finset V := by
  classical
  exact (minimumTail G u T).filter (Touches G (minimumNeighbors G u T))

noncomputable def minimumFree (u : V) (T : Finset V) : Finset V := by
  classical
  exact (minimumTail G u T).filter (fun x => ¬ Touches G (minimumNeighbors G u T) x)

@[simp] private theorem mem_minimumContacts {u x : V} {T : Finset V} :
    x ∈ minimumContacts G u T ↔
      x ∈ minimumTail G u T ∧ Touches G (minimumNeighbors G u T) x := by
  classical
  simp [minimumContacts]

@[simp] private theorem mem_minimumFree {u x : V} {T : Finset V} :
    x ∈ minimumFree G u T ↔
      x ∈ minimumTail G u T ∧ ¬ Touches G (minimumNeighbors G u T) x := by
  classical
  simp [minimumFree]

/-- The secondary ranking is used exactly when there is one neighbor and one contact. -/
noncomputable def freeRank (C P : Finset V) (x : V) : ℕ ×ₗ V := by
  classical
  exact toLex (if C.card = 1 ∧ P.card = 1 ∧ Touches G P x then 1 else 0, x)

omit [LinearOrder V] in
private theorem freeRank_singleton (b d : V) :
    freeRank G {b} {d} = oneNeighborRank G d := by
  funext x
  classical
  simp [freeRank, oneNeighborRank, Touches]

def SizeThenLex (A B : Finset V) : Prop :=
  A.card < B.card ∨ (A.card = B.card ∧ FirstDifference id A B)

private theorem sizeThenLex_card {A B : Finset V} (h : SizeThenLex A B) :
    A.card ≤ B.card :=
  h.elim Nat.le_of_lt (fun h => h.1.le)

/-- The five-set comparison within a common minimum block. -/
def SameMinimumBefore (u : V) (S T : Finset V) : Prop :=
  SizeThenLex (minimumNeighbors G u S) (minimumNeighbors G u T) ∨
  (minimumNeighbors G u S = minimumNeighbors G u T ∧
    (SizeThenLex (minimumContacts G u S) (minimumContacts G u T) ∨
    (minimumContacts G u S = minimumContacts G u T ∧
      FirstDifference (freeRank G (minimumNeighbors G u T) (minimumContacts G u T))
        (minimumFree G u S) (minimumFree G u T))))

/-- A single exchange to an earlier five-set in the same minimum block. -/
def SameMinimumExchange (u : V) (S T : DisconnectedSet G 5) : Prop :=
  ∃ U : DisconnectedSet G 5, u ∈ U.val ∧ U.val ⊆ S.val ∪ T.val ∧
    SameMinimumBefore G u U.val T.val ∧ ∃ x ∈ S.val \ T.val, U.val \ T.val = {x}

private theorem reconstruct {u : V} {T : Finset V} (hu : u ∈ T) :
    T = insert u (minimumNeighbors G u T ∪ minimumTail G u T) := by
  classical
  ext x
  by_cases hxu : x = u
  · simp [hxu, hu]
  · by_cases hux : G.Adj u x <;> simp [hxu, hux]

private theorem card_neighbors_add_tail {u : V} {T : Finset V} (hu : u ∈ T) :
    (minimumNeighbors G u T).card + (minimumTail G u T).card + 1 = T.card := by
  classical
  have h : minimumNeighbors G u T = (T.erase u).filter (G.Adj u) := by
    ext x
    simp only [mem_minimumNeighbors, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hx, ha⟩ => ⟨⟨ha.ne.symm, hx⟩, ha⟩, fun ⟨⟨_, hx⟩, ha⟩ => ⟨hx, ha⟩⟩
  rw [h, minimumTail, Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one hu]

private theorem card_contacts_add_free (u : V) (T : Finset V) :
    (minimumContacts G u T).card + (minimumFree G u T).card = (minimumTail G u T).card := by
  classical
  exact Finset.card_filter_add_card_filter_not _

private theorem contacts_union_free (u : V) (T : Finset V) :
    minimumContacts G u T ∪ minimumFree G u T = minimumTail G u T := by
  classical
  ext x
  simp only [Finset.mem_union, mem_minimumContacts, mem_minimumFree]
  by_cases h : Touches G (minimumNeighbors G u T) x <;> simp [h]

private theorem connected_core {u : V} {C P : Finset V}
    (hC : ∀ v ∈ C, G.Adj u v) (hP : ∀ x ∈ P, Touches G C x) :
    (G.induce (↑(insert u (C ∪ P)) : Set V)).Connected := by
  let B := insert u (C ∪ P)
  have hu : u ∈ B := Finset.mem_insert_self _ _
  have reachNeighbor (v : V) (hv : v ∈ C) :
      (G.induce (↑B : Set V)).Reachable ⟨u, hu⟩
        ⟨v, Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)⟩ :=
    induced_reach G hu _ (hC v hv)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨u, hu⟩, ?_⟩
  rintro ⟨v, hv⟩
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · exact SimpleGraph.Reachable.refl _
  rcases Finset.mem_union.mp hv' with hv' | hv'
  · exact reachNeighbor v hv'
  · obtain ⟨b, hb, hbv⟩ := hP v hv'
    exact (reachNeighbor b hb).trans (induced_reach G _ hv hbv)

private theorem pair_connected_iff {u b d x y : V}
    (hub : G.Adj u b) (hbd : G.Adj b d)
    (hx : x ≠ u ∧ x ≠ b ∧ x ≠ d ∧ ¬ G.Adj u x ∧ ¬ G.Adj b x)
    (hy : y ≠ u ∧ y ≠ b ∧ y ≠ d ∧ ¬ G.Adj u y ∧ ¬ G.Adj b y) :
    (G.induce (↑(insert x (insert y (insert u ({b} ∪ {d}))) : Finset V) : Set V)).Connected ↔
      ForbiddenTailPair G d x y := by
  have core := connected_core G (u := u) (C := {b}) (P := {d})
    (by simpa using hub) (by simpa [Touches] using hbd)
  refine connected_insert_pair_iff_forbidden G (d := d) (by simp) core ?_ ?_ ?_ ?_
  · simpa using And.intro hx.1 (And.intro hx.2.1 hx.2.2.1)
  · simpa using And.intro hy.1 (And.intro hy.2.1 hy.2.2.1)
  · intro v hv hadj
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (hx.2.2.2.1 hadj).elim
    · exact (hx.2.2.2.2 hadj).elim
    · rfl
  · intro v hv hadj
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (hy.2.2.2.1 hadj).elim
    · exact (hy.2.2.2.2 hadj).elim
    · rfl

theorem reconstruct_free {u : V} {T : Finset V} (hu : u ∈ T) :
    T = insert u (minimumNeighbors G u T ∪ minimumContacts G u T) ∪ minimumFree G u T := by
  simpa only [← Finset.insert_union, Finset.union_assoc, contacts_union_free] using reconstruct G hu

private theorem free_vertices {u x : V} {T : Finset V} (hx : x ∈ minimumFree G u T) :
    x ∈ T ∧ x ≠ u ∧ ¬ G.Adj u x ∧ ¬ Touches G (minimumNeighbors G u T) x := by
  simpa only [mem_minimumFree, mem_minimumTail, and_assoc] using hx

private theorem free_avoids_core {u x : V} {T : Finset V} (hx : x ∈ minimumFree G u T) :
    x ∉ insert u (minimumNeighbors G u T ∪ minimumContacts G u T) := by
  obtain ⟨_, hxu, hux, hmiss⟩ := free_vertices G hx
  simp only [Finset.mem_insert, Finset.mem_union, mem_minimumNeighbors, mem_minimumContacts]
  exact fun h => h.elim hxu (fun h => h.elim (fun hc => hux hc.2) (fun hp => hmiss hp.2))

private theorem free_pair_connected_iff {u b d x y : V} {T : Finset V}
    (hC : minimumNeighbors G u T = {b}) (hP : minimumContacts G u T = {d})
    (hx : x ∈ minimumFree G u T) (hy : y ∈ minimumFree G u T) :
    (G.induce (↑(insert u ({b} ∪ {d}) ∪ {x, y} : Finset V) : Set V)).Connected ↔
      ForbiddenTailPair G d x y := by
  have hub := ((mem_minimumNeighbors G).mp (hC.symm ▸ Finset.mem_singleton_self b)).2
  have hd := ((mem_minimumContacts G).mp (hP.symm ▸ Finset.mem_singleton_self d)).2
  have hbd : G.Adj b d := by simpa [hC, Touches] using hd
  have facts {v : V} (hv : v ∈ minimumFree G u T) :
      v ≠ u ∧ v ≠ b ∧ v ≠ d ∧ ¬ G.Adj u v ∧ ¬ G.Adj b v := by
    have hn := free_avoids_core G hv
    rw [hC, hP] at hn
    have hv' := free_vertices G hv
    exact ⟨hv'.2.1, fun h => hn (by simp [h]), fun h => hn (by simp [h]),
      hv'.2.2.1, by simpa [hC, Touches] using hv'.2.2.2⟩
  rw [Finset.union_comm, Finset.insert_union, Finset.singleton_union]
  exact pair_connected_iff G hub hbd (facts hx) (facts hy)

private theorem parts_of_core_union {u : V} {T R : Finset V}
    (hR : ∀ x ∈ R, x ≠ u ∧ ¬ G.Adj u x ∧ ¬ Touches G (minimumNeighbors G u T) x) :
    let U := insert u (minimumNeighbors G u T ∪ minimumContacts G u T) ∪ R
    minimumNeighbors G u U = minimumNeighbors G u T ∧
      minimumContacts G u U = minimumContacts G u T ∧ minimumFree G u U = R := by
  intro U
  have hC : minimumNeighbors G u U = minimumNeighbors G u T := by
    ext x
    simp only [mem_minimumNeighbors, U, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨(rfl | hc | hp) | hr, hux⟩
      · exact (G.irrefl hux).elim
      · exact hc
      · exact (((mem_minimumTail G).mp ((mem_minimumContacts G).mp hp).1).2.2 hux).elim
      · exact ((hR _ hr).2.1 hux).elim
    · intro h
      exact ⟨Or.inl (Or.inr (Or.inl h)), h.2⟩
  have hTail : minimumTail G u U = minimumContacts G u T ∪ R := by
    ext x
    simp only [mem_minimumTail, U, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨(rfl | hc | hp) | hr, hxu, hux⟩
      · exact (hxu rfl).elim
      · exact (hux ((mem_minimumNeighbors G).mp hc).2).elim
      · exact Or.inl hp
      · exact Or.inr hr
    · rintro (hp | hr)
      · have h := (mem_minimumTail G).mp ((mem_minimumContacts G).mp hp).1
        exact ⟨Or.inl (Or.inr (Or.inr hp)), h.2⟩
      · exact ⟨Or.inr hr, (hR _ hr).1, (hR _ hr).2.1⟩
  refine ⟨hC, ?_, ?_⟩
  · ext x
    rw [mem_minimumContacts, hC, hTail, Finset.mem_union]
    exact ⟨fun ⟨hx, ht⟩ => hx.elim id (fun hr => ((hR x hr).2.2 ht).elim),
      fun hx => ⟨Or.inl hx, ((mem_minimumContacts G).mp hx).2⟩⟩
  · ext x
    rw [mem_minimumFree, hC, hTail, Finset.mem_union]
    exact ⟨fun ⟨hx, hn⟩ => hx.resolve_left (fun hp => hn ((mem_minimumContacts G).mp hp).2),
      fun hx => ⟨Or.inr hx, (hR x hx).2.2⟩⟩

private theorem exchange_of_free {u : V} {S T : DisconnectedSet G 5} {R : Finset V} {x : V}
    (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hC : minimumNeighbors G u S.val = minimumNeighbors G u T.val)
    (hP : minimumContacts G u S.val = minimumContacts G u T.val)
    (hR : R ⊆ minimumFree G u S.val ∪ minimumFree G u T.val)
    (hCard : R.card = (minimumFree G u T.val).card)
    (hLex : FirstDifference (freeRank G (minimumNeighbors G u T.val) (minimumContacts G u T.val))
      R (minimumFree G u T.val))
    (hx : x ∈ minimumFree G u S.val \ minimumFree G u T.val)
    (hDiff : R \ minimumFree G u T.val = {x})
    (hDisconnected : ¬ (G.induce (↑(insert u (minimumNeighbors G u T.val ∪
      minimumContacts G u T.val) ∪ R) : Set V)).Connected) :
    SameMinimumExchange G u S T := by
  let B := insert u (minimumNeighbors G u T.val ∪ minimumContacts G u T.val)
  let U := B ∪ R
  have hT : T.val = B ∪ minimumFree G u T.val := reconstruct_free G huT
  have hS : S.val = B ∪ minimumFree G u S.val := by
    simpa only [hC, hP] using reconstruct_free G huS
  have hu : u ∈ U := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  obtain ⟨hc, hp, hf⟩ := parts_of_core_union G (T := T.val) (u := u) (R := R) (by
    intro v hv
    rcases Finset.mem_union.mp (hR hv) with hs | ht
    · simpa only [hC] using (free_vertices G hs).2
    · exact (free_vertices G ht).2)
  change minimumNeighbors G u U = _ at hc
  change minimumContacts G u U = _ at hp
  change minimumFree G u U = _ at hf
  have hCardU := card_neighbors_add_tail G hu
  have hCardT := card_neighbors_add_tail G huT
  have hSumU := card_contacts_add_free G u U
  have hSumT := card_contacts_add_free G u T.val
  rw [hc] at hCardU
  rw [hp, hf, hCard] at hSumU
  have hU : U.card = 5 := by have := T.property.1; omega
  refine ⟨⟨U, hU, hDisconnected⟩, hu, ?_, Or.inr ⟨hc, Or.inr ⟨hp, hf.symm ▸ hLex⟩⟩,
    x, ?_, ?_⟩
  · rw [hS, hT]
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    · rcases Finset.mem_union.mp (hR hv) with hv | hv
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hv)
  · obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
    rw [hS, hT]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hxS,
      fun h => (Finset.mem_union.mp h).elim
        (fun hb => free_avoids_core G hxS (by simpa only [hC, hP] using hb))
        hxT⟩
  · rw [hT]
    change (B ∪ R) \ (B ∪ minimumFree G u T.val) = _
    rw [← hDiff]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    have hAvoid (hv : v ∈ R) : v ∉ B := by
      rcases Finset.mem_union.mp (hR hv) with hs | ht
      · simpa only [hC, hP] using free_avoids_core G hs
      · exact free_avoids_core G ht
    tauto

/-- The ordered exchange with one fixed neighbor and one fixed contact.
The free pairs use the nonneighbors-first order at the contact. -/
private theorem exchange_fixed_contact_pair {u b d : V} {S T : DisconnectedSet G 5}
    (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hCS : minimumNeighbors G u S.val = {b}) (hCT : minimumNeighbors G u T.val = {b})
    (hPS : minimumContacts G u S.val = {d}) (hPT : minimumContacts G u T.val = {d})
    (hLex : FirstDifference (oneNeighborRank G d)
      (minimumFree G u S.val) (minimumFree G u T.val)) :
    SameMinimumExchange G u S T := by
  have card_pair {A : DisconnectedSet G 5} (hu : u ∈ A.val)
      (hC : minimumNeighbors G u A.val = {b}) (hP : minimumContacts G u A.val = {d}) :
      (minimumFree G u A.val).card = 2 := by
    have h₁ := card_neighbors_add_tail G hu
    have h₂ := card_contacts_add_free G u A.val
    rw [hC, Finset.card_singleton, A.property.1] at h₁
    rw [hP, Finset.card_singleton] at h₂
    omega
  have eligible {A : DisconnectedSet G 5} (hu : u ∈ A.val)
      (hC : minimumNeighbors G u A.val = {b}) (hP : minimumContacts G u A.val = {d}) :
      EligibleTail G d (minimumFree G u A.val) := by
    intro x y hx hy hxy hForbid
    have hPair : minimumFree G u A.val = {x,y} :=
      (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hx, hy])
        (by rw [Finset.card_pair hxy, card_pair hu hC hP])).symm
    apply A.property.2
    have h := reconstruct_free G hu
    rw [hC, hP, hPair] at h
    rw [h]
    exact (free_pair_connected_iff G hC hP hx hy).mpr hForbid
  have hCardT := card_pair huT hCT hPT
  obtain ⟨R, hCard, hR, hEligible, hEarlier, x, hx, hDiff⟩ :=
    eligibleTail_exchange G (card_pair huS hCS hPS) hCardT
      (eligible huS hCS hPS) (eligible huT hCT hPT) hLex
  refine exchange_of_free G huS huT (hCS.trans hCT.symm) (hPS.trans hPT.symm)
    hR (hCard.trans hCardT.symm) (by simpa [hCT, hPT, freeRank_singleton] using hEarlier)
    hx hDiff ?_
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hCard
  rw [hCT, hPT]
  have hfree {z : V} (hz : z ∈ ({v,w} : Finset V)) :
      z ≠ u ∧ z ≠ b ∧ z ≠ d ∧ ¬ G.Adj u z ∧ ¬ G.Adj b z := by
    have facts {A : Finset V} (hC : minimumNeighbors G u A = {b})
        (hP : minimumContacts G u A = {d}) (hzA : z ∈ minimumFree G u A) :
        z ≠ u ∧ z ≠ b ∧ z ≠ d ∧ ¬ G.Adj u z ∧ ¬ G.Adj b z := by
      have hn := free_avoids_core G hzA
      rw [hC, hP] at hn
      have hz' := free_vertices G hzA
      exact ⟨hz'.2.1, fun h => hn (by simp [h]), fun h => hn (by simp [h]),
        hz'.2.2.1, by simpa [hC, Touches] using hz'.2.2.2⟩
    exact (Finset.mem_union.mp (hR hz)).elim (facts hCS hPS) (facts hCT hPT)
  have hub := ((mem_minimumNeighbors G).mp (hCT.symm ▸ Finset.mem_singleton_self b)).2
  have hd := ((mem_minimumContacts G).mp (hPT.symm ▸ Finset.mem_singleton_self d)).2
  have hbd : G.Adj b d := by simpa [hCT, Touches] using hd
  rw [Finset.union_comm, Finset.insert_union, Finset.singleton_union]
  exact fun hc => hEligible (by simp) (by simp) hvw
    ((pair_connected_iff G hub hbd (hfree (by simp)) (hfree (by simp))).mp hc)

private theorem free_nonempty {u : V} {T : DisconnectedSet G 5} (hu : u ∈ T.val) :
    (minimumFree G u T.val).Nonempty := by
  by_contra h
  have hT := reconstruct_free G hu
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.union_empty] at hT
  have hCore := connected_core G (C := minimumNeighbors G u T.val)
    (P := minimumContacts G u T.val)
    (fun _ hv => ((mem_minimumNeighbors G).mp hv).2)
    (fun _ hv => ((mem_minimumContacts G).mp hv).2)
  exact T.property.2 (hT.symm ▸ hCore)

private theorem disconnected_of_free {u : V} {C F : Finset V}
    (hC : ∀ v ∈ C, G.Adj u v)
    (hF : ∀ x ∈ F, x ≠ u ∧ ¬ G.Adj u x ∧ ¬ Touches G C x)
    (hNonempty : F.Nonempty) :
    ¬ (G.induce (↑(insert u C ∪ F : Finset V) : Set V)).Connected := by
  obtain ⟨x, hx⟩ := hNonempty
  refine disconnected_of_separation G (p := (· ∈ insert u C))
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) (Finset.mem_union_right _ hx)
    (Finset.mem_insert_self _ _) ?_ ?_
  · intro h
    exact (Finset.mem_insert.mp h).elim (hF x hx).1 (fun hc => (hF x hx).2.1 (hC x hc))
  · intro v _ w hw hv hOutside hvw
    have hwF := (Finset.mem_union.mp hw).resolve_left hOutside
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact (hF w hwF).2.1 hvw
    · exact (hF w hwF).2.2 ⟨v, hv, hvw⟩

private theorem sdiff_insert_erase {T : Finset V} {x v : V} (hx : x ∉ T) :
    insert x (T.erase v) \ T = {x} := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  grind

private theorem lex_of_insert_erase {α : Type*} [LT α] {rank : V → α}
    {T : Finset V} {x v : V} (hx : x ∉ T) (hlt : rank x < rank v) :
    FirstDifference rank (insert x (T.erase v)) T := by
  refine ⟨x, by rw [sdiff_insert_erase hx]; simp, ?_⟩
  intro y hy
  have hyv : y = v := by
    obtain ⟨hyT, hyU⟩ := Finset.mem_sdiff.mp hy
    by_contra hn
    exact hyU (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn, hyT⟩))
  rwa [hyv]

/-- All five-set exchanges with the neighbor subset and contact subset fixed. -/
private theorem exchange_fixed_neighbors_contacts {u : V} {S T : DisconnectedSet G 5}
    (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hC : minimumNeighbors G u S.val = minimumNeighbors G u T.val)
    (hP : minimumContacts G u S.val = minimumContacts G u T.val)
    (hLex : FirstDifference (freeRank G (minimumNeighbors G u T.val) (minimumContacts G u T.val))
      (minimumFree G u S.val) (minimumFree G u T.val)) :
    SameMinimumExchange G u S T := by
  let C := minimumNeighbors G u T.val
  let P := minimumContacts G u T.val
  let F := minimumFree G u T.val
  let E := minimumFree G u S.val
  have counts {A : DisconnectedSet G 5} (hu : u ∈ A.val) :
      (minimumNeighbors G u A.val).card + (minimumContacts G u A.val).card +
        (minimumFree G u A.val).card = 4 := by
    have h₁ := card_neighbors_add_tail G hu
    have h₂ := card_contacts_add_free G u A.val
    rw [A.property.1] at h₁
    omega
  have hSum : C.card + P.card + F.card = 4 := counts huT
  have hCard : E.card = F.card := by
    have hs := counts huS
    rw [hC, hP] at hs
    change C.card + P.card + E.card = 4 at hs
    omega
  by_cases hEmpty : P = ∅
  · obtain ⟨x, hx, hEarlier⟩ := hLex
    obtain ⟨hxE, hxF⟩ := Finset.mem_sdiff.mp hx
    have hNotSub : ¬ F ⊆ E := by
      intro h
      have hEq : F = E := Finset.eq_of_subset_of_card_le h hCard.le
      have hMem : x ∈ F := by rw [hEq]; exact hxE
      exact hxF hMem
    obtain ⟨y, hy⟩ := Finset.sdiff_nonempty.mpr hNotSub
    let R := insert x (F.erase y)
    have hR : R ⊆ E ∪ F := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_union_left _ hxE
      · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hz)
    have hCardR : R.card = F.card := by
      dsimp [R]
      rw [Finset.card_insert_of_notMem (fun h => hxF (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one (Finset.mem_sdiff.mp hy).1]
    refine exchange_of_free G huS huT hC hP hR hCardR
      (lex_of_insert_erase hxF (hEarlier y hy)) hx (sdiff_insert_erase hxF) ?_
    change ¬ (G.induce (↑(insert u (C ∪ P) ∪ R : Finset V) : Set V)).Connected
    rw [hEmpty, Finset.union_empty]
    refine disconnected_of_free G (fun _ h => ((mem_minimumNeighbors G).mp h).2) ?_
      ⟨x, Finset.mem_insert_self _ _⟩
    intro z hz
    rcases Finset.mem_union.mp (hR hz) with hs | ht
    · simpa only [hC] using (free_vertices G hs).2
    · exact (free_vertices G ht).2
  · have hPpos := Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hEmpty)
    have hCpos : 0 < C.card := by
      obtain ⟨p, hp⟩ := Finset.nonempty_of_ne_empty hEmpty
      obtain ⟨c, hc, _⟩ := ((mem_minimumContacts G).mp hp).2
      exact Finset.card_pos.mpr ⟨c, hc⟩
    have hFpos : 0 < F.card := Finset.card_pos.mpr (free_nonempty G huT)
    by_cases hOne : F.card = 1
    · have hFirst := hLex
      obtain ⟨x, hx, _⟩ := hFirst
      change x ∈ E \ F at hx
      have hEDiff : E \ F = {x} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hCard.trans hOne)
        have hxE : x ∈ E := (Finset.mem_sdiff.mp hx).1
        have hEq : x = z := Finset.mem_singleton.mp (hz ▸ hxE)
        have hxF : x ∉ F := (Finset.mem_sdiff.mp hx).2
        rw [hz, ← hEq]
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨And.left, fun hy => ⟨hy, hy.symm ▸ hxF⟩⟩
      have hS := reconstruct_free G huS
      rw [hC, hP] at hS
      exact exchange_of_free G huS huT hC hP Finset.subset_union_left hCard hLex hx hEDiff
        (hS ▸ S.property.2)
    · have hCOne : C.card = 1 := by omega
      have hPOne : P.card = 1 := by omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hCOne
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hPOne
      change FirstDifference (freeRank G C P) E F at hLex
      rw [hb, hd, freeRank_singleton] at hLex
      exact exchange_fixed_contact_pair G huS huT (hC.trans hb) hb (hP.trans hd) hd hLex

/-- An earlier disconnected five-set obtained by replacing exactly one vertex,
with `u` present and its neighbor set fixed. -/
private def FixedNeighborsExchange (u : V) (S T : DisconnectedSet G 5) : Prop :=
  ∃ (U : DisconnectedSet G 5) (x y : V),
    x ∈ S.val \ T.val ∧ y ∈ T.val ∧ U.val = insert x (T.val.erase y) ∧
    U.val \ T.val = {x} ∧ T.val \ U.val = {y} ∧ u ∈ U.val ∧
    minimumNeighbors G u U.val = minimumNeighbors G u T.val ∧
    SameMinimumBefore G u U.val T.val

private theorem exact_of_sdiff {u : V} {S T U : DisconnectedSet G 5} {x : V}
    (hx : x ∈ S.val \ T.val) (hDiff : U.val \ T.val = {x})
    (hu : u ∈ U.val)
    (hC : minimumNeighbors G u U.val = minimumNeighbors G u T.val)
    (hBefore : SameMinimumBefore G u U.val T.val) :
    FixedNeighborsExchange G u S T := by
  have hAdded : (U.val \ T.val).card = 1 := by simp [hDiff]
  have hRemoved : (T.val \ U.val).card = 1 := by
    have h₁ := Finset.card_sdiff_add_card U.val T.val
    have h₂ := Finset.card_sdiff_add_card T.val U.val
    rw [Finset.union_comm T.val U.val] at h₂
    rw [T.property.1, hAdded] at h₁
    rw [U.property.1] at h₂
    omega
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hRemoved
  have hyT : y ∈ T.val := (Finset.mem_sdiff.mp (hy.symm ▸ Finset.mem_singleton_self y)).1
  refine ⟨U, x, y, hx, hyT, ?_, hDiff, hy, hu, hC, hBefore⟩
  ext z
  have h₁ : (z ∈ U.val ∧ z ∉ T.val) ↔ z = x := by
    rw [← Finset.mem_sdiff, hDiff, Finset.mem_singleton]
  have h₂ : (z ∈ T.val ∧ z ∉ U.val) ↔ z = y := by
    rw [← Finset.mem_sdiff, hy, Finset.mem_singleton]
  simp only [Finset.mem_insert, Finset.mem_erase]
  tauto

private theorem count_parts {u : V} {A : DisconnectedSet G 5} (hu : u ∈ A.val) :
    (minimumNeighbors G u A.val).card + (minimumContacts G u A.val).card +
      (minimumFree G u A.val).card = 4 := by
  have h₁ := card_neighbors_add_tail G hu
  have h₂ := card_contacts_add_free G u A.val
  rw [A.property.1] at h₁
  omega

private theorem free_sdiff_of_fixed_neighbors {u : V} {S T : Finset V} {x : V}
    (hC : minimumNeighbors G u S = minimumNeighbors G u T)
    (hx : x ∈ minimumFree G u S \ minimumFree G u T) :
    x ∈ S \ T := by
  obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxS, hxu, hux, hFree⟩ := free_vertices G hxS
  refine Finset.mem_sdiff.mpr ⟨hxS, fun ht => hxT ?_⟩
  exact (mem_minimumFree G).mpr ⟨(mem_minimumTail G).mpr ⟨ht, hxu, hux⟩, hC ▸ hFree⟩

private theorem exchange_free_for_contact {u : V} {S T : DisconnectedSet G 5} {x y : V}
    (huT : u ∈ T.val)
    (hC : minimumNeighbors G u S.val = minimumNeighbors G u T.val)
    (hx : x ∈ minimumFree G u S.val \ minimumFree G u T.val)
    (hy : y ∈ minimumContacts G u T.val)
    (hDisconnected : ¬ (G.induce (↑(insert x (T.val.erase y)) : Set V)).Connected) :
    FixedNeighborsExchange G u S T := by
  let U := insert x (T.val.erase y)
  have hxST := free_sdiff_of_fixed_neighbors G hC hx
  obtain ⟨_, hxu, hux, hFree⟩ := free_vertices G (Finset.mem_sdiff.mp hx).1
  rw [hC] at hFree
  obtain ⟨hyT, hyu, huy⟩ := (mem_minimumTail G).mp ((mem_minimumContacts G).mp hy).1
  have huU : u ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hyu, huT⟩)
  have hCU : minimumNeighbors G u U = minimumNeighbors G u T.val := by
    ext z
    simp only [mem_minimumNeighbors, U, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_, hzT⟩, huz⟩
      · exact (hux huz).elim
      · exact ⟨hzT, huz⟩
    · exact fun ⟨hzT, huz⟩ => ⟨Or.inr ⟨fun h => huy (h ▸ huz), hzT⟩, huz⟩
  have hPU : minimumContacts G u U = (minimumContacts G u T.val).erase y := by
    ext z
    simp only [mem_minimumContacts, mem_minimumTail, hCU, U, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨⟨rfl | ⟨hzy, hzT⟩, hzu, huz⟩, hzC⟩
      · exact (hFree hzC).elim
      · exact ⟨hzy, ⟨hzT, hzu, huz⟩, hzC⟩
    · exact fun ⟨hzy, ⟨hzT, hzu, huz⟩, hzC⟩ => ⟨⟨Or.inr ⟨hzy, hzT⟩, hzu, huz⟩, hzC⟩
  have hxT := (Finset.mem_sdiff.mp hxST).2
  have hCard : U.card = 5 := by
    dsimp [U]
    rw [Finset.card_insert_of_notMem (fun h => hxT (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hyT, T.property.1]
  have hEarlier : SameMinimumBefore G u U T.val := by
    refine Or.inr ⟨hCU, Or.inl (Or.inl ?_)⟩
    rw [hPU]
    exact Finset.card_erase_lt_of_mem hy
  exact exact_of_sdiff G (U := ⟨U, hCard, hDisconnected⟩) hxST
    (sdiff_insert_erase hxT) huU hCU hEarlier

private theorem disconnected_swap {u : V} {S T : DisconnectedSet G 5} {x y : V}
    (huT : u ∈ T.val)
    (hC : minimumNeighbors G u S.val = minimumNeighbors G u T.val)
    (hx : x ∈ minimumFree G u S.val \ minimumFree G u T.val)
    (hy : y ∈ minimumContacts G u T.val)
    (hMiss : ∀ d ∈ (minimumContacts G u T.val).erase y,
      ∀ z ∈ insert x (minimumFree G u T.val), ¬ G.Adj d z) :
    ¬ (G.induce (↑(insert x (T.val.erase y)) : Set V)).Connected := by
  let C := minimumNeighbors G u T.val
  let P := minimumContacts G u T.val
  let F := minimumFree G u T.val
  let B := insert u (C ∪ P.erase y)
  have hFree : ∀ z ∈ insert x F, z ≠ u ∧ ¬ G.Adj u z ∧ ¬ Touches G C z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simpa only [hC] using (free_vertices G (Finset.mem_sdiff.mp hx).1).2
    · exact (free_vertices G hz).2
  have hyu := ((mem_minimumTail G).mp ((mem_minimumContacts G).mp hy).1).2.1
  have hyC : y ∉ C := fun hc =>
    ((mem_minimumTail G).mp ((mem_minimumContacts G).mp hy).1).2.2
      ((mem_minimumNeighbors G).mp hc).2
  have hyF : y ∉ F := fun hf =>
    (free_vertices G hf).2.2.2 ((mem_minimumContacts G).mp hy).2
  have hShape : insert x (T.val.erase y) = B ∪ insert x F := by
    have hT : T.val = insert u (C ∪ P) ∪ F := reconstruct_free G huT
    conv_lhs => rw [hT]
    ext z
    simp only [B, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
    by_cases hz : z = y
    · subst z
      simp [hyu, hyC, hyF]
    · tauto
  have hxF : x ∈ insert x F := Finset.mem_insert_self _ _
  have hxB : x ∉ B := by
    intro hxB
    rcases Finset.mem_insert.mp hxB with hxu | hxB
    · exact (hFree x hxF).1 hxu
    rcases Finset.mem_union.mp hxB with hxc | hxp
    · exact (hFree x hxF).2.1 ((mem_minimumNeighbors G).mp hxc).2
    · exact (hFree x hxF).2.2 ((mem_minimumContacts G).mp (Finset.mem_of_mem_erase hxp)).2
  rw [hShape]
  have huB : u ∈ B := Finset.mem_insert_self _ _
  refine disconnected_of_separation G (p := (· ∈ B))
    (Finset.mem_union_left _ huB) (Finset.mem_union_right _ hxF) huB hxB ?_
  intro v _ z hz hv hzB hvz
  have hzF := (Finset.mem_union.mp hz).resolve_left hzB
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact (hFree z hzF).2.1 hvz
  rcases Finset.mem_union.mp hv with hvC | hvP
  · exact (hFree z hzF).2.2 ⟨v, hvC, hvz⟩
  · exact hMiss v hvP z hzF hvz

private theorem contact_before_of_ne {u : V} {S T : Finset V}
    (hC : minimumNeighbors G u S = minimumNeighbors G u T)
    (hBefore : SameMinimumBefore G u S T)
    (hPne : minimumContacts G u S ≠ minimumContacts G u T) :
    SizeThenLex (minimumContacts G u S) (minimumContacts G u T) := by
  rcases hBefore with h | ⟨_, h | ⟨h, _⟩⟩
  · rw [hC] at h
    rcases h with h | ⟨_, x, hx, _⟩
    · exact (Nat.lt_irrefl _ h).elim
    · simp at hx
  · exact h
  · exact (hPne h).elim

/-- When the later five-set has one contact and the contact subsets differ,
either replace that contact by a new free vertex or use the earlier set itself. -/
private theorem exchange_mixed_contacts_one {u : V} {S T : DisconnectedSet G 5}
    (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hC : minimumNeighbors G u S.val = minimumNeighbors G u T.val)
    (hBefore : SameMinimumBefore G u S.val T.val)
    (hPne : minimumContacts G u S.val ≠ minimumContacts G u T.val)
    (hOne : (minimumContacts G u T.val).card = 1) :
    FixedNeighborsExchange G u S T := by
  have hPBefore := contact_before_of_ne G hC hBefore hPne
  by_cases hNew : (minimumFree G u S.val \ minimumFree G u T.val).Nonempty
  · obtain ⟨x, hx⟩ := hNew
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hOne
    have hyP : y ∈ minimumContacts G u T.val := hy.symm ▸ Finset.mem_singleton_self y
    refine exchange_free_for_contact G huT hC hx hyP ?_
    refine disconnected_swap G huT hC hx hyP ?_
    intro d hd
    simp [hy] at hd
  · have hSub : minimumFree G u S.val ⊆ minimumFree G u T.val :=
      by_contra fun h => hNew (Finset.sdiff_nonempty.mpr h)
    have hCount := sizeThenLex_card hPBefore
    have hDiffSub : S.val \ T.val ⊆ minimumContacts G u S.val := by
      intro z hz
      obtain ⟨hzS, hzT⟩ := Finset.mem_sdiff.mp hz
      have hzParts := hzS
      rw [reconstruct_free G huS] at hzParts
      rcases Finset.mem_union.mp hzParts with hzCore | hzFree
      · rcases Finset.mem_insert.mp hzCore with rfl | hzCore
        · exact (hzT huT).elim
        rcases Finset.mem_union.mp hzCore with hzN | hzP
        · exact (hzT ((mem_minimumNeighbors G).mp (hC ▸ hzN)).1).elim
        · exact hzP
      · exact (hzT (free_vertices G (hSub hzFree)).1).elim
    have hNonempty : (S.val \ T.val).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hST
      have hEq : S.val = T.val :=
        Finset.eq_of_subset_of_card_le hST (T.property.1.trans S.property.1.symm).le
      exact hPne (by rw [hEq])
    have hCard : (S.val \ T.val).card = 1 := by
      have := Finset.card_le_card hDiffSub
      have := Finset.card_pos.mpr hNonempty
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hCard
    exact exact_of_sdiff G (hx.symm ▸ Finset.mem_singleton_self x) hx huS hC hBefore

private theorem contacts_le_two {u : V} {T : DisconnectedSet G 5}
    (huT : u ∈ T.val) : (minimumContacts G u T.val).card ≤ 2 := by
  have hCount := count_parts G huT
  by_contra h
  have hPpos : 0 < (minimumContacts G u T.val).card := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hPpos
  obtain ⟨b, hb, _⟩ := ((mem_minimumContacts G).mp hd).2
  have hCpos := Finset.card_pos.mpr (show (minimumNeighbors G u T.val).Nonempty from ⟨b, hb⟩)
  have hFpos := Finset.card_pos.mpr (free_nonempty G huT)
  omega

private theorem contact_misses_sole_free {u f d : V} {T : DisconnectedSet G 5}
    (huT : u ∈ T.val) (hF : minimumFree G u T.val = {f})
    (hd : d ∈ minimumContacts G u T.val) :
    ¬ G.Adj d f := by
  intro hdf
  have hCore := connected_core G (u := u) (C := minimumNeighbors G u T.val)
    (P := minimumContacts G u T.val)
    (fun _ hv => ((mem_minimumNeighbors G).mp hv).2)
    (fun _ hv => ((mem_minimumContacts G).mp hv).2)
  have hdCore : d ∈ insert u (minimumNeighbors G u T.val ∪ minimumContacts G u T.val) :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ hd)
  have hConn := connected_insert_pair G (x := f) (y := f) hdCore hCore (Or.inl ⟨hdf, hdf⟩)
  apply T.property.2
  rw [reconstruct_free G huT, hF, Finset.union_comm, Finset.singleton_union]
  rwa [Finset.insert_idem] at hConn

private theorem contacts_subset_of_two [Fintype V] [DecidableRel G.Adj]
    {u b : V} {S T : Finset V}
    (hCS : minimumNeighbors G u S = {b}) (hCT : minimumNeighbors G u T = {b})
    (hTwo : (minimumContacts G u T).card = 2) (hDegree : G.degree b ≤ 3) :
    minimumContacts G u S ⊆ minimumContacts G u T := by
  let P := minimumContacts G u T
  have hub : G.Adj u b := ((mem_minimumNeighbors G).mp (hCT.symm ▸ Finset.mem_singleton_self b)).2
  have huP : u ∉ P := fun h =>
    ((mem_minimumTail G).mp ((mem_minimumContacts G).mp h).1).2.1 rfl
  have hSub : insert u P ⊆ G.neighborFinset b := by
    intro z hz
    apply (G.mem_neighborFinset b z).mpr
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hub.symm
    · simpa only [hCT, Touches, Finset.mem_singleton, exists_eq_left] using
        ((mem_minimumContacts G).mp hz).2
  have hSize : (insert u P).card = 3 := by
    rw [Finset.card_insert_of_notMem huP, hTwo]
  -- The minimum and the two contacts exhaust the neighbors of b.
  have hFull : insert u P = G.neighborFinset b := Finset.eq_of_subset_of_card_le hSub
    (by simpa only [hSize, SimpleGraph.card_neighborFinset_eq_degree] using hDegree)
  intro z hz
  have hzu := ((mem_minimumTail G).mp ((mem_minimumContacts G).mp hz).1).2.1
  have hbz : G.Adj b z := by
    simpa only [hCS, Touches, Finset.mem_singleton, exists_eq_left] using
      ((mem_minimumContacts G).mp hz).2
  have hMem := (G.mem_neighborFinset b z).mpr hbz
  rw [← hFull] at hMem
  exact (Finset.mem_insert.mp hMem).resolve_left hzu

/-- With two contacts in the later five-set, keep the contact missed by
the incoming free vertex and delete the other one. -/
private theorem exchange_mixed_contacts_two [Fintype V] [DecidableRel G.Adj]
    {u : V} {S T : DisconnectedSet G 5}
    (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hC : minimumNeighbors G u S.val = minimumNeighbors G u T.val)
    (hPne : minimumContacts G u S.val ≠ minimumContacts G u T.val)
    (hTwo : (minimumContacts G u T.val).card = 2)
    (hDegree : ∀ b ∈ minimumNeighbors G u T.val, G.degree b ≤ 3)
    (hNoFour : NoFourCycle G) :
    FixedNeighborsExchange G u S T := by
  have hCounts := count_parts G huT
  have hFpos := Finset.card_pos.mpr (free_nonempty G huT)
  obtain ⟨d, e, hde, hP⟩ := Finset.card_eq_two.mp hTwo
  have hd : d ∈ minimumContacts G u T.val := by rw [hP]; simp
  have he : e ∈ minimumContacts G u T.val := by rw [hP]; simp
  obtain ⟨b, hb, hbd⟩ := ((mem_minimumContacts G).mp hd).2
  have hCpos := Finset.card_pos.mpr (show (minimumNeighbors G u T.val).Nonempty from ⟨b, hb⟩)
  have hCOne : (minimumNeighbors G u T.val).card = 1 := by omega
  have hFOne : (minimumFree G u T.val).card = 1 := by omega
  obtain ⟨f, hF⟩ := Finset.card_eq_one.mp hFOne
  have hCT : minimumNeighbors G u T.val = {b} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hb)
      (by rw [Finset.card_singleton, hCOne])).symm
  have hSub := contacts_subset_of_two G (hC.trans hCT) hCT hTwo (hDegree b hb)
  have hSmaller := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, hPne⟩)
  have hCountS := count_parts G huS
  rw [hC] at hCountS
  obtain ⟨x, hx⟩ := Finset.sdiff_nonempty_of_card_lt_card
    (show (minimumFree G u T.val).card < (minimumFree G u S.val).card by omega)
  have hbe : G.Adj b e := by
    simpa only [hCT, Touches, Finset.mem_singleton, exists_eq_left] using
      ((mem_minimumContacts G).mp he).2
  have hbxne : b ≠ x := fun h =>
    (Finset.mem_sdiff.mp (free_sdiff_of_fixed_neighbors G hC hx)).2
      (h ▸ ((mem_minimumNeighbors G).mp hb).1)
  have swap {keep drop : V} (hk : keep ∈ minimumContacts G u T.val)
      (hr : drop ∈ minimumContacts G u T.val)
      (hPair : minimumContacts G u T.val = {keep, drop}) (hm : ¬ G.Adj keep x) :
      FixedNeighborsExchange G u S T := by
    refine exchange_free_for_contact G huT hC hx hr (disconnected_swap G huT hC hx hr ?_)
    intro a ha z hz
    rw [hPair] at ha
    have haPair := Finset.mem_erase.mp ha
    have ha' : a = keep :=
      ((Finset.mem_insert.mp haPair.2).imp_right Finset.mem_singleton.mp).resolve_right haPair.1
    subst a
    rw [hF] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hm
    · rw [Finset.mem_singleton] at hz
      subst z
      exact contact_misses_sole_free G huT hF hk
  by_cases hdx : G.Adj d x
  · have hex : ¬ G.Adj e x := fun h => hNoFour hbxne hde hbd hdx.symm hbe h.symm
    exact swap he hd (hP.trans (Finset.pair_comm _ _)) hex
  · exact swap hd he hP hdx

/-- Every earlier five-set with the same neighbors and different contacts
admits an exact exchange inside the same neighbor block. -/
private theorem exchange_mixed_contacts [Fintype V] [DecidableRel G.Adj]
    {u : V} {S T : DisconnectedSet G 5}
    (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hC : minimumNeighbors G u S.val = minimumNeighbors G u T.val)
    (hBefore : SameMinimumBefore G u S.val T.val)
    (hPne : minimumContacts G u S.val ≠ minimumContacts G u T.val)
    (hDegree : ∀ b ∈ minimumNeighbors G u T.val, G.degree b ≤ 3)
    (hNoFour : NoFourCycle G) :
    FixedNeighborsExchange G u S T := by
  have hBound := contacts_le_two G huT
  have hPBefore := contact_before_of_ne G hC hBefore hPne
  have hPos : 0 < (minimumContacts G u T.val).card := by
    by_contra h
    have hEmpty : minimumContacts G u T.val = ∅ := Finset.card_eq_zero.mp (by omega)
    have hLe := sizeThenLex_card hPBefore
    exact hPne ((Finset.card_eq_zero.mp (by omega)).trans hEmpty.symm)
  by_cases hOne : (minimumContacts G u T.val).card = 1
  · exact exchange_mixed_contacts_one G huS huT hC hBefore hPne hOne
  · exact exchange_mixed_contacts_two G huS huT hC hPne (by omega) hDegree hNoFour

/-- The exact fixed-neighbor witness gives the common-minimum exchange
used by the shelling criterion. -/
private theorem FixedNeighborsExchange.toSameMinimumExchange
    {u : V} {S T : DisconnectedSet G 5} (h : FixedNeighborsExchange G u S T) :
    SameMinimumExchange G u S T := by
  obtain ⟨U, x, _, hx, _, hU, hDiff, _, hu, _, hBefore⟩ := h
  refine ⟨U, hu, ?_, hBefore, x, hx, hDiff⟩
  intro z hz
  rw [hU] at hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1
  · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hz)

/-- With the minimum and its neighbor subset fixed, either the contacts or
the free vertices give a single exchange earlier in the same block. -/
theorem exchange_same_neighbors [Fintype V] [DecidableRel G.Adj]
    {u : V} {S T : DisconnectedSet G 5} (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hNeighbors : minimumNeighbors G u S.val = minimumNeighbors G u T.val)
    (hBefore : SameMinimumBefore G u S.val T.val)
    (hDegree : ∀ v : V, G.degree v ≤ 3) (hNoFour : NoFourCycle G) :
    SameMinimumExchange G u S T := by
  by_cases hContacts : minimumContacts G u S.val = minimumContacts G u T.val
  · have hFree := (hBefore.resolve_left (by
      rw [hNeighbors, SizeThenLex]
      simp [FirstDifference])).2.resolve_left (by
        rw [hContacts, SizeThenLex]
        simp [FirstDifference])
    exact exchange_fixed_neighbors_contacts G huS huT hNeighbors hContacts hFree.2
  · exact (exchange_mixed_contacts G huS huT hNeighbors hBefore hContacts
      (fun v _ => hDegree v) hNoFour).toSameMinimumExchange G

end Order

end HexFive
