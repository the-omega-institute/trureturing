/- GID: D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Star]
   utility: none
   digest: Extremal partial trees in the adjacent-degree spanning-tree problem. -/

import D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
import D5.S3.Combinatorics.Graph.Walks.HamiltonianClosure
import Batteries.Tactic.OpenPrivate

/-! # Extremal partial trees with bounded adjacent degree sums -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

noncomputable local instance (priority := 2000) (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

private theorem eq_starGraph_of_large_degree [Fintype V] {T : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (ht : T.IsTree) (hb : AdjacentDegreeBound k T)
    {c : V} (hc : k < T.degree c) : T = starGraph c ∧ T.degree c = k + 1 := by
  have hleaf {v : V} (hv : T.Adj c v) : T.degree v = 1 := by
    have hp := (T.degree_pos_iff_exists_adj v).mpr ⟨c, hv.symm⟩
    have hh := hb hv
    omega
  obtain ⟨w, hw⟩ := (T.degree_pos_iff_exists_adj c).mp (by omega)
  have hcd : T.degree c = k + 1 := by
    have h1 := hleaf hw
    have h2 := hb hw
    omega
  refine ⟨eq_starGraph_of_isUniversal_of_cliqueFree_three ?_ ht.isAcyclic.cliqueFree_three, hcd⟩
  have closed {a b : V} (hab : T.Adj a b) (ha : a = c ∨ T.Adj c a) : b = c ∨ T.Adj c b := by
    rcases ha with rfl | ha
    · exact Or.inr hab
    · exact Or.inl (((degree_eq_one_iff_existsUnique_adj.mp (hleaf ha)).unique hab ha.symm))
  have dest {a b : V} (q : T.Walk a b) (ha : a = c ∨ T.Adj c a) : b = c ∨ T.Adj c b := by
    induction q with
    | nil => exact ha
    | cons he _ ih => exact ih (closed he ha)
  intro b hcb
  obtain ⟨p⟩ := ht.connected.preconnected c b
  exact (dest p (Or.inl rfl)).resolve_left hcb.symm

/-- A tree on the selected vertices, using only ambient edges and satisfying the edge bound. -/
abbrev IsBoundedTreeOn [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (X : Finset V) (T : SimpleGraph (↑X : Type _)) : Prop :=
  T ≤ G.induce (X : Set V) ∧ T.IsTree ∧ AdjacentDegreeBound k T

private theorem tree_on_image [Fintype V] {W : Type*} [Fintype W] {G : SimpleGraph V}
    {k : ℕ} {T : SimpleGraph W} (f : W ↪ V) (hle : T ≤ G.comap f)
    (ht : T.IsTree) (hb : AdjacentDegreeBound k T) :
    ∃ X : Finset V, #X = Fintype.card W ∧
      ∃ R : SimpleGraph (↑X : Type _), IsBoundedTreeOn G k X R ∧ #(leaves R) = #(leaves T) := by
  let X := (Finset.univ : Finset W).map f
  let g (w : W) : (↑X : Type _) := ⟨f w, Finset.mem_map.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ he => f.injective (congrArg Subtype.val he), ?_⟩
    intro x
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp x.property
    exact ⟨w, Subtype.ext hw⟩
  let e := Equiv.ofBijective g hg
  let R := T.map e.toEmbedding
  have hr : R ≤ G.induce (X : Set V) :=
    (map_le_iff_le_comap (f := e.toEmbedding)).mpr (fun _ _ hab => hle hab)
  have hdeg (w : W) : R.degree (e w) = T.degree w := by
    simpa only [← ncard_neighborSet, R, Equiv.coe_toEmbedding] using T.degree_map_apply e.toEmbedding w
  have hR : AdjacentDegreeBound k R := by
    intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [hdeg, hdeg]
    exact hb (map_adj_apply.mp hab)
  have hgLeaves : (leaves T).map e.toEmbedding = leaves R := by
    ext x
    obtain ⟨w, rfl⟩ := e.surjective x
    simp [hdeg]
  exact ⟨X, by simp [X], R, ⟨hr, (Iso.map e T).isTree_iff.mp ht, hR⟩,
    by rw [← hgLeaves, Finset.card_map]⟩

private theorem exists_extremal_tree [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    ∃ (X : Finset V) (T : SimpleGraph (↑X : Type _)), IsBoundedTreeOn G k X T ∧
      (∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X) ∧
      (∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R →
        #Y = #X → #(leaves T) ≤ #(leaves R)) := by
  let P (p : ℕ) := ∃ (X : Finset V) (T : SimpleGraph (↑X : Type _)),
    #X = p ∧ IsBoundedTreeOn G k X T
  obtain ⟨v⟩ := ‹Nonempty V›
  have hp : P 1 := by
    let X : Finset V := {v}
    have : Nonempty (↑X : Type _) := ⟨⟨v, by simp [X]⟩⟩
    have hsub : Subsingleton (↑X : Type _) :=
      ⟨fun a b => Subtype.ext (by simpa [X] using
        (Finset.mem_singleton.mp a.property).trans (Finset.mem_singleton.mp b.property).symm)⟩
    refine ⟨X, ⊥, Finset.card_singleton _, bot_le, ?_, ?_⟩
    · refine ⟨⟨fun a b => ?_⟩, isAcyclic_bot⟩
      rw [Subsingleton.elim b a]
    · intro a b h
      exact False.elim h
  let p := Nat.findGreatest P (Fintype.card V)
  obtain ⟨X, T, hXp, ht⟩ := Nat.findGreatest_spec (Fintype.card_pos (α := V)) hp
  have hmax (Y : Finset V) (R : SimpleGraph (↑Y : Type _)) (h : IsBoundedTreeOn G k Y R) :
      #Y ≤ p := Nat.le_findGreatest (Finset.card_le_univ _) ⟨Y, R, rfl, h⟩
  let Q (l : ℕ) := ∃ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
    #Y = p ∧ IsBoundedTreeOn G k Y R ∧ #(leaves R) = l
  have hq : ∃ l, Q l := ⟨_, X, T, hXp, ht, rfl⟩
  obtain ⟨Y, R, hYp, hR, hRl⟩ := Nat.find_spec hq
  refine ⟨Y, R, hR, fun Z S h => hYp ▸ hmax Z S h, ?_⟩
  intro Z S h hz
  exact hRl.symm ▸ Nat.find_min' hq ⟨Z, S, hz.trans hYp, h, rfl⟩

private noncomputable def extendCarrier {X : Finset V} {w : V} (hw : w ∉ X) :
    Option (↑X : Type _) ↪ V where
  toFun := fun a => a.elim w Subtype.val
  inj' := by
    rintro (_ | a) (_ | b) h
    · rfl
    · change w = b.val at h
      exact (hw (h.symm ▸ b.property)).elim
    · change a.val = w at h
      exact (hw (h ▸ a.property)).elim
    · exact congrArg some (Subtype.ext h)

private theorem maximal_tree_no_extension [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} {w : V} (hw : w ∉ X)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X) :
    ¬ ∃ R ≤ G.comap (extendCarrier hw), R.IsTree ∧ AdjacentDegreeBound k R := by
  rintro ⟨R, hRG, hR, hb⟩
  obtain ⟨Y, hY, R', hR', _⟩ := tree_on_image (extendCarrier hw) hRG hR hb
  have h := hmax Y R' hR'
  simp [Fintype.card_option] at hY
  omega

private theorem extremal_star_witness [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} (hX : #X < Fintype.card V) (c : (↑X : Type _))
    (hcard : #X = k + 2) (hG : starGraph c ≤ G.induce (X : Set V))
    (hmin : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R →
      #Y = #X → #(leaves (starGraph c)) ≤ #(leaves R)) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ #I = k + 1 ∧
      k * (∑ v ∈ I, G.degree v) ≤ (k + 1) * (Fintype.card V - 2) := by
  let I := X.erase c.val
  have hci : c.val ∉ I := Finset.notMem_erase _ _
  have hIc : #I = k + 1 := by rw [Finset.card_erase_of_mem c.property, hcard]; omega
  have hcenter (a : (↑X : Type _)) (ha : a ≠ c) : G.Adj a.val c.val :=
    hG (starGraph_center_adj' ha.symm)
  have noChord {a b : (↑X : Type _)} (ha : a ≠ c) (hb : b ≠ c)
      (hab : G.Adj a.val b.val) : False := by
    obtain ⟨ht, hbd, hl⟩ := star_move_leaf hk (by simpa using hcard)
      hb.symm ha.symm (fun eq => hab.ne (congrArg Subtype.val eq).symm)
    let R := (starGraph c).deleteEdges {s(c, b)} ⊔ edge a b
    have hle : R ≤ G.induce (X : Set V) := sup_le ((deleteEdges_le _).trans hG)
      ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr hab))
    exact (not_lt_of_ge (hmin X R ⟨hle, ht, hbd⟩ rfl)) hl
  have noOutside {a : (↑X : Type _)} (ha : a ≠ c) {w : V} (hw : w ∉ X)
      (haw : G.Adj a.val w) : False := by
    have hex : #{a.val, c.val} < #X := by
      have htwo := Finset.card_insert_le (s := ({c.val} : Finset V)) a.val
      simp only [Finset.card_singleton] at htwo
      omega
    obtain ⟨r, hrX, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hex
    let b : (↑X : Type _) := ⟨r, hrX⟩
    have hba : b ≠ a := fun eq => hr (by simp [← congrArg Subtype.val eq, b])
    have hbc : b ≠ c := fun eq => hr (by simp [← congrArg Subtype.val eq, b])
    let f : (↑X : Type _) ↪ V := ⟨fun v => if v = b then w else v.val, by
      intro i j hij
      by_cases hi : i = b <;> by_cases hj : j = b
      · exact hi.trans hj.symm
      · simp only [hi, hj, ite_true, ite_false] at hij
        exact (hw (hij.symm ▸ j.property)).elim
      · simp only [hi, hj, ite_true, ite_false] at hij
        exact (hw (hij ▸ i.property)).elim
      · simp only [hi, hj, ite_false] at hij
        exact Subtype.ext hij⟩
    obtain ⟨ht, hbd, hl⟩ := star_move_leaf hk (by simpa using hcard) hbc.symm ha.symm hba
    let R := (starGraph c).deleteEdges {s(c, b)} ⊔ edge a b
    have hf (v : (↑X : Type _)) : f v = if v = b then w else v.val := rfl
    have hle : R ≤ G.comap f := by
      intro i j hij
      change G.Adj (f i) (f j)
      rcases hij with hij | hij
      · obtain ⟨hold, hne⟩ := deleteEdges_adj.mp hij
        have hi : i ≠ b := by
          intro hib
          subst i
          obtain ⟨_, hic | hjc⟩ := starGraph_adj.mp hold
          · exact hbc hic
          · subst j
            exact hne Sym2.eq_swap
        have hj : j ≠ b := by
          intro hjb
          subst j
          obtain ⟨_, hic | hjc⟩ := starGraph_adj.mp hold
          · subst i
            exact hne rfl
          · exact hbc hjc
        simpa [hf, hi, hj] using hG hold
      · rcases (edge_adj ..).mp hij |>.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [hf, hba.symm] using haw
        · simpa [hf, hba.symm] using haw.symm
    obtain ⟨Y, hY, Q, hQ, hlQ⟩ := tree_on_image f hle ht hbd
    have hTY : #Y = #X := by simpa using hY
    have hminQ := hmin Y Q hQ hTY
    rw [hlQ] at hminQ
    exact (not_lt_of_ge hminQ) hl
  have hneighbor {a b : V} (ha : a ∈ I) (hab : G.Adj a b) : b = c.val := by
    obtain ⟨hac, haX⟩ := Finset.mem_erase.mp ha
    let a' : (↑X : Type _) := ⟨a, haX⟩
    have ha' : a' ≠ c := fun h => hac (congrArg Subtype.val h)
    by_contra hbc
    by_cases hbX : b ∈ X
    · let b' : (↑X : Type _) := ⟨b, hbX⟩
      exact noChord ha' (show b' ≠ c from fun h => hbc (congrArg Subtype.val h)) hab
    · exact noOutside ha' hbX hab
  have hd (a : V) (ha : a ∈ I) : G.degree a = 1 := by
    obtain ⟨hac, haX⟩ := Finset.mem_erase.mp ha
    rw [degree_eq_one_iff_existsUnique_adj]
    exact ⟨c.val, hcenter (⟨a, haX⟩ : (↑X : Type _)) (fun h => hac (congrArg Subtype.val h)),
      fun _ h => hneighbor ha h⟩
  refine ⟨I, fun _ ha _ hb _ hab => hci (hneighbor ha hab ▸ hb), hIc, ?_⟩
  rw [Finset.sum_const_nat hd, Nat.mul_one, hIc, Nat.mul_comm k (k + 1)]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem old_neighbors_of_maximal_tree [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ a, T.degree a ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) :
    k * #(X.filter fun a => G.Adj w a) ≤ #X - 1 ∧
      (∀ y : (↑X : Type _), G.Adj w y.val →
        ∃ x, T.Adj y x ∧ T.degree y + T.degree x = k + 2) ∧
      ∀ a : (↑X : Type _), T.degree a = 1 → ¬G.Adj w a.val := by
  let H := G.comap (extendCarrier hw)
  have hle : T.map Function.Embedding.some ≤ H :=
    (map_le_iff_le_comap (f := Function.Embedding.some)).mpr (fun _ _ h => hT.1 h)
  have hno := maximal_tree_no_extension hw hmax
  have hs := mul_card_neighbors_le_of_no_extension hT.2.1 hle hdeg hT.2.2 hno
  have hcard : #((Finset.univ : Finset (↑X : Type _)).filter fun a => H.Adj none (some a)) =
      #(X.filter fun a => G.Adj w a) := by
    rw [← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩)]
    congr 1
    ext a
    simp [H, extendCarrier]
    aesop
  rw [hcard] at hs
  have htight (y : (↑X : Type _)) (hwy : G.Adj w y.val) :
      ∃ x, T.Adj y x ∧ T.degree y + T.degree x = k + 2 :=
    attach_forces_tight hT.2.1 hle hdeg hT.2.2 hno (s := y) hwy
  refine ⟨by simpa using hs, htight, ?_⟩
  intro a ha hwa
  obtain ⟨b, _, hab⟩ := htight a hwa
  have hb := hdeg b
  omega

private theorem leaves_confined_of_maximal_tree [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ a, T.degree a ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {a : (↑X : Type _)} (ha : T.degree a = 1) {w : V} (haw : G.Adj a.val w) : w ∈ X := by
  by_contra hw
  exact (old_neighbors_of_maximal_tree hT hdeg hmax hw).2.2 a ha haw.symm

section LeafChordExchange

open private degree_delete_edge degree_sup_edge reachable_of_replacement from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

-- Cut the arm edge `uc` on the path from leaf `a` to leaf `b`, where `c` is a branch vertex.
-- If `u = a`, the cut and the chord leave the degree of `a` unchanged.
private theorem leaf_chord_exchange_at_branch [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    {a b u c : (↑X : Type _)} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hab : G.Adj a.val b.val) (hc : 3 ≤ T.degree c)
    (huc : T.Adj u c) (p : T.Walk a u) (q : T.Walk c b)
    (hpath : (p.append (Walk.cons huc q)).IsPath) :
    let R := T.deleteEdges {s(u, c)} ⊔ edge a b
    IsBoundedTreeOn G k X R ∧ #(leaves R) < #(leaves T) := by
  intro R
  let D := T.deleteEdges {s(u, c)}
  have hne : a ≠ b := fun h => hab.ne (congrArg Subtype.val h)
  have hca : c ≠ a := by
    intro h
    rw [h, ha] at hc
    omega
  have hcb : c ≠ b := by
    intro h
    rw [h, hb] at hc
    omega
  have hnodup := hpath.isTrail.edges_nodup
  rw [Walk.edges_append, Walk.edges_cons, List.nodup_append, List.nodup_cons] at hnodup
  have hau : D.Reachable a u :=
    reachable_deleteEdges_iff_exists_walk.mpr
      ⟨p, fun h => hnodup.2.2 _ h _ (List.mem_cons_self) rfl⟩
  have hcbReach : D.Reachable c b :=
    reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hnodup.2.1.1⟩
  have hbridge := (isAcyclic_iff_forall_adj_isBridge.mp hT.2.1.isAcyclic) huc
  have hsep : ¬D.Reachable a b :=
    fun h => hbridge ((hau.symm.trans h).trans hcbReach.symm)
  have hbu : b ≠ u := fun h => hsep (h ▸ hau)
  have hnew : R.Adj a b := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  have huc' : R.Reachable u c :=
    ((hau.symm.mono le_sup_left).trans hnew.reachable).trans (hcbReach.symm.mono le_sup_left)
  have hreplace : ∀ ⦃i j⦄, T.Adj i j → R.Reachable i j := by
    intro i j hij
    by_cases he : s(i, j) = s(u, c)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huc'
      · exact huc'.symm
    · exact (show R.Adj i j from Or.inl (deleteEdges_adj.mpr ⟨hij, he⟩)).reachable
  have hR : R.IsTree :=
    { preconnected := fun i j =>
        reachable_of_replacement hreplace (hT.2.1.connected.preconnected i j)
      nonempty := hT.2.1.connected.nonempty
      isAcyclic := (hT.2.1.isAcyclic.anti (deleteEdges_le _)).sup_edge_of_not_reachable hsep }
  have hRG : R ≤ G.induce (X : Set V) := sup_le ((deleteEdges_le _).trans hT.1)
    ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr hab))
  have hdiff (v : (↑X : Type _)) :
      R.degree v + (if v = u ∨ v = c then 1 else 0) =
        T.degree v + (if v = a ∨ v = b then 1 else 0) := by
    change (D ⊔ edge a b).degree v + _ = _
    rw [degree_sup_edge D hne (fun h => hsep h.reachable)]
    have hd := degree_delete_edge T huc v
    change D.degree v + _ = _ at hd
    rw [Nat.add_right_comm]
    split_ifs at hd ⊢ <;> omega
  have hnonend {v : (↑X : Type _)} (hva : v ≠ a) (hvb : v ≠ b) :
      R.degree v ≤ T.degree v := by
    have hd := hdiff v
    simp [hva, hvb] at hd
    omega
  have ha' : R.degree a ≤ 2 := by
    have hd := hdiff a
    simp [ha] at hd
    omega
  have hb' : R.degree b = 2 := by simpa [hne.symm, hbu, hcb.symm, hb] using hdiff b
  have hend {v : (↑X : Type _)} (hv : v = a ∨ v = b) : R.degree v ≤ 2 :=
    hv.elim (fun h => h ▸ ha') (fun h => h ▸ hb'.le)
  have hdeg' (v : (↑X : Type _)) : R.degree v ≤ k := by
    by_cases hva : v = a
    · exact hva ▸ ha'.trans hk
    by_cases hvb : v = b
    · exact hvb ▸ hb'.le.trans hk
    exact (hnonend hva hvb).trans (hdeg v)
  have hbound : AdjacentDegreeBound k R := by
    intro i j hij
    rcases hij with hold | hchord
    · by_cases hi : i = a ∨ i = b
      · have hdi := hend hi
        have hdj := hdeg' j
        omega
      by_cases hj : j = a ∨ j = b
      · have hdj := hend hj
        have hdi := hdeg' i
        omega
      exact (Nat.add_le_add (hnonend (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)))
        (hnonend (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h)))).trans
          (hT.2.2 (deleteEdges_adj.mp hold).1)
    · rcases ((edge_adj ..).mp hchord).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
  refine ⟨⟨hRG, hR, hbound⟩, ?_⟩
  have hc' : 2 ≤ R.degree c := by
    have hd := hdiff c
    simp [hca, hcb] at hd
    omega
  have hsub : leaves R ⊆ insert u (((leaves T).erase a).erase b) := by
    intro v hv
    have hvR := (Finset.mem_filter.mp hv).2
    by_cases hvu : v = u
    · exact Finset.mem_insert.mpr (Or.inl hvu)
    have hvc : v ≠ c := by
      intro h
      rw [h] at hvR
      omega
    have hva : v ≠ a := by
      intro h
      subst v
      simpa [ha, hvu, hca.symm, hvR] using hdiff a
    have hvb : v ≠ b := by
      intro h
      rw [h, hb'] at hvR
      omega
    have hvT : T.degree v = 1 := by simpa [hvu, hvc, hva, hvb, hvR] using (hdiff v).symm
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
      ⟨hvb, Finset.mem_erase.mpr ⟨hva, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩⟩⟩))
  have haT : a ∈ leaves T := by simp [ha]
  have hbT : b ∈ (leaves T).erase a := by simp [hne.symm, hb]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_erase_of_mem hbT, Finset.card_erase_of_mem haT] at hcard
  have htwo : 2 ≤ #(leaves T) :=
    Finset.one_lt_card.mpr ⟨a, haT, b, (Finset.mem_erase.mp hbT).2, hne⟩
  omega

private theorem leaf_path_spans_of_degree_le_two [Fintype V]
    {T : SimpleGraph V} (ht : T.IsTree) {a b : V} (hne : a ≠ b)
    (ha : T.degree a = 1) (hb : T.degree b = 1) {p : T.Walk a b} (hp : p.IsPath)
    (hpathDegree : ∀ v ∈ p.support, T.degree v ≤ 2) :
    ∀ v, v ∈ p.support := by
  have hnil : ¬p.Nil := fun h => hne h.eq
  have hclosed {v z : V} (hv : v ∈ p.support) (hvz : T.Adj v z) :
      z ∈ p.support := by
    by_cases hva : v = a
    · subst v
      rw [(degree_eq_one_iff_existsUnique_adj.mp ha).unique hvz (p.adj_snd hnil)]
      exact List.mem_of_mem_tail (p.snd_mem_tail_support hnil)
    by_cases hvb : v = b
    · subst v
      rw [(degree_eq_one_iff_existsUnique_adj.mp hb).unique hvz (p.adj_penultimate hnil).symm]
      exact List.mem_of_mem_dropLast (p.penultimate_mem_dropLast_support hnil)
    obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.mp hv
    have hq : ¬q.Nil := fun h => hva h.eq.symm
    have hr : ¬r.Nil := fun h => hvb h.eq
    have hqp := q.adj_penultimate hq
    have hrs := r.adj_snd hr
    have hqmem := List.mem_of_mem_dropLast (q.penultimate_mem_dropLast_support hq)
    have hrmem := List.mem_of_mem_tail (r.snd_mem_tail_support hr)
    have hdistinct : q.penultimate ≠ r.snd :=
      (hqr ▸ hp).ne_of_mem_support_of_append hrs.ne.symm hqmem hrmem
    by_contra hz
    have hqP : q.penultimate ∈ p.support := by
      rw [hqr, Walk.mem_support_append_iff]
      exact Or.inl hqmem
    have hrP : r.snd ∈ p.support := by
      rw [hqr, Walk.mem_support_append_iff]
      exact Or.inr hrmem
    have hqz : q.penultimate ≠ z := fun h => hz (h ▸ hqP)
    have hrz : r.snd ≠ z := fun h => hz (h ▸ hrP)
    have hthree : #({q.penultimate, r.snd, z} : Finset V) = 3 := by
      rw [Finset.card_insert_of_notMem (by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using (not_or.mpr ⟨hdistinct, hqz⟩)),
        Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hrz),
        Finset.card_singleton]
    have hsub : ({q.penultimate, r.snd, z} : Finset V) ⊆ T.neighborFinset v := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_neighborFinset]
      exact ⟨hqp.symm, hrs, hvz⟩
    have hcard := Finset.card_le_card hsub
    rw [hthree, card_neighborFinset_eq_degree] at hcard
    have hle := hpathDegree v hv
    omega
  have hspan (v : V) : v ∈ p.support := by
    by_contra hv
    obtain ⟨q⟩ := ht.connected.preconnected a v
    obtain ⟨d, _, hd, hdOut⟩ := q.exists_boundary_dart {v | v ∈ p.support} p.start_mem_support hv
    exact hdOut (hclosed hd d.adj)
  exact hspan

private theorem leaf_chord_path_spans [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R : SimpleGraph (↑X : Type _), IsBoundedTreeOn G k X R →
      #(leaves T) ≤ #(leaves R))
    {a b : (↑X : Type _)} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hab : G.Adj a.val b.val) {p : T.Walk a b} (hp : p.IsPath) :
    (∀ v, v ∈ p.support) ∧ ∀ v, T.degree v ≤ 2 := by
  have hne : a ≠ b := fun h => hab.ne (congrArg Subtype.val h)
  have hpathDegree (v : (↑X : Type _)) (hv : v ∈ p.support) : T.degree v ≤ 2 := by
    by_contra! hbranch
    have hva : v ≠ a := by
      rintro rfl
      omega
    obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.mp hv
    have hq : ¬q.Nil := fun h => hva h.eq.symm
    have hpath : (q.dropLast.append (Walk.cons (q.adj_penultimate hq) r)).IsPath := by
      rw [← Walk.concat_append, Walk.concat_dropLast, ← hqr]
      exact hp
    obtain ⟨hR, hless⟩ :=
      leaf_chord_exchange_at_branch hk hT hdeg ha hb hab hbranch (q.adj_penultimate hq)
        q.dropLast r hpath
    exact (not_lt_of_ge (hmin _ hR)) hless
  have hspan := leaf_path_spans_of_degree_le_two hT.2.1 hne ha hb hp hpathDegree
  exact ⟨hspan, fun v => hpathDegree v (hspan v)⟩

end LeafChordExchange

-- The two full neighbor sets of a tight edge are disjoint by acyclicity.
private theorem boundary_of_maximal_tree [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.Connected) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hX : #X < Fintype.card V) (hdeg : ∀ a, T.degree a ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X) :
    ∃ (w : V) (y x : (↑X : Type _)), w ∉ X ∧ G.Adj y.val w ∧ T.Adj y x ∧
      T.degree y + T.degree x = k + 2 ∧ k + 2 ≤ #X := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ) hX
  obtain ⟨a⟩ := hT.2.1.connected.nonempty
  obtain ⟨p⟩ := hG.preconnected a.val w
  obtain ⟨d, _, hd, hOut⟩ := p.exists_boundary_dart (X : Set V) a.property hw
  let y : (↑X : Type _) := ⟨d.fst, hd⟩
  obtain ⟨x, hyx, htight⟩ := (old_neighbors_of_maximal_tree hT hdeg hmax hOut).2.1 y d.adj.symm
  have hdisj : Disjoint (T.neighborFinset y) (T.neighborFinset x) := by
    rw [Finset.disjoint_left]
    intro z hz hzx
    exact hT.2.1.isAcyclic.cliqueFree_three {y, x, z}
      (is3Clique_triple_iff.mpr ⟨hyx, T.mem_neighborFinset _ _ |>.mp hz,
        T.mem_neighborFinset _ _ |>.mp hzx⟩)
  have hc := Finset.card_le_univ (T.neighborFinset y ∪ T.neighborFinset x)
  rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, htight, Fintype.card_coe] at hc
  exact ⟨d.snd, y, x, hOut, d.adj, hyx, htight, hc⟩

section LeafIndependence

open private degree_delete_edge degree_sup_edge attach_le isTree_attach degree_attach_some
  degree_attach_none from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

private theorem no_leaf_chord_of_extremal_tree [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (hmin : ∀ R : SimpleGraph (↑X : Type _), IsBoundedTreeOn G k X R →
      #(leaves T) ≤ #(leaves R))
    {w : V} (hw : w ∉ X) {y x : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hyx : T.Adj y x) (hy : 2 ≤ T.degree y)
    {a b : (↑X : Type _)} (ha : T.degree a = 1) (hb : T.degree b = 1) :
    ¬G.Adj a.val b.val := by
  intro hab
  have habNe : a ≠ b := fun h => hab.ne (congrArg Subtype.val h)
  have hya : y ≠ a := by
    rintro rfl
    omega
  have hyb : y ≠ b := by
    rintro rfl
    omega
  obtain ⟨p, hp, _⟩ := hT.2.1.existsUnique_path a b
  obtain ⟨hspan, hdegree⟩ := leaf_chord_path_spans hk hT hdeg hmin ha hb hab hp
  have hnotAdj : ¬T.Adj a b := by
    intro habT
    have hp' : p = Walk.cons habT Walk.nil := Subtype.mk.inj
      (hT.2.1.isAcyclic.subsingleton_path a b |>.elim ⟨p, hp⟩ (Path.singleton habT))
    have hyP := hspan y
    simp [hp', hya, hyb] at hyP
  have hsupport : p.support.toFinset = Finset.univ := by
    ext v
    simp [hspan v]
  have hlength : p.length + 1 = Fintype.card (↑X : Type _) := by
    rw [← p.length_support, ← List.toFinset_card_of_nodup hp.support_nodup, hsupport, card_univ]
  have hedges : p.edges.toFinset = T.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, p.length_edges]
      have hcard := hT.2.1.card_edgeFinset
      omega
  have hyxP : s(y, x) ∈ p.edges := List.mem_toFinset.mp (hedges ▸ mem_edgeFinset.mpr hyx)
  let C := T ⊔ edge a b
  let R := C.deleteEdges {s(y, x)}
  have hC : C ≤ G.induce (X : Set V) :=
    sup_le hT.1 ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr hab))
  have hba : C.Adj b a := Or.inr ((edge_adj ..).mpr ⟨Or.inr ⟨rfl, rfl⟩, habNe.symm⟩)
  let q : C.Walk a b := p.mapLe le_sup_left
  have hcycle : (Walk.cons hba q).IsCycle := by
    refine (Walk.cons_isCycle_iff q hba).mpr ⟨hp.mapLe le_sup_left, ?_⟩
    rw [p.edges_mapLe_eq_edges le_sup_left]
    exact fun h => hnotAdj (p.adj_of_mem_edges h).symm
  have hcut : C.Adj y x := Or.inl hyx
  have hbridge : ¬C.IsBridge s(y, x) := by
    have hq : s(y, x) ∈ q.edges := by
      change s(y, x) ∈ (p.mapLe (show T ≤ C from le_sup_left)).edges
      rwa [Walk.edges_mapLe_eq_edges]
    intro he
    exact he.notMem_edges_of_isCycle hcycle (List.mem_cons_of_mem _ hq)
  have hR : R.IsTree := by
    refine isTree_iff_connected_and_card.mpr
      ⟨(hT.2.1.connected.mono le_sup_left).preconnected.connected_deleteEdges_of_not_isBridge
        hbridge, ?_⟩
    have hfin : R.edgeFinset = C.edgeFinset.erase s(y, x) := by
      ext e
      simp [R, and_comm]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hfin,
      Finset.card_erase_of_mem (mem_edgeFinset.mpr hcut)]
    have hcard := T.card_edgeFinset_sup_edge hnotAdj habNe
    have htreeCard := hT.2.1.card_edgeFinset
    change #C.edgeFinset = #T.edgeFinset + 1 at hcard
    omega
  have hCdeg (v : (↑X : Type _)) : C.degree v ≤ 2 := by
    change (T ⊔ edge a b).degree v ≤ 2
    rw [degree_sup_edge T habNe hnotAdj v]
    split_ifs with hv
    · rcases hv with rfl | rfl <;> omega
    · have := hdegree v
      omega
  have hRdeg (v : (↑X : Type _)) : R.degree v ≤ 2 :=
    (R.degree_le_of_le (deleteEdges_le _) : R.degree v ≤ C.degree v).trans (hCdeg v)
  have hyR : R.degree y ≤ 1 := by
    have h := degree_delete_edge C hcut y
    simp only [true_or, ite_true] at h
    change R.degree y + 1 = C.degree y at h
    have := hCdeg y
    omega
  let H := G.comap (extendCarrier hw)
  have hRH : R.map Function.Embedding.some ≤ H :=
    (map_le_iff_le_comap (f := Function.Embedding.some)).mpr
      (fun _ _ h => hC (deleteEdges_le _ h))
  have hwy : H.Adj none (some y) := hyw.symm
  let S := R.map Function.Embedding.some ⊔ edge none (some y)
  apply maximal_tree_no_extension hw hmax
  refine ⟨S, attach_le hRH hwy, isTree_attach R hR y, ?_⟩
  have hSome (v : (↑X : Type _)) : S.degree (some v) ≤ 2 := by
    change (R.map Function.Embedding.some ⊔ edge none (some y)).degree (some v) ≤ 2
    rw [degree_attach_some]
    split_ifs with hv
    · subst v
      omega
    · have := hRdeg v
      omega
  have hAll (v : Option (↑X : Type _)) : S.degree v ≤ 2 := by
    cases v with
    | none => exact (degree_attach_none R y).le.trans (by decide)
    | some v => exact hSome v
  intro i j _
  have hi := hAll i
  have hj := hAll j
  omega


-- A Hamiltonian cycle can be opened at the boundary vertex and extended by the
-- outside edge, using a spanning path's actual edges and degrees.
private theorem no_hamiltonian_cycle_at_boundary [Fintype V] {G : SimpleGraph V} {X : Finset V}
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G 2 Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {y a : (↑X : Type _)} (hyw : G.Adj y.val w)
    (c : (G.induce (X : Set V)).Walk a a) (hc : c.IsHamiltonianCycle) : False := by
  let r := c.rotate y (hc.mem_support y)
  have hr : r.IsHamiltonianCycle := hc.rotate _
  let p := r.dropLast
  have hp : p.IsHamiltonian := hr.isHamiltonian_dropLast
  let R := p.toSubgraph.spanningCoe
  have hle : R ≤ G.induce (X : Set V) := p.toSubgraph.spanningCoe_le
  have hRspan : R.edgeSet = p.edgeSet := by
    rw [SimpleGraph.Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]
  have hconn : R.Connected := by
    have hes : ∀ e ∈ p.edges, e ∈ R.edgeSet := by
      intro e he
      rw [hRspan]
      exact he
    exact (hp.transfer hes).connected
  have he : R.edgeFinset = p.edges.toFinset := by
    ext e
    rw [mem_edgeFinset, hRspan, List.mem_toFinset]
    rfl
  have hR : R.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
      he, List.toFinset_card_of_nodup hp.isPath.isTrail.edges_nodup, p.length_edges,
      hp.length_eq]
    have hpos := Fintype.card_pos_iff.mpr hconn.nonempty
    omega
  have hnil : ¬p.Nil := by
    have hlen := hr.isCycle.three_le_length
    have hpLen : p.length = r.length - 1 := r.length_dropLast
    exact fun hn => by have := hn.length_eq_zero; omega
  have hdegree (v : (↑X : Type _)) :
      R.degree v = (p.toSubgraph.neighborSet v).ncard := by
    rw [← ncard_neighborSet]
    rfl
  have hyR : R.degree y = 1 := by
    rw [hdegree, hp.isPath.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
  have hdeg (v : (↑X : Type _)) : R.degree v ≤ 2 := by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support v)
    rw [hdegree]
    by_cases h0 : i = 0
    · subst i
      rw [p.getVert_zero, hp.isPath.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
      decide
    by_cases hn : i = p.length
    · rw [hn, p.getVert_length, hp.isPath.neighborSet_toSubgraph_endpoint hnil, Set.ncard_singleton]
      decide
    rw [hp.isPath.ncard_neighborSet_toSubgraph_internal_eq_two h0 (by omega)]
  let H := G.comap (extendCarrier hw)
  have hRH : R.map Function.Embedding.some ≤ H :=
    (map_le_iff_le_comap (f := Function.Embedding.some)).mpr (fun _ _ h => hle h)
  have hwy : H.Adj none (some y) := hyw.symm
  let S := R.map Function.Embedding.some ⊔ edge none (some y)
  apply maximal_tree_no_extension hw hmax
  refine ⟨S, attach_le hRH hwy, isTree_attach R hR y, ?_⟩
  have hSome (v : (↑X : Type _)) : S.degree (some v) ≤ 2 := by
    change (R.map Function.Embedding.some ⊔ edge none (some y)).degree (some v) ≤ 2
    rw [degree_attach_some]
    split_ifs with hv
    · subst v
      omega
    · have := hdeg v
      omega
  have hAll (v : Option (↑X : Type _)) : S.degree v ≤ 2 := by
    cases v with
    | none => exact (degree_attach_none R y).le.trans (by decide)
    | some v => exact hSome v
  intro i j _
  have hi := hAll i
  have hj := hAll j
  omega

private theorem extremal_path_endpoints [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G 2 X T)
    (hdeg : ∀ v, T.degree v ≤ 2)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G 2 Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hcard : 4 ≤ #X) :
    ∃ (a b : (↑X : Type _)), a ≠ b ∧ T.degree a = 1 ∧ T.degree b = 1 ∧
      (∃ p : T.Walk a b, p.IsHamiltonian) ∧ G.degree a.val + G.degree b.val ≤ #X - 1 := by
  have : Nontrivial (↑X : Type _) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    omega)
  obtain ⟨a, b, hab, ha, hb⟩ := hT.2.1.exists_ne_and_degree_eq_one
  obtain ⟨p, hp, _⟩ := hT.2.1.existsUnique_path a b
  have hspan := leaf_path_spans_of_degree_le_two hT.2.1 hab ha hb hp (fun v _ => hdeg v)
  have hham := hp.isHamiltonian_of_mem hspan
  refine ⟨a, b, hab, ha, hb, ⟨p, hham⟩, ?_⟩
  by_contra hsum
  have hcared : 3 ≤ Fintype.card (↑X : Type _) := by
    rw [Fintype.card_coe]
    omega
  have hd {v : (↑X : Type _)} (hv : T.degree v = 1) :
      (G.induce (X : Set V)).degree v = G.degree v.val := by
    simpa only [← ncard_neighborSet] using
      (degree_induce_of_neighborSet_subset (G := G) (s := (X : Set V)) (v := v)
        (fun _ hz => leaves_confined_of_maximal_tree hT hdeg hmax hv hz))
  obtain ⟨c, hc⟩ :=
    D5.S3.Combinatorics.Graph.Walks.HamiltonianClosure.exists_hamiltonian_cycle_of_path
      (V := (↑X : Type _)) (G.induce (X : Set V)) (p.mapLe hT.1) (hham.mapLe hT.1) hcared (by
        rw [hd ha, hd hb, Fintype.card_coe]
        omega)
  exact no_hamiltonian_cycle_at_boundary hmax hw hyw c hc

end LeafIndependence

section BoundaryExchange

open private degree_delete_edge degree_sup_edge reachable_of_replacement liftOld_adj_some
  liftOld_not_adj_none attach_le isTree_attach degree_attach_some degree_attach_none from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

-- After deleting a tree edge, every vertex still reaches one of its endpoints.
private theorem reaches_cut_endpoint {T : SimpleGraph V} (hT : T.IsTree) (y c v : V) :
    (T.deleteEdges {s(y, c)}).Reachable v y ∨ (T.deleteEdges {s(y, c)}).Reachable v c := by
  let D := T.deleteEdges {s(y, c)}
  have along {u t : V} (p : T.Walk u t) (ht : t = y) :
      D.Reachable u y ∨ D.Reachable u c := by
    induction p with
    | nil => exact Or.inl (ht ▸ Reachable.rfl)
    | @cons i j _ hij _ ih =>
      by_cases h : s(i, j) = s(y, c)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl Reachable.rfl
        · exact Or.inr Reachable.rfl
      · have hij' : D.Adj i j := deleteEdges_adj.mpr ⟨hij, h⟩
        exact (ih ht).imp (hij'.reachable.trans ·) (hij'.reachable.trans ·)
  obtain ⟨p⟩ := hT.connected v y
  exact along p rfl

-- Replacing an edge by any edge crossing its cut gives a tree on the same vertices.
private theorem isTree_swap_across_cut {T : SimpleGraph V} (hT : T.IsTree) {y c a z : V}
    (hsep : ¬ (T.deleteEdges {s(y, c)}).Reachable a z) :
    (T.deleteEdges {s(y, c)} ⊔ edge a z).IsTree := by
  let D := T.deleteEdges {s(y, c)}
  let R := D ⊔ edge a z
  have haz : R.Adj a z := Or.inr ((edge_adj ..).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, fun h => hsep (h ▸ Reachable.rfl)⟩)
  have across {u v : V} (hu : D.Reachable u y) (hv : D.Reachable v c)
      (huv : R.Reachable u v) : R.Reachable y c :=
    ((hu.symm.mono le_sup_left).trans huv).trans (hv.mono le_sup_left)
  have hyc' : R.Reachable y c := by
    rcases reaches_cut_endpoint hT y c a with ha | ha
    · rcases reaches_cut_endpoint hT y c z with hz | hz
      · exact (hsep (ha.trans hz.symm)).elim
      · exact across ha hz haz.reachable
    · rcases reaches_cut_endpoint hT y c z with hz | hz
      · exact across hz ha haz.symm.reachable
      · exact (hsep (ha.trans hz.symm)).elim
  have hreplace : ∀ ⦃i j⦄, T.Adj i j → R.Reachable i j := by
    intro i j hij
    by_cases he : s(i, j) = s(y, c)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hyc'
      · exact hyc'.symm
    · exact (show R.Adj i j from Or.inl (deleteEdges_adj.mpr ⟨hij, he⟩)).reachable
  exact {
    preconnected := fun i j => reachable_of_replacement hreplace (hT.connected i j)
    nonempty := ⟨y⟩
    isAcyclic := (hT.isAcyclic.anti (deleteEdges_le _)).sup_edge_of_not_reachable hsep }

-- The outside attachment compensates the deletion at y. Only the old leaf and,
-- when it is different from c, the target can gain degree.
private theorem no_boundary_leaf_swap [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {y c a z : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hyc : T.Adj y c) (ha : T.degree a = 1) (hay : a ≠ y) (hzy : z ≠ y)
    (hsep : ¬ (T.deleteEdges {s(y, c)}).Reachable a z)
    (hz : z = c ∨ (T.degree z < k ∧ ∀ v, T.Adj z v → T.degree z + T.degree v < k + 2)) :
    ¬ G.Adj a.val z.val := by
  intro haz
  let D := T.deleteEdges {s(y, c)}
  let R := D ⊔ edge a z
  let S := R.map Function.Embedding.some ⊔ edge none (some y)
  let H := G.comap (extendCarrier hw)
  have hR : R.IsTree := isTree_swap_across_cut hT.2.1 hsep
  have hRG : R ≤ G.induce (X : Set V) :=
    sup_le ((deleteEdges_le _).trans hT.1)
      ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr haz))
  have hRH : R.map Function.Embedding.some ≤ H :=
    (map_le_iff_le_comap (f := Function.Embedding.some)).mpr (fun _ _ h => hRG h)
  apply maximal_tree_no_extension hw hmax
  refine ⟨S, attach_le hRH hyw.symm, isTree_attach R hR y, ?_⟩
  have haz' : a ≠ z := fun h => haz.ne (congrArg Subtype.val h)
  have hd (v : (↑X : Type _)) :
      S.degree (some v) + (if v = c then 1 else 0) =
        T.degree v + (if v = a ∨ v = z then 1 else 0) := by
    have hcut := degree_delete_edge T hyc v
    have hadd := degree_sup_edge D haz' (fun h => hsep h.reachable) v
    have hout := degree_attach_some R y v
    change D.degree v + _ = _ at hcut
    change R.degree v = _ at hadd
    change S.degree (some v) = _ at hout
    by_cases hv : v = y
    · subst v
      simp [hyc.ne, hay.symm, hzy.symm] at hcut hadd hout ⊢
      omega
    · simp only [hv, false_or] at hcut
      rw [hout, ite_eq_right hv, Nat.add_zero, hadd, Nat.add_right_comm, hcut]
      by_cases h : v = a ∨ v = z <;> simp [h]
  have hleaf : S.degree (some a) ≤ 2 := by
    have h := hd a
    simp [ha] at h
    omega
  have hcap (v : (↑X : Type _)) : S.degree (some v) ≤ k := by
    by_cases hva : v = a
    · exact hva ▸ hleaf.trans hk
    have h := hd v
    by_cases hvz : v = z
    · subst v
      rcases hz with rfl | ⟨hlt, _⟩
      · simp at h
        exact h.trans_le (hdeg _)
      · simp [hva] at h
        omega
    · simp [hva, hvz] at h
      have := hdeg v
      omega
  have hstable {v : (↑X : Type _)} (hva : v ≠ a) (hvz : v ≠ z) :
      S.degree (some v) ≤ T.degree v := by
    have h := hd v
    simp [hva, hvz] at h
    omega
  have htarget {v : (↑X : Type _)} (hv : v ≠ a) (hzv : T.Adj z v) :
      S.degree (some z) + S.degree (some v) ≤ k + 2 := by
    have hv' := hstable hv hzv.ne.symm
    have h := hd z
    rcases hz with rfl | ⟨_, hslack⟩
    · simp at h
      have := hT.2.2 hzv
      omega
    · simp at h
      have := hslack v hzv
      omega
  have hold {i j : (↑X : Type _)} (hij : T.Adj i j) :
      S.degree (some i) + S.degree (some j) ≤ k + 2 := by
    by_cases hi : i = a
    · subst i
      have := hcap j
      omega
    by_cases hj : j = a
    · subst j
      have := hcap i
      omega
    by_cases hiz : i = z
    · subst i
      exact htarget hj hij
    by_cases hjz : j = z
    · subst j
      simpa [Nat.add_comm] using htarget hi hij.symm
    exact (Nat.add_le_add (hstable hi hiz) (hstable hj hjz)).trans (hT.2.2 hij)
  have hnone : S.degree none = 1 := degree_attach_none R y
  have hnew {i j : (↑X : Type _)} (hij : R.Adj i j) :
      S.degree (some i) + S.degree (some j) ≤ k + 2 := by
    rcases hij with hij | hij
    · exact hold (deleteEdges_adj.mp hij).1
    · have hchord : S.degree (some a) + S.degree (some z) ≤ k + 2 := by
        have := hcap z
        omega
      rcases ((edge_adj ..).mp hij).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hchord
      · simpa [Nat.add_comm] using hchord
  rintro (_ | i) (_ | j) hij
  · exact (hij.ne rfl).elim
  · have := hcap j
    omega
  · have := hcap i
    omega
  · apply hnew
    rcases hij with hij | hij
    · exact liftOld_adj_some.mp hij
    · simp [edge_adj] at hij

-- An edge with tight degree sum has two nonleaf endpoints. A vertex of degree k
-- with only slack incident edges would have only leaf neighbors.
private theorem degree_lt_of_slack_at_tight_edge [Fintype V] {T : SimpleGraph V} {k : ℕ}
    (hT : T.IsTree) (hdeg : ∀ v, T.degree v ≤ k) {x y z : V} (hxy : T.Adj x y)
    (htight : T.degree x + T.degree y = k + 2)
    (hz : ∀ v, T.Adj z v → T.degree z + T.degree v < k + 2) : T.degree z < k := by
  by_contra! hn
  have hleaf {v : V} (hv : T.Adj z v) : T.degree v = 1 := by
    have hp := (T.degree_pos_iff_exists_adj v).mpr ⟨z, hv.symm⟩
    have hs := hz v hv
    omega
  have closed {u v : V} (huv : T.Adj u v) (hu : u = z ∨ T.Adj z u) :
      v = z ∨ T.Adj z v := by
    rcases hu with rfl | hu
    · exact Or.inr huv
    · exact Or.inl ((degree_eq_one_iff_existsUnique_adj.mp (hleaf hu)).unique huv hu.symm)
  have along {u v : V} (p : T.Walk u v) (hu : u = z ∨ T.Adj z u) :
      v = z ∨ T.Adj z v := by
    induction p with
    | nil => exact hu
    | cons huv _ ih => exact ih (closed huv hu)
  obtain ⟨p⟩ := hT.connected z x
  rcases along p (Or.inl rfl) with rfl | hzx
  · exact (Nat.lt_irrefl _ (htight ▸ hz y hxy))
  · have := hleaf hzx
    have := hdeg y
    omega

end BoundaryExchange

section BranchDecomposition

private abbrev awayFromEdge (x y : V) : Set V := {v | v ≠ x ∧ v ≠ y}

-- An index records the end of the central edge and its neighbor in the branch.
private abbrev BranchIndex [Fintype V] (T : SimpleGraph V) (x y : V) :=
  (↑((T.neighborFinset x).erase y) : Type _) ⊕ (↑((T.neighborFinset y).erase x) : Type _)

private def branchHead [Fintype V] {T : SimpleGraph V} {x y : V} :
    BranchIndex T x y → V
  | .inl _ => x
  | .inr _ => y

private def branchRoot [Fintype V] {T : SimpleGraph V} {x y : V} :
    BranchIndex T x y → awayFromEdge x y
  | .inl u => ⟨u, ((T.mem_neighborFinset x u).mp (Finset.mem_erase.mp u.property).2).ne.symm,
      (Finset.mem_erase.mp u.property).1⟩
  | .inr u => ⟨u, (Finset.mem_erase.mp u.property).1,
      ((T.mem_neighborFinset y u).mp (Finset.mem_erase.mp u.property).2).ne.symm⟩

private theorem branchHead_eq_or [Fintype V] {T : SimpleGraph V} {x y : V}
    (i : BranchIndex T x y) : branchHead i = x ∨ branchHead i = y := by
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem branchHead_adj_root [Fintype V] {T : SimpleGraph V} {x y : V}
    (i : BranchIndex T x y) : T.Adj (branchHead i) (branchRoot i).val := by
  rcases i with u | u
  · exact (T.mem_neighborFinset x u).mp (Finset.mem_erase.mp u.property).2
  · exact (T.mem_neighborFinset y u).mp (Finset.mem_erase.mp u.property).2

-- Two different attachments would leave a route around one of the tree's bridges.
private theorem branch_attachment_unique {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) {a b : V} (ha : a = x ∨ a = y) (hb : b = x ∨ b = y)
    {u v : awayFromEdge x y} (hau : T.Adj a u.val) (hbv : T.Adj b v.val)
    (hvu : (T.induce (awayFromEdge x y)).Reachable v u) : a = b ∧ u = v := by
  have hnb {z : V} (hz : z ∈ awayFromEdge x y) : z ≠ a := by
    rcases ha with rfl | rfl
    · exact hz.1
    · exact hz.2
  have hub : u.val ≠ b := by
    rcases hb with rfl | rfl
    · exact u.property.1
    · exact u.property.2
  let D := T.deleteEdges ({s(a, u.val)} : Set (Sym2 V))
  let hmap : T.induce (awayFromEdge x y) →g D :=
    ⟨Subtype.val, fun {s t} hst => deleteEdges_adj.mpr ⟨hst, by
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
      · exact hnb s.property h.1
      · exact hnb t.property h.2⟩⟩
  have hab : D.Reachable a b := by
    rcases eq_or_ne a b with rfl | hab
    · exact Reachable.rfl
    · have h : T.Adj a b := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hxy
        · exact hxy.symm
        · exact (hab rfl).elim
      exact (deleteEdges_adj.mpr ⟨h, by
        intro he
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
        · exact hub h.2.symm
        · exact hnb u.property h.1.symm⟩ : D.Adj a b).reachable
  by_contra hne
  have hbv' : D.Adj b v.val := deleteEdges_adj.mpr ⟨hbv, by
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
    · exact hne ⟨h.1.symm, Subtype.ext h.2.symm⟩
    · exact hnb v.property h.2⟩
  have hbridge : T.IsBridge s(a, u.val) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hau
  have hvu' : D.Reachable v.val u.val := hvu.map hmap
  exact isBridge_iff.mp hbridge (hab.trans (hbv'.reachable.trans hvu'))

private theorem branch_component_has_attachment {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (C : (T.induce (awayFromEdge x y)).ConnectedComponent) :
    ∃ (a : V) (u : awayFromEdge x y), (a = x ∨ a = y) ∧ u ∈ C.supp ∧ T.Adj a u.val := by
  have findAttachment {v w : V} (p : T.Walk v w) (hw : w = x) (hv : v ∈ awayFromEdge x y)
      (hc : (⟨v, hv⟩ : awayFromEdge x y) ∈ C.supp) :
      ∃ (a : V) (u : awayFromEdge x y), (a = x ∨ a = y) ∧ u ∈ C.supp ∧ T.Adj a u.val := by
    induction p with
    | nil => exact (hv.1 hw).elim
    | @cons u v _ huv _ ih =>
        by_cases hv' : v ∈ awayFromEdge x y
        · have h : (T.induce (awayFromEdge x y)).Adj ⟨u, hv⟩ ⟨v, hv'⟩ := huv
          exact ih hw hv' (C.mem_supp_of_adj_mem_supp hc h)
        · have h : v = x ∨ v = y := by
            simpa only [awayFromEdge, Set.mem_ofPred_eq, not_and_or, not_not] using hv'
          exact ⟨v, ⟨u, hv⟩, h, hc, huv.symm⟩
  obtain ⟨u, hu⟩ := C.nonempty_supp
  obtain ⟨p⟩ := hT.connected u.val x
  exact findAttachment p rfl u.property hu

-- The component map sends an attachment to the component containing its root.
private noncomputable def branchComponentEquiv [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) :
    BranchIndex T x y ≃ (T.induce (awayFromEdge x y)).ConnectedComponent := by
  let component (i : BranchIndex T x y) :=
    (T.induce (awayFromEdge x y)).connectedComponentMk (branchRoot i)
  apply Equiv.ofBijective component
  constructor
  · intro i j hij
    obtain ⟨hh, hr⟩ := branch_attachment_unique hT hxy (branchHead_eq_or i) (branchHead_eq_or j)
      (branchHead_adj_root i) (branchHead_adj_root j) (ConnectedComponent.exact hij.symm)
    have he := congrArg Subtype.val hr
    rcases i with a | a <;> rcases j with b | b
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (hxy.ne hh).elim
    · exact (hxy.ne hh.symm).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  · intro C
    obtain ⟨a, u, ha, hu, hau⟩ := branch_component_has_attachment hT C
    rcases ha with ha | ha
    · subst a
      let r : (↑((T.neighborFinset x).erase y) : Type _) :=
        ⟨u.val, Finset.mem_erase.mpr ⟨u.property.2, (T.mem_neighborFinset x u).mpr hau⟩⟩
      exact ⟨Sum.inl r, hu⟩
    · subst a
      let r : (↑((T.neighborFinset y).erase x) : Type _) :=
        ⟨u.val, Finset.mem_erase.mpr ⟨u.property.1, (T.mem_neighborFinset y u).mpr hau⟩⟩
      exact ⟨Sum.inr r, hu⟩

private theorem card_branchIndex_of_tight [Fintype V] {T : SimpleGraph V} {x y : V}
    (hxy : T.Adj x y) {k : ℕ} (htight : T.degree x + T.degree y = k + 2) :
    Fintype.card (BranchIndex T x y) = k := by
  unfold BranchIndex
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    Finset.card_erase_of_mem ((T.mem_neighborFinset x y).mpr hxy),
    Finset.card_erase_of_mem ((T.mem_neighborFinset y x).mpr hxy.symm),
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  have hx := (T.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩
  have hy := (T.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩
  omega

-- Use the original vertex type for finset arithmetic and edge exchanges.
private noncomputable def branchVertices [Fintype V] {T : SimpleGraph V} {x y : V}
    (C : (T.induce (awayFromEdge x y)).ConnectedComponent) : Finset V :=
  Finset.univ.filter fun v => ∃ hv : v ∈ awayFromEdge x y, (⟨v, hv⟩ : awayFromEdge x y) ∈ C.supp

private theorem mem_branchVertices [Fintype V] {T : SimpleGraph V} {x y : V}
    {C : (T.induce (awayFromEdge x y)).ConnectedComponent} {v : V} :
    v ∈ branchVertices C ↔ ∃ hv : v ∈ awayFromEdge x y, (⟨v, hv⟩ : awayFromEdge x y) ∈ C.supp := by
  simp [branchVertices]

-- Every remaining vertex belongs to exactly one of the indexed branch finsets.
private theorem existsUnique_branch_of_ne [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) {v : V} (hx : v ≠ x) (hy : v ≠ y) :
    ∃! i : BranchIndex T x y, v ∈ branchVertices (branchComponentEquiv hT hxy i) := by
  let u : awayFromEdge x y := ⟨v, hx, hy⟩
  let C := (T.induce (awayFromEdge x y)).connectedComponentMk u
  let e := branchComponentEquiv hT hxy
  refine ⟨e.symm C, mem_branchVertices.mpr ⟨u.property, e.apply_symm_apply C |>.symm⟩, ?_⟩
  intro j hj
  obtain ⟨_, h⟩ := mem_branchVertices.mp hj
  exact e.injective (h.symm.trans (e.apply_symm_apply C).symm)

private theorem branch_crossing_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) (i : BranchIndex T x y) {a v : V}
    (hv : v ∈ branchVertices (branchComponentEquiv hT hxy i))
    (ha : a ∉ branchVertices (branchComponentEquiv hT hxy i)) :
    T.Adj a v ↔ a = branchHead i ∧ v = (branchRoot i).val := by
  obtain ⟨hv', hvC⟩ := mem_branchVertices.mp hv
  constructor
  · intro hav
    have ha' : a = x ∨ a = y := by
      by_contra h
      push Not at h
      have hadj : (T.induce (awayFromEdge x y)).Adj ⟨v, hv'⟩ ⟨a, h⟩ := hav.symm
      exact ha (mem_branchVertices.mpr
        ⟨h, (branchComponentEquiv hT hxy i).mem_supp_of_adj_mem_supp hvC hadj⟩)
    have hr : branchRoot i ∈ (branchComponentEquiv hT hxy i).supp := rfl
    obtain ⟨he, hr'⟩ := branch_attachment_unique hT hxy ha' (branchHead_eq_or i)
      hav (branchHead_adj_root i) ((branchComponentEquiv hT hxy i).reachable_of_mem_supp hr hvC)
    exact ⟨he, congrArg Subtype.val hr'⟩
  · rintro ⟨rfl, rfl⟩
    exact branchHead_adj_root i

private theorem branch_exists_leaf [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) (i : BranchIndex T x y) :
    ∃ u ∈ branchVertices (branchComponentEquiv hT hxy i), T.degree u = 1 := by
  let C := branchComponentEquiv hT hxy i
  let r : C := ⟨branchRoot i, rfl⟩
  let : Fintype C := Fintype.ofFinite C
  have memBranch (u : C) : u.val.val ∈ branchVertices C :=
    mem_branchVertices.mpr ⟨u.val.property, u.property⟩
  by_cases h : Nontrivial C
  · let : Nontrivial C := h
    have hC := (hT.isAcyclic.induce (awayFromEdge x y)).isTree_connectedComponent C
    obtain ⟨a, b, hab, ha, hb⟩ := hC.exists_ne_and_degree_eq_one
    obtain ⟨u, hur, hu⟩ : ∃ u : C, u ≠ r ∧ C.toSimpleGraph.degree u = 1 := by
      by_cases h : a = r
      · exact ⟨b, h ▸ hab.symm, hb⟩
      · exact ⟨a, h, ha⟩
    refine ⟨u.val.val, memBranch u, degree_eq_one_iff_existsUnique_adj.mpr ?_⟩
    obtain ⟨v, huv, hv⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
    refine ⟨v.val.val, huv, fun w huw => ?_⟩
    have hw : w ∈ branchVertices C := by
      by_contra hw
      have he := (branch_crossing_iff hT hxy i (memBranch u) hw).mp huw.symm
      exact hur (Subtype.ext (Subtype.ext he.2))
    obtain ⟨hw', hwC⟩ := mem_branchVertices.mp hw
    exact congrArg (fun z : C => z.val.val) (hv ⟨⟨w, hw'⟩, hwC⟩ huw)
  · have : Subsingleton C := not_nontrivial_iff_subsingleton.mp h
    refine ⟨r.val.val, memBranch r, degree_eq_one_iff_existsUnique_adj.mpr
      ⟨branchHead i, (branchHead_adj_root i).symm, ?_⟩⟩
    intro w hrw
    by_cases hw : w ∈ branchVertices C
    · obtain ⟨hw', hwC⟩ := mem_branchVertices.mp hw
      have he : (⟨⟨w, hw'⟩, hwC⟩ : C) = r := Subsingleton.elim _ _
      exact (hrw.ne (congrArg (fun z : C => z.val.val) he).symm).elim
    · exact ((branch_crossing_iff hT hxy i (memBranch r) hw).mp hrw.symm).1

-- A choice of one original tree leaf in each branch gives distinct leaves.
private theorem exists_branch_leaves [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) :
    ∃ u : BranchIndex T x y → V, Function.Injective u ∧
      ∀ i, u i ∈ branchVertices (branchComponentEquiv hT hxy i) ∧ T.degree (u i) = 1 := by
  choose u hu hleaf using branch_exists_leaf hT hxy
  refine ⟨u, ?_, fun i => ⟨hu i, hleaf i⟩⟩
  intro i j hij
  obtain ⟨hv, _⟩ := mem_branchVertices.mp (hu i)
  obtain ⟨b, _, hb⟩ := existsUnique_branch_of_ne hT hxy hv.1 hv.2
  exact (hb i (hu i)).trans (hb j (hij ▸ hu j)).symm

-- The stem and the paths within a branch survive deletion of the central edge.
private theorem branch_reachable_after_central_cut [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hyx : T.Adj y x) (i : BranchIndex T x y) {v : V}
    (hv : v ∈ branchVertices (branchComponentEquiv hT hyx.symm i)) :
    (T.deleteEdges {s(y, x)}).Reachable (branchHead i) v := by
  let D := T.deleteEdges {s(y, x)}
  let f : T.induce (awayFromEdge x y) →g D :=
    ⟨Subtype.val, fun {a b} hab => deleteEdges_adj.mpr ⟨hab, by
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
      · exact a.property.2 h.1
      · exact a.property.1 h.1⟩⟩
  have hstem : D.Adj (branchHead i) (branchRoot i).val :=
    deleteEdges_adj.mpr ⟨branchHead_adj_root i, by
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
      · exact (branchRoot i).property.1 h.2
      · exact (branchRoot i).property.2 h.2⟩
  obtain ⟨_, hv'⟩ := mem_branchVertices.mp hv
  exact hstem.reachable.trans
    (((branchComponentEquiv hT hyx.symm i).reachable_of_mem_supp rfl hv').map f)

private theorem not_reachable_across_branch_stem [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) (i : BranchIndex T x y) {a z : V}
    (ha : a ∈ branchVertices (branchComponentEquiv hT hxy i))
    (hz : z ∉ branchVertices (branchComponentEquiv hT hxy i)) :
    ¬ (T.deleteEdges {s(branchHead i, (branchRoot i).val)}).Reachable a z := by
  let B := branchVertices (branchComponentEquiv hT hxy i)
  let D := T.deleteEdges {s(branchHead i, (branchRoot i).val)}
  have closed {u v : V} (huv : D.Adj u v) (hv : v ∈ B) : u ∈ B := by
    by_contra hu
    obtain ⟨rfl, rfl⟩ := (branch_crossing_iff hT hxy i hv hu).mp (deleteEdges_adj.mp huv).1
    exact (deleteEdges_adj.mp huv).2 rfl
  have along {u v : V} (p : D.Walk u v) (hv : v ∈ B) : u ∈ B := by
    induction p with
    | nil => exact hv
    | cons huv _ ih => exact closed huv (ih hv)
  intro h
  obtain ⟨p⟩ := h.symm
  exact hz (along p ha)

-- An external incidence into a y-side branch forces tightness and misses its root.
private theorem boundary_incidence_y_branch [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    {i j : BranchIndex T x y} (hij : i ≠ j) (hj : branchHead j = y)
    {a z : (↑X : Type _)} (ha : T.degree a = 1)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (haz : G.Adj a.val z.val) :
    z ≠ (branchRoot j).val ∧ ∃ v, T.Adj z v ∧ T.degree z + T.degree v = k + 2 := by
  let B := branchVertices (branchComponentEquiv hT.2.1 hxy j)
  let c := (branchRoot j).val
  obtain ⟨ha', _⟩ := mem_branchVertices.mp hai
  obtain ⟨hz', _⟩ := mem_branchVertices.mp hzj
  have haB : a ∉ B := by
    intro haB
    obtain ⟨b, _, hb⟩ := existsUnique_branch_of_ne hT.2.1 hxy ha'.1 ha'.2
    exact hij ((hb i hai).trans (hb j haB).symm)
  have hsep : ¬ (T.deleteEdges {s(y, c)}).Reachable a z := by
    have h := not_reachable_across_branch_stem hT.2.1 hxy j hzj haB
    rw [hj] at h
    exact fun haz => h haz.symm
  have hyc : T.Adj y c := hj ▸ branchHead_adj_root j
  have obstruction := no_boundary_leaf_swap hk hT hdeg hmax hw hyw hyc ha ha'.2 hz'.2 hsep
  refine ⟨fun he => obstruction (Or.inl he) haz, ?_⟩
  by_contra! hn
  have hslack (v : (↑X : Type _)) (hzv : T.Adj z v) : T.degree z + T.degree v < k + 2 :=
    lt_of_le_of_ne (hT.2.2 hzv) (hn v hzv)
  exact obstruction (Or.inr ⟨degree_lt_of_slack_at_tight_edge hT.2.1 hdeg hxy htight hslack,
    hslack⟩) haz

-- An incidence from a y-side leaf into an x-side branch forces tightness.
private theorem boundary_incidence_x_branch [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    {i j : BranchIndex T x y} (hi : branchHead i = y) (hj : branchHead j = x)
    {a z : (↑X : Type _)} (ha : T.degree a = 1)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (haz : G.Adj a.val z.val) :
    ∃ v, T.Adj z v ∧ T.degree z + T.degree v = k + 2 := by
  obtain ⟨ha', _⟩ := mem_branchVertices.mp hai
  obtain ⟨hz', _⟩ := mem_branchVertices.mp hzj
  let D := T.deleteEdges {s(y, x)}
  have hya : D.Reachable y a := hi ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm i hai
  have hxz : D.Reachable x z := hj ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm j hzj
  have hbridge := isBridge_iff.mp
    ((isAcyclic_iff_forall_adj_isBridge.mp hT.2.1.isAcyclic) hxy.symm)
  have hsep : ¬ D.Reachable a z := fun h => hbridge (hya.trans (h.trans hxz.symm))
  by_contra! hn
  have hslack (v : (↑X : Type _)) (hzv : T.Adj z v) : T.degree z + T.degree v < k + 2 :=
    lt_of_le_of_ne (hT.2.2 hzv) (hn v hzv)
  exact no_boundary_leaf_swap hk hT hdeg hmax hw hyw hxy.symm ha ha'.2 hz'.2 hsep
    (Or.inr ⟨degree_lt_of_slack_at_tight_edge hT.2.1 hdeg hxy htight hslack, hslack⟩) haz

open private degree_delete_edge degree_sup_edge isTree_attach attach_le degree_attach_some
  degree_attach_none liftOld_adj_some from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

private theorem not_reachable_across_tree_cut {T : SimpleGraph V} (hT : T.IsTree)
    {x y a b : V} (hxy : T.Adj x y)
    (ha : (T.deleteEdges {s(x, y)}).Reachable x a)
    (hb : (T.deleteEdges {s(x, y)}).Reachable y b) :
    ¬ (T.deleteEdges {s(x, y)}).Reachable a b := by
  intro h
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy)
    (ha.trans (h.trans hb.symm))

private theorem no_y_side_leaf_adj_x [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) {i : BranchIndex T x y} (hi : branchHead i = y)
    {a : (↑X : Type _)} (ha : T.degree a = 1)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i)) :
    ¬ G.Adj a.val x.val := by
  have hay : a ≠ y := (mem_branchVertices.mp hai).choose.2
  have hreach := hi ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm i hai
  exact no_boundary_leaf_swap hk hT hdeg hmax hw hyw hxy.symm ha hay hxy.ne
    (not_reachable_across_tree_cut hT.2.1 hxy.symm hreach Reachable.rfl) (Or.inl rfl)

private theorem degree_swap_across_cut [Fintype V] {T : SimpleGraph V} {x y a b : V}
    (hxy : T.Adj x y) (hsep : ¬ (T.deleteEdges {s(x, y)}).Reachable a b) (v : V) :
    (T.deleteEdges {s(x, y)} ⊔ edge a b).degree v + (if v = x ∨ v = y then 1 else 0) =
      T.degree v + (if v = a ∨ v = b then 1 else 0) := by
  have hab : a ≠ b := fun h => hsep (h ▸ Reachable.rfl)
  rw [degree_sup_edge _ hab (fun h => hsep h.reachable), Nat.add_right_comm,
    degree_delete_edge T hxy v]

-- Retained edges with neither endpoint in P keep their old degree-sum bound.
private theorem degree_sum_le_after_leaf_exchange [Fintype V] {T : SimpleGraph V} {k : ℕ}
    (hT : AdjacentDegreeBound k T) {d : V → ℕ} (P : V → Prop)
    (hcap : ∀ v, d v ≤ k) (hsmall : ∀ v, P v → d v ≤ 2)
    (hstable : ∀ v, ¬ P v → d v ≤ T.degree v)
    {v z : V} (he : T.Adj v z ∨ P v ∨ P z) : d v + d z ≤ k + 2 := by
  by_cases hv : P v
  · exact Nat.add_le_add (hsmall v hv) (hcap z) |>.trans_eq (Nat.add_comm 2 k)
  by_cases hz : P z
  · exact Nat.add_le_add (hcap v) (hsmall z hz)
  exact (Nat.add_le_add (hstable v hv) (hstable z hz)).trans
    (hT (he.resolve_right (not_or.mpr ⟨hv, hz⟩)))

-- Replacing the edge az by a leaf incidence at z must turn a into a leaf.
private theorem degree_eq_two_of_leaf_adj_across_cut [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {a z u : (↑X : Type _)} (haz : T.Adj a z) (ha : 2 ≤ T.degree a)
    (hu : T.degree u = 1) (huz : G.Adj u.val z.val)
    (hsep : ¬ (T.deleteEdges {s(a, z)}).Reachable u z) :
    T.degree a = 2 := by
  let R := T.deleteEdges {s(a, z)} ⊔ edge u z
  have hua : u ≠ a := fun h => by rw [h] at hu; omega
  have huz' : u ≠ z := fun h => hsep (h ▸ Reachable.rfl)
  have hdegree (v : (↑X : Type _)) :
      R.degree v + (if v = a then 1 else 0) = T.degree v + (if v = u then 1 else 0) := by
    have h := degree_swap_across_cut haz hsep v
    change R.degree v + _ = _ at h
    by_cases hv : v = z
    · subst v
      simp [haz.ne.symm, huz'.symm] at h ⊢
      omega
    · simpa [hv] using h
  have huR : R.degree u = 2 := by simpa [hua, hu] using hdegree u
  have hstable (v : (↑X : Type _)) (hv : v ≠ u) : R.degree v ≤ T.degree v := by
    have h := hdegree v
    simp [hv] at h
    omega
  have hcap (v : (↑X : Type _)) : R.degree v ≤ k := by
    by_cases hv : v = u
    · rwa [hv, huR]
    · exact (hstable v hv).trans (hdeg v)
  have hbound : AdjacentDegreeBound k R := by
    intro v w hvw
    apply degree_sum_le_after_leaf_exchange hT.2.2 (fun v => v = u) hcap
      (fun v hv => hv ▸ huR.le) hstable
    rcases hvw with hvw | hvw
    · exact Or.inl (deleteEdges_adj.mp hvw).1
    · rcases ((edge_adj ..).mp hvw).1 with h | h
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.2)
  have hR : IsBoundedTreeOn G k X R :=
    ⟨sup_le ((deleteEdges_le _).trans hT.1)
      ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr huz)),
      isTree_swap_across_cut hT.2.1 hsep, hbound⟩
  by_contra hne
  have haR : 2 ≤ R.degree a := by
    have h := hdegree a
    simp [hua.symm] at h
    omega
  have hleaves : leaves R ⊆ (leaves T).erase u := by
    intro v hv
    have hvR := (Finset.mem_filter.mp hv).2
    have hvu : v ≠ u := fun he => by rw [he, huR] at hvR; omega
    have hva : v ≠ a := fun he => by rw [he] at hvR; omega
    exact Finset.mem_erase.mpr ⟨hvu, by simpa [hva, hvu, hvR] using (hdegree v).symm⟩
  exact (not_lt_of_ge (hmin R hR))
    ((Finset.card_le_card hleaves).trans_lt (Finset.card_erase_lt_of_mem (by simp [hu])))

-- Rerouting xy to an x-side leaf would force x to have degree two.
private theorem no_x_side_leaf_adj_y_of_degree_ge_three [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {x y : (↑X : Type _)} (hxy : T.Adj x y) (hx : 3 ≤ T.degree x)
    {i : BranchIndex T x y} (hi : branchHead i = x)
    {a : (↑X : Type _)} (ha : T.degree a = 1)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i)) :
    ¬ G.Adj a.val y.val := by
  intro hay
  have hreach := hi ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm i hai
  have hsep : ¬ (T.deleteEdges {s(x, y)}).Reachable a y := by
    rw [Sym2.eq_swap]
    exact fun h => not_reachable_across_tree_cut hT.2.1 hxy.symm Reachable.rfl hreach h.symm
  have := degree_eq_two_of_leaf_adj_across_cut hk hT hdeg hmin hxy (by omega) ha hay hsep
  omega

-- A y-side incidence at the x-side root makes the chord from x to its own leaf impossible.
private theorem no_x_own_leaf_adj_of_y_side_incidence_at_root [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) {i j : BranchIndex T x y} (hi : branchHead i = y) (hj : branchHead j = x)
    {a b : (↑X : Type _)} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i))
    (hbj : b ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (hac : G.Adj a.val (branchRoot j).val.val) :
    ¬ G.Adj b.val x.val := by
  intro hbx
  obtain ⟨ha', _⟩ := mem_branchVertices.mp hai
  obtain ⟨hb', hbC⟩ := mem_branchVertices.mp hbj
  let c := (branchRoot j).val
  have hc' := (branchRoot j).property
  have hcx : c ≠ x := hc'.1
  have hcy : c ≠ y := hc'.2
  have hcj : c ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j) :=
    mem_branchVertices.mpr ⟨hc', rfl⟩
  let D := T.deleteEdges {s(y, x)}
  have hya : D.Reachable y a :=
    hi ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm i hai
  have hxj {v : (↑X : Type _)} (hv : v ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j)) :
      D.Reachable x v := hj ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm j hv
  have hs₁ := not_reachable_across_tree_cut hT.2.1 hxy.symm hya (hxj hcj)
  have hab : a ≠ b := fun h => not_reachable_across_tree_cut hT.2.1 hxy.symm hya
    (hxj hbj) (h ▸ Reachable.rfl)
  have hac' : a ≠ c := fun h => hs₁ (h ▸ Reachable.rfl)
  let R := D ⊔ edge a c
  have hR : R.IsTree := isTree_swap_across_cut hT.2.1 hs₁
  have hxc : T.Adj x c := hj ▸ branchHead_adj_root j
  have hxcR : R.Adj x c :=
    Or.inl (deleteEdges_adj.mpr ⟨hxc, by simp [hxy.ne, hcy]⟩)
  let E := R.deleteEdges {s(x, c)}
  -- The path from the root to its leaf lies entirely inside the branch.
  let f : T.induce (awayFromEdge x y) →g E :=
    ⟨Subtype.val, fun {u v} huv => deleteEdges_adj.mpr
      ⟨Or.inl (deleteEdges_adj.mpr ⟨huv, by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (h | h)
        · exact u.property.2 h.1
        · exact u.property.1 h.1⟩), by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (h | h)
        · exact u.property.1 h.1
        · exact v.property.1 h.2⟩⟩
  have hcb : E.Reachable c b :=
    ((branchComponentEquiv hT.2.1 hxy j).reachable_of_mem_supp rfl hbC).map f
  have hs₂ : ¬ E.Reachable x b :=
    not_reachable_across_tree_cut hR hxcR Reachable.rfl hcb
  let Q := E ⊔ edge x b
  let S := Q.map Function.Embedding.some ⊔ edge none (some y)
  let H := G.induce (X : Set V)
  have hRG : R ≤ H := sup_le ((deleteEdges_le _).trans hT.1)
    ((edge_le_iff (G := H)).mpr (Or.inr hac))
  have hQG : Q ≤ H := sup_le ((deleteEdges_le _).trans hRG)
    ((edge_le_iff (G := H)).mpr (Or.inr hbx.symm))
  have hmap : Q.map Function.Embedding.some ≤ G.comap (extendCarrier hw) :=
    (map_le_iff_le_comap (f := Function.Embedding.some)).mpr (fun _ _ h => hQG h)
  apply maximal_tree_no_extension hw hmax
  refine ⟨S, attach_le hmap hyw.symm, isTree_attach Q (isTree_swap_across_cut hR hs₂) y, ?_⟩
  have hdegree (v : (↑X : Type _)) :
      S.degree (some v) + (if v = x then 1 else 0) =
        T.degree v + (if v = a ∨ v = b then 1 else 0) := by
    have h₁ := degree_swap_across_cut hxy.symm hs₁ v
    have h₂ := degree_swap_across_cut hxcR hs₂ v
    have h₃ := degree_attach_some Q y v
    change R.degree v + _ = _ at h₁
    change Q.degree v + _ = R.degree v + _ at h₂
    change S.degree (some v) = _ at h₃
    by_cases hvx : v = x
    · subst v
      simp [hxy.ne, ha'.1.symm, hb'.1.symm, hcx.symm] at h₁ h₂ h₃ ⊢
      omega
    by_cases hvy : v = y
    · subst v
      simp [hxy.ne.symm, ha'.2.symm, hb'.2.symm, hcy.symm] at h₁ h₂ h₃ ⊢
      omega
    by_cases hvc : v = c
    · subst v
      simp [hcx, hcy, hac'.symm] at h₁ h₂ h₃ ⊢
      omega
    simp [hvx, hvy, hvc] at h₁ h₂ h₃ ⊢
    by_cases hva : v = a
    · subst v
      simp [hab] at h₁ h₂ ⊢
      omega
    · simp [hva] at h₁ ⊢
      omega
  have hsmall (v : (↑X : Type _)) (hv : v = a ∨ v = b) : S.degree (some v) ≤ 2 := by
    rcases hv with hv | hv
    · rw [hv]
      simpa [ha'.1, ha] using (hdegree a).le
    · rw [hv]
      simpa [hb'.1, hb] using (hdegree b).le
  have hstable (v : (↑X : Type _)) (hv : ¬ (v = a ∨ v = b)) :
      S.degree (some v) ≤ T.degree v := by
    have h := hdegree v
    simp [hv] at h
    omega
  have hcap (v : (↑X : Type _)) : S.degree (some v) ≤ k := by
    by_cases hv : v = a ∨ v = b
    · exact (hsmall v hv).trans hk
    · exact (hstable v hv).trans (hdeg v)
  have hsum {v z : (↑X : Type _)} (hvz : Q.Adj v z) :
      S.degree (some v) + S.degree (some z) ≤ k + 2 := by
    apply degree_sum_le_after_leaf_exchange hT.2.2 (fun v => v = a ∨ v = b)
      hcap hsmall hstable
    rcases hvz with hvz | hvz
    · rcases (deleteEdges_adj.mp hvz).1 with hvz | hvz
      · exact Or.inl (deleteEdges_adj.mp hvz).1
      · rcases ((edge_adj ..).mp hvz).1 with h | h
        · exact Or.inr (Or.inl (Or.inl h.1))
        · exact Or.inr (Or.inr (Or.inl h.2))
    · rcases ((edge_adj ..).mp hvz).1 with h | h
      · exact Or.inr (Or.inr (Or.inr h.2))
      · exact Or.inr (Or.inl (Or.inr h.1))
  have hnone : S.degree none = 1 := degree_attach_none Q y
  rintro (_ | v) (_ | z) hvz
  · exact (hvz.ne rfl).elim
  · have := hcap z
    omega
  · have := hcap v
    omega
  · apply hsum
    rcases hvz with hvz | hvz
    · exact liftOld_adj_some.mp hvz
    · simp [edge_adj] at hvz

private theorem x_side_branch_unique_of_degree_two [Fintype V] {T : SimpleGraph V}
    {x y : V} (hxy : T.Adj x y) (hx : T.degree x = 2) {i j : BranchIndex T x y}
    (hi : branchHead i = x) (hj : branchHead j = x) : i = j := by
  let _ : DecidableEq V := Classical.decEq _
  have hc : #((T.neighborFinset x).erase y) ≤ 1 := by
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset x y).mpr hxy),
      card_neighborFinset_eq_degree, hx]
  rcases i with a | a
  · rcases j with b | b
    · exact congrArg Sum.inl (Subtype.ext (Finset.card_le_one_iff.mp hc a.property b.property))
    · exact (hxy.ne hj.symm).elim
  · exact (hxy.ne hi.symm).elim

-- The selected leaves contribute at most k + 1 incidences at the two heads.
-- If the unique x-side root has multiple incidences, x contributes none.
private theorem branch_leaves_head_incidence [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    (u : BranchIndex T x y → (↑X : Type _)) (hu : Function.Injective u)
    (hbranch : ∀ i, u i ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i) ∧
      T.degree (u i) = 1) :
    let U := Finset.univ.image (fun i => (u i).val)
    let m (v : (↑X : Type _)) := #(U.filter fun a => G.Adj v.val a)
    #U = k ∧ m x + m y ≤ k + 1 ∧
      ∀ (j : BranchIndex T x y), branchHead j = x → T.degree x = 2 →
        2 ≤ m (branchRoot j).val → m x = 0 ∧ m x + m y ≤ k := by
  intro U m
  have hUc : #U = k := by
    change #(Finset.univ.image (Subtype.val ∘ u)) = k
    rw [Finset.card_image_of_injective _ (Subtype.val_injective.comp hu), Finset.card_univ,
      card_branchIndex_of_tight hxy htight]
  have hx₂ : 2 ≤ T.degree x := by
    have := hdeg y
    omega
  have hk : 2 ≤ k := hx₂.trans (hdeg x)
  have hSource {v : V} (hv : v ∈ U) : ∃ i, (u i).val = v := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
    exact ⟨i, hi⟩
  have hxSide (i : BranchIndex T x y) (hi : G.Adj x.val (u i).val) : branchHead i = x := by
    rcases branchHead_eq_or i with h | h
    · exact h
    · exact (no_y_side_leaf_adj_x hk hT hdeg hmax hw hyw hxy h
        (hbranch i).2 (hbranch i).1 hi.symm).elim
  have hyCount : m y ≤ k := (Finset.card_filter_le _ _).trans_eq hUc
  refine ⟨hUc, ?_, ?_⟩
  · by_cases hx : T.degree x = 2
    · have hxCount : m x ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        obtain ⟨haU, hxa⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbU, hxb⟩ := Finset.mem_filter.mp hb
        obtain ⟨i, rfl⟩ := hSource haU
        obtain ⟨j, rfl⟩ := hSource hbU
        have hij := x_side_branch_unique_of_degree_two hxy hx (hxSide i hxa) (hxSide j hxb)
        rw [hij]
      omega
    · have hd : Disjoint (U.filter fun a => G.Adj x.val a) (U.filter fun a => G.Adj y.val a) := by
        apply Finset.disjoint_left.mpr
        intro a hxa hya
        obtain ⟨haU, hxa⟩ := Finset.mem_filter.mp hxa
        obtain ⟨i, rfl⟩ := hSource haU
        exact no_x_side_leaf_adj_y_of_degree_ge_three hk hT hdeg hmin hxy (by omega)
          (hxSide i hxa) (hbranch i).2 (hbranch i).1 (Finset.mem_filter.mp hya).2.symm
      have hsub : (U.filter fun a => G.Adj x.val a) ∪ (U.filter fun a => G.Adj y.val a) ⊆ U :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, hUc] at hcard
      exact hcard.trans (Nat.le_succ k)
  · intro j hj hx hroot
    let c := (branchRoot j).val
    obtain ⟨i, hi, hic⟩ : ∃ i, branchHead i = y ∧ G.Adj (u i).val c.val := by
      by_contra! hno
      have hcount : m c ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro a b ha hb
        have hOwn {a : V} (ha : a ∈ U.filter fun a => G.Adj c.val a) : a = (u j).val := by
          obtain ⟨haU, hca⟩ := Finset.mem_filter.mp ha
          obtain ⟨i, rfl⟩ := hSource haU
          rcases branchHead_eq_or i with hi | hi
          · rw [x_side_branch_unique_of_degree_two hxy hx hi hj]
          · exact (hno i hi hca.symm).elim
        exact (hOwn ha).trans (hOwn hb).symm
      exact (not_le_of_gt hroot) hcount
    have hno := no_x_own_leaf_adj_of_y_side_incidence_at_root hk hT hdeg hmax hw hyw hxy hi hj
      (hbranch i).2 (hbranch j).2 (hbranch i).1 (hbranch j).1 hic
    have hxCount : m x = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨haU, hxa⟩ := Finset.mem_filter.mp ha
      obtain ⟨i, rfl⟩ := hSource haU
      rw [x_side_branch_unique_of_degree_two hxy hx (hxSide i hxa) hj] at hxa
      exact hno hxa.symm
    exact ⟨hxCount, by simpa [hxCount] using hyCount⟩

-- A walk stays available when the deleted edge is in a different component.
private theorem reachable_delete_edge_of_not_reachable {T : SimpleGraph V} {u v a z : V}
    (huv : T.Reachable u v) (hua : ¬ T.Reachable u a) :
    (T.deleteEdges {s(a, z)}).Reachable u v := by
  obtain ⟨p⟩ := huv
  exact reachable_deleteEdges_iff_exists_walk.mpr
    ⟨p, fun he => hua ⟨p.takeUntil a (p.fst_mem_support_of_mem_edges he)⟩⟩

-- A selected leaf on the parent side can reattach the child. This also applies
-- to edges in an off-path subtree when the selected leaf lies outside it.
private theorem degree_eq_two_of_leaf_adj_to_child [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {a z u : (↑X : Type _)} (haz : T.Adj a z) (hua : u ≠ a) (hu : T.degree u = 1)
    (huz : G.Adj u.val z.val)
    (houtside : ¬ (T.deleteEdges {s(a, z)}).Reachable z u) :
    T.degree a = 2 := by
  have hreach := (reaches_cut_endpoint hT.2.1 a z u).resolve_right
    (fun h => houtside h.symm)
  have hd := degree_delete_edge T haz a
  simp only [true_or, ite_true] at hd
  have hpos := hreach.degree_pos_right hua
  exact degree_eq_two_of_leaf_adj_across_cut hk hT hdeg hmin haz (by omega) hu huz
    (fun h => houtside h.symm)

private theorem branch_outside_reachable_after_stem_cut [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) (j : BranchIndex T x y) {u : V}
    (hu : u ∉ branchVertices (branchComponentEquiv hT hxy j)) :
    (T.deleteEdges {s(branchHead j, (branchRoot j).val)}).Reachable (branchHead j) u := by
  have hc : (branchRoot j).val ∈ branchVertices (branchComponentEquiv hT hxy j) :=
    mem_branchVertices.mpr ⟨(branchRoot j).property, rfl⟩
  rcases reaches_cut_endpoint hT (branchHead j) (branchRoot j).val u with h | h
  · exact h.symm
  · exact (not_reachable_across_branch_stem hT hxy j hc hu h.symm).elim

private theorem branch_predecessor_reaches_external_leaf [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) (j : BranchIndex T x y)
    {a z u : V} (haj : a ∈ branchVertices (branchComponentEquiv hT hxy j))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT hxy j))
    (hu : u ∉ branchVertices (branchComponentEquiv hT hxy j))
    (hprefix : (T.deleteEdges {s(a, z)}).Reachable (branchRoot j).val a) :
    (T.deleteEdges {s(a, z)}).Reachable a u := by
  let D := T.deleteEdges {s(a, z)}
  have hhead : branchHead j ≠ a := by
    obtain ⟨ha, _⟩ := mem_branchVertices.mp haj
    rcases branchHead_eq_or j with h | h
    · rw [h]
      exact ha.1.symm
    · rw [h]
      exact ha.2.symm
  have hhead' : branchHead j ≠ z := by
    obtain ⟨hz, _⟩ := mem_branchVertices.mp hzj
    rcases branchHead_eq_or j with h | h
    · rw [h]
      exact hz.1.symm
    · rw [h]
      exact hz.2.symm
  have hstem : D.Adj (branchHead j) (branchRoot j).val := deleteEdges_adj.mpr
    ⟨branchHead_adj_root j, fun h => (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h)).elim
      (fun h => hhead h.1) (fun h => hhead' h.1)⟩
  have hout := (branch_outside_reachable_after_stem_cut hT hxy j hu).symm
  have hsep := not_reachable_across_branch_stem hT hxy j haj hu
  have houter : D.Reachable u (branchHead j) :=
    (reachable_delete_edge_of_not_reachable (z := z) hout (fun h => hsep h.symm)).mono
      (deleteEdges_mono (deleteEdges_le _))
  exact hprefix.symm.trans (hstem.reachable.symm.trans houter.symm)

-- The path pieces on each side of az survive deletion of az.
private theorem path_pieces_reachable_after_cut {T : SimpleGraph V} {r a z u : V}
    (haz : T.Adj a z) (p : T.Walk r a) (q : T.Walk z u)
    (hp : (p.append (Walk.cons haz q)).IsPath) :
    (T.deleteEdges {s(a, z)}).Reachable r a ∧ (T.deleteEdges {s(a, z)}).Reachable z u := by
  have hn := hp.isTrail.edges_nodup
  rw [Walk.edges_append, Walk.edges_cons, List.nodup_append, List.nodup_cons] at hn
  exact ⟨reachable_deleteEdges_iff_exists_walk.mpr
    ⟨p, fun he => hn.2.2 _ he _ List.mem_cons_self rfl⟩,
    reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hn.2.1.1⟩⟩

-- The predecessor on a chosen branch path has degree two at an external incidence.
private theorem branch_predecessor_degree_eq_two [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {x y : (↑X : Type _)} (hxy : T.Adj x y)
    (u : BranchIndex T x y → (↑X : Type _))
    (hu : ∀ i, u i ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i) ∧
      T.degree (u i) = 1)
    {i j : BranchIndex T x y} (hij : i ≠ j)
    {a z : (↑X : Type _)} (haz : T.Adj a z)
    (haj : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (p : T.Walk (branchRoot j).val a) (q : T.Walk z (u j))
    (hp : (p.append (Walk.cons haz q)).IsPath)
    (huz : G.Adj (u i).val z.val) :
    T.degree a = 2 := by
  have hui : u i ∉ branchVertices (branchComponentEquiv hT.2.1 hxy j) := by
    intro h
    obtain ⟨hv, _⟩ := mem_branchVertices.mp h
    obtain ⟨b, _, hb⟩ := existsUnique_branch_of_ne hT.2.1 hxy hv.1 hv.2
    exact hij ((hb i (hu i).1).trans (hb j h).symm)
  have hprefix := (path_pieces_reachable_after_cut haz p q hp).1
  have hne : u i ≠ a := fun h => hui (by rwa [h])
  have hreach := branch_predecessor_reaches_external_leaf hT.2.1 hxy j haj hzj hui hprefix
  exact degree_eq_two_of_leaf_adj_to_child hk hT hdeg hmin haz hne (hu i).2 huz
    (fun h => not_reachable_across_tree_cut hT.2.1 haz hreach Reachable.rfl h.symm)

-- Unique paths preserve reachability when both cuts leave the endpoints connected.
private theorem reachable_after_two_tree_cuts {T : SimpleGraph V} (hT : T.IsTree)
    {E F : Set (Sym2 V)} {u v : V} (hE : (T.deleteEdges E).Reachable u v)
    (hF : (T.deleteEdges F).Reachable u v) :
    ((T.deleteEdges E).deleteEdges F).Reachable u v := by
  obtain ⟨p, hp⟩ := hE.exists_isPath
  obtain ⟨q, hq⟩ := hF.exists_isPath
  have heq := (hT.existsUnique_path u v).unique (hp.mapLe (deleteEdges_le E))
    (hq.mapLe (deleteEdges_le F))
  refine ⟨p.transfer _ fun e he => ?_⟩
  have he' : e ∈ q.edges := by
    rw [← q.edges_mapLe_eq_edges (deleteEdges_le F), ← heq, p.edges_mapLe_eq_edges]
    exact he
  rw [edgeSet_deleteEdges]
  have heF : e ∈ T.edgeSet \ F := by
    simpa only [edgeSet_deleteEdges] using q.edges_subset_edgeSet he'
  exact ⟨p.edges_subset_edgeSet he, heF.2⟩

-- Replace az first. The former stem then separates the prefix from the exterior,
-- which already reaches the suffix through the first incidence.
private theorem no_two_leaf_incidences_across_nested_cuts [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {h c a z u t : (↑X : Type _)} (haz : T.Adj a z)
    (hstem : (T.deleteEdges {s(a, z)}).Adj h c)
    (hh : 3 ≤ T.degree h ∨
      (∃ w ∉ X, G.Adj h.val w) ∧
        (∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
          IsBoundedTreeOn G k Y R → #Y ≤ #X))
    (hu : T.degree u = 1) (ht : T.degree t = 1)
    (hut : u ≠ t) (huh : u ≠ h) (hth : t ≠ h)
    (huz : G.Adj u.val z.val) (hta : G.Adj t.val a.val)
    (hprefix : (T.deleteEdges {s(a, z)}).Reachable c a)
    (hinside : (T.deleteEdges {s(h, c)}).Reachable c a)
    (houtside : (T.deleteEdges {s(h, c)}).Reachable h u)
    (hsecond : (T.deleteEdges {s(h, c)}).Reachable h t ∨
      (T.deleteEdges {s(a, z)}).Reachable z t) : False := by
  let D := T.deleteEdges {s(a, z)}
  let R := D ⊔ edge u z
  let E := R.deleteEdges {s(h, c)}
  let Q := E ⊔ edge t a
  have hhc : T.Adj h c := (deleteEdges_adj.mp hstem).1
  have hkeep {v w : (↑X : Type _)} (hv : (D.deleteEdges {s(h, c)}).Reachable v w) :
      E.Reachable v w := hv.mono (deleteEdges_mono le_sup_left)
  have hout {v : (↑X : Type _)} (hv : (T.deleteEdges {s(h, c)}).Reachable h v) :
      (D.deleteEdges {s(h, c)}).Reachable h v := by
    have hsep := not_reachable_across_tree_cut hT.2.1 hhc Reachable.rfl hinside
    simpa only [D, deleteEdges_deleteEdges, Set.union_comm] using
      reachable_delete_edge_of_not_reachable (z := z) hv hsep
  have hhu : D.Reachable h u := (hout houtside).mono (deleteEdges_le _)
  have hha : D.Reachable h a := hstem.reachable.trans hprefix
  have hsep₁ := not_reachable_across_tree_cut hT.2.1 haz (hha.symm.trans hhu) Reachable.rfl
  have hR := isTree_swap_across_cut hT.2.1 hsep₁
  have hstemR : R.Adj h c := Or.inl hstem
  have huz' : u ≠ z := fun h => hsep₁ (h ▸ Reachable.rfl)
  have hnew : E.Adj u z := by
    have he : R.Adj u z := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, huz'⟩)
    refine deleteEdges_adj.mpr ⟨he, ?_⟩
    intro he
    exact hsep₁ (((Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he)).elim
      (fun he => (he.1.symm ▸ he.2.symm ▸ hstem : D.Adj u z))
      (fun he => (he.1.symm ▸ he.2.symm ▸ hstem.symm : D.Adj u z))).reachable)
  have hht : E.Reachable h t := by
    rcases hsecond with ht | ht
    · exact hkeep (hout ht)
    · have hzh := not_reachable_across_tree_cut hT.2.1 haz hha.symm Reachable.rfl
      have hzt : E.Reachable z t :=
        hkeep (reachable_delete_edge_of_not_reachable (z := c) ht (fun he => hzh he.symm))
      exact (hkeep (hout houtside)).trans (hnew.reachable.trans hzt)
  have hca : E.Reachable c a :=
    hkeep (reachable_after_two_tree_cuts hT.2.1 hprefix hinside)
  have hsep₂ := not_reachable_across_tree_cut hR hstemR hht hca
  have hQ := isTree_swap_across_cut hR hsep₂
  have huc : u ≠ c := fun he =>
    not_reachable_across_tree_cut hT.2.1 hhc houtside Reachable.rfl (he ▸ Reachable.rfl)
  have htc : t ≠ c := fun he =>
    hsep₂ (show E.Reachable t a by rwa [he])
  have hta' : t ≠ a := fun he => hsep₂ (he ▸ Reachable.rfl)
  have indicator (v l r : (↑X : Type _)) (hlr : l ≠ r) (d : Decidable (v = l ∨ v = r)) :
      @ite ℕ (v = l ∨ v = r) d 1 0 =
        (if v = l then 1 else 0) + (if v = r then 1 else 0 : ℕ) := by
    by_cases hv : v = l
    · subst v
      simp [hlr]
    · simp [hv]
  have hdegree (v : (↑X : Type _)) :
      Q.degree v + (if v = h then 1 else 0) + (if v = c then 1 else 0) =
        T.degree v + (if v = u then 1 else 0) + (if v = t then 1 else 0) := by
    have h₁ := degree_swap_across_cut haz hsep₁ v
    have h₂ := degree_swap_across_cut hstemR hsep₂ v
    change R.degree v + _ = _ at h₁
    change Q.degree v + _ = R.degree v + _ at h₂
    rw [indicator v a z haz.ne, indicator v u z huz'] at h₁
    rw [indicator v h c hhc.ne, indicator v t a hta'] at h₂
    omega
  have huQ : Q.degree u = 2 := by simpa [huh, huc, hu, hut] using hdegree u
  have htQ : Q.degree t = 2 := by simpa [hth, htc, ht, hut.symm] using hdegree t
  have hAdj {v w : (↑X : Type _)} (hv : Q.Adj v w) :
      T.Adj v w ∨ (v = u ∨ v = t) ∨ (w = u ∨ w = t) := by
    rcases hv with hv | hv
    · rcases (deleteEdges_adj.mp hv).1 with hv | hv
      · exact Or.inl (deleteEdges_adj.mp hv).1
      · rcases ((edge_adj ..).mp hv).1 with he | he
        · exact Or.inr (Or.inl (Or.inl he.1))
        · exact Or.inr (Or.inr (Or.inl he.2))
    · rcases ((edge_adj ..).mp hv).1 with he | he
      · exact Or.inr (Or.inl (Or.inr he.1))
      · exact Or.inr (Or.inr (Or.inr he.2))
  have hRG : R ≤ G.induce (X : Set V) := sup_le ((deleteEdges_le _).trans hT.1)
    ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr huz))
  have hQG : Q ≤ G.induce (X : Set V) := sup_le ((deleteEdges_le _).trans hRG)
    ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr hta))
  have hcap (d : (↑X : Type _) → ℕ) (hsmall : ∀ v, v = u ∨ v = t → d v ≤ 2)
      (hstable : ∀ v, ¬ (v = u ∨ v = t) → d v ≤ T.degree v) (v : (↑X : Type _)) :
      d v ≤ k := by
    by_cases hv : v = u ∨ v = t
    · exact (hsmall v hv).trans hk
    · exact (hstable v hv).trans (hdeg v)
  rcases hh with hh | ⟨⟨w, hw, hhw⟩, hmax⟩
  · have hsmall (v : (↑X : Type _)) (hv : v = u ∨ v = t) : Q.degree v ≤ 2 :=
      hv.elim (fun hv => hv ▸ huQ.le) (fun hv => hv ▸ htQ.le)
    have hstable (v : (↑X : Type _)) (hv : ¬ (v = u ∨ v = t)) : Q.degree v ≤ T.degree v := by
      have he := hdegree v
      simp only [not_or.mp hv, ite_false, Nat.add_zero] at he
      omega
    have hbound : AdjacentDegreeBound k Q := fun _ _ hv =>
      degree_sum_le_after_leaf_exchange hT.2.2 (fun v => v = u ∨ v = t)
        (hcap _ hsmall hstable) hsmall hstable (hAdj hv)
    have hhQ : 2 ≤ Q.degree h := by
      have he := hdegree h
      simp [hhc.ne, huh.symm, hth.symm] at he
      omega
    have hsub : leaves Q ⊆ insert c (((leaves T).erase u).erase t) := by
      intro v hv
      have hvQ := (Finset.mem_filter.mp hv).2
      by_cases hvc : v = c
      · exact Finset.mem_insert.mpr (Or.inl hvc)
      have hvh : v ≠ h := fun he => by rw [he] at hvQ; omega
      have hvu : v ≠ u := fun he => by rw [he, huQ] at hvQ; omega
      have hvt : v ≠ t := fun he => by rw [he, htQ] at hvQ; omega
      have hvT : T.degree v = 1 := by simpa [hvh, hvc, hvu, hvt, hvQ] using (hdegree v).symm
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
        ⟨hvt, Finset.mem_erase.mpr ⟨hvu, by simp [hvT]⟩⟩))
    have huT : u ∈ leaves T := by simp [hu]
    have htT : t ∈ (leaves T).erase u := by simp [hut.symm, ht]
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_erase_of_mem htT, Finset.card_erase_of_mem huT] at hcard
    have htwo : 2 ≤ #(leaves T) :=
      Finset.one_lt_card.mpr ⟨u, huT, t, (Finset.mem_erase.mp htT).2, hut⟩
    have hminQ := hmin Q ⟨hQG, hQ, hbound⟩
    omega
  · let S := Q.map Function.Embedding.some ⊔ edge none (some h)
    have hmap : Q.map Function.Embedding.some ≤ G.comap (extendCarrier hw) :=
      (map_le_iff_le_comap (f := Function.Embedding.some)).mpr (fun _ _ he => hQG he)
    apply maximal_tree_no_extension hw hmax
    refine ⟨S, attach_le hmap hhw.symm, isTree_attach Q hQ h, ?_⟩
    have hdegS (v : (↑X : Type _)) :
        S.degree (some v) + (if v = c then 1 else 0) =
          T.degree v + (if v = u then 1 else 0) + (if v = t then 1 else 0) := by
      change (Q.map Function.Embedding.some ⊔ edge none (some h)).degree (some v) + _ = _
      rw [degree_attach_some]
      have he := hdegree v
      by_cases hv : v = h <;> simpa [hv, Nat.add_assoc] using he
    have hsmall (v : (↑X : Type _)) (hv : v = u ∨ v = t) : S.degree (some v) ≤ 2 := by
      rcases hv with hv | hv
      · rw [hv]
        simpa [huc, hu, hut] using (hdegS u).le
      · rw [hv]
        simpa [htc, ht, hut.symm] using (hdegS t).le
    have hstable (v : (↑X : Type _)) (hv : ¬ (v = u ∨ v = t)) :
        S.degree (some v) ≤ T.degree v := by
      have he := hdegS v
      simp only [not_or.mp hv, ite_false, Nat.add_zero] at he
      omega
    have hnone : S.degree none = 1 := degree_attach_none Q h
    rintro (_ | v) (_ | w) hvw
    · exact (hvw.ne rfl).elim
    · have := hcap _ hsmall hstable w
      omega
    · have := hcap _ hsmall hstable v
      omega
    · apply degree_sum_le_after_leaf_exchange hT.2.2 (fun v => v = u ∨ v = t)
        (hcap _ hsmall hstable) hsmall hstable
      apply hAdj
      rcases hvw with hvw | hvw
      · exact liftOld_adj_some.mp hvw
      · simp [edge_adj] at hvw

-- Use the stem at y or at a branching x. When x has degree two, its unique
-- branch instead detaches at yx, so the same outside edge compensates the cut.
private theorem no_two_branch_predecessor_incidences [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    (u : BranchIndex T x y → (↑X : Type _)) (hu : Function.Injective u)
    (hbranch : ∀ i, u i ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i) ∧
      T.degree (u i) = 1)
    {i j t : BranchIndex T x y} (hij : i ≠ j) (hit : i ≠ t)
    {a z : (↑X : Type _)} (haz : T.Adj a z)
    (haj : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (p : T.Walk (branchRoot j).val a) (q : T.Walk z (u j))
    (hp : (p.append (Walk.cons haz q)).IsPath)
    (huz : G.Adj (u i).val z.val) : ¬ G.Adj (u t).val a.val := by
  intro hta
  let B := branchVertices (branchComponentEquiv hT.2.1 hxy j)
  let r := (branchRoot j).val
  let D := T.deleteEdges {s(a, z)}
  obtain ⟨hprefix, hsuffix⟩ := path_pieces_reachable_after_cut haz p q hp
  have hout {b : BranchIndex T x y} (hb : b ≠ j) : u b ∉ B := by
    intro hb'
    obtain ⟨hv, _⟩ := mem_branchVertices.mp hb'
    obtain ⟨l, _, hl⟩ := existsUnique_branch_of_ne hT.2.1 hxy hv.1 hv.2
    exact hb ((hl b (hbranch b).1).trans (hl j hb').symm)
  have survives {h c : (↑X : Type _)} (he : T.Adj h c) (hha : h ≠ a) (hhz : h ≠ z) :
      D.Adj h c := deleteEdges_adj.mpr
    ⟨he, fun hs => (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hs)).elim
      (fun he => hha he.1) (fun he => hhz he.1)⟩
  obtain ⟨ha, haC⟩ := mem_branchVertices.mp haj
  obtain ⟨hz, _⟩ := mem_branchVertices.mp hzj
  have hleaf (b : BranchIndex T x y) : u b ≠ x ∧ u b ≠ y :=
    (mem_branchVertices.mp (hbranch b).1).choose
  have hstemX (hj : branchHead j = x) : D.Adj x r :=
    survives (hj ▸ branchHead_adj_root j) ha.1.symm hz.1.symm
  have exchange {h c : (↑X : Type _)} (hstem : D.Adj h c)
      (hh : 3 ≤ T.degree h ∨ ∃ w ∉ X, G.Adj h.val w)
      (hih : u i ≠ h) (hth : u t ≠ h) (hp : D.Reachable c a)
      (hinside : (T.deleteEdges {s(h, c)}).Reachable c a)
      (houtside : ∀ {b : BranchIndex T x y}, b ≠ j →
        (T.deleteEdges {s(h, c)}).Reachable h (u b)) : False := by
    apply no_two_leaf_incidences_across_nested_cuts hk hT hdeg hmin haz hstem
      (hh.imp id (fun h => ⟨h, hmax⟩))
      (hbranch i).2 (hbranch t).2 (fun h => hit (hu h)) hih hth huz hta hp hinside
      (houtside hij)
    by_cases htj : t = j
    · exact Or.inr (by simpa [htj] using hsuffix)
    · exact Or.inl (houtside htj)
  by_cases hspecial : branchHead j = x ∧ T.degree x = 2
  · have honY {b : BranchIndex T x y} (hb : b ≠ j) : branchHead b = y := by
      exact (branchHead_eq_or b).resolve_left fun hbx =>
        hb (x_side_branch_unique_of_degree_two hxy hspecial.2 hbx hspecial.1)
    refine exchange (h := y) (c := x) (survives hxy.symm ha.2.symm hz.2.symm)
      (Or.inr ⟨w, hw, hyw⟩) (hleaf i).2 (hleaf t).2
      ((hstemX hspecial.1).reachable.trans hprefix) ?_ ?_
    · simpa only [hspecial.1] using branch_reachable_after_central_cut hT.2.1 hxy.symm j haj
    · intro b hb
      simpa only [honY hb] using
        branch_reachable_after_central_cut hT.2.1 hxy.symm b (hbranch b).1
  · let h := branchHead j
    have hh : 3 ≤ T.degree h ∨ ∃ w ∉ X, G.Adj h.val w := by
      rcases branchHead_eq_or j with hj | hj
      · have hx : 2 ≤ T.degree x := by have := hdeg y; omega
        have hne : T.degree x ≠ 2 := fun he => hspecial ⟨hj, he⟩
        left
        change 3 ≤ T.degree (branchHead j)
        rw [hj]
        omega
      · exact Or.inr ⟨w, hw, by simpa only [h, hj] using hyw⟩
    have hne {v : (↑X : Type _)} (hv : v ≠ x ∧ v ≠ y) : v ≠ h := by
      rcases branchHead_eq_or j with hj | hj
      · simpa only [h, hj] using hv.1
      · simpa only [h, hj] using hv.2
    let f : T.induce (awayFromEdge x y) →g T.deleteEdges {s(h, r)} :=
      ⟨Subtype.val, fun {v b} hv => deleteEdges_adj.mpr
        ⟨hv, fun he => (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he)).elim
          (fun he => hne v.property he.1) (fun he => hne b.property he.2)⟩⟩
    have hinside : (T.deleteEdges {s(h, r)}).Reachable r a :=
      ((branchComponentEquiv hT.2.1 hxy j).reachable_of_mem_supp rfl haC).map f
    exact exchange (survives (branchHead_adj_root j) (hne ha).symm (hne hz).symm) hh
      (hne (hleaf i)) (hne (hleaf t)) hprefix hinside
      (fun {b} hb => branch_outside_reachable_after_stem_cut hT.2.1 hxy j (hout hb))

-- The stem cut separates the entire off-path subtree from both incidence leaves.
private theorem no_two_off_path_leaf_incidences [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {s r a z u t : (↑X : Type _)} (hsr : T.Adj s r) (hs : 3 ≤ T.degree s)
    (haz : T.Adj a z) (ha : (T.deleteEdges {s(s, r)}).Reachable r a)
    (hz : (T.deleteEdges {s(s, r)}).Reachable r z)
    (hu : (T.deleteEdges {s(s, r)}).Reachable s u)
    (ht : (T.deleteEdges {s(s, r)}).Reachable s t)
    (hul : T.degree u = 1) (htl : T.degree t = 1) (hut : u ≠ t)
    (hua : G.Adj u.val a.val) (htz : G.Adj t.val z.val) : False := by
  have hus : u ≠ s := fun h => by rw [h] at hul; omega
  have hts : t ≠ s := fun h => by rw [h] at htl; omega
  have hne {v : (↑X : Type _)} (hv : (T.deleteEdges {s(s, r)}).Reachable r v) : s ≠ v :=
    fun h => not_reachable_across_tree_cut hT.2.1 hsr Reachable.rfl hv (h ▸ Reachable.rfl)
  have exchange {a z u t : (↑X : Type _)} (haz : T.Adj a z)
      (ha : (T.deleteEdges {s(s, r)}).Reachable r a)
      (hz : (T.deleteEdges {s(s, r)}).Reachable r z)
      (hprefix : (T.deleteEdges {s(a, z)}).Reachable r a)
      (hu : (T.deleteEdges {s(s, r)}).Reachable s u)
      (ht : (T.deleteEdges {s(s, r)}).Reachable s t)
      (hul : T.degree u = 1) (htl : T.degree t = 1) (hut : u ≠ t)
      (hus : u ≠ s) (hts : t ≠ s)
      (hua : G.Adj u.val a.val) (htz : G.Adj t.val z.val) : False := by
    have hstem : (T.deleteEdges {s(a, z)}).Adj s r := deleteEdges_adj.mpr
      ⟨hsr, fun he => (Sym2.eq_iff.mp he).elim (fun h => hne ha h.1) (fun h => hne hz h.1)⟩
    exact no_two_leaf_incidences_across_nested_cuts hk hT hdeg hmin haz hstem (Or.inl hs)
      htl hul hut.symm hts hus htz hua hprefix ha ht (Or.inl hu)
  rcases reaches_cut_endpoint hT.2.1 a z r with hp | hp
  · exact exchange haz ha hz hp hu ht hul htl hut hus hts hua htz
  · apply exchange haz.symm hz ha _ ht hu htl hul hut.symm hts hus htz hua
    simpa only [Sym2.eq_swap] using hp

-- At an occupied pair, each incidence set is a singleton with the same leaf.
private theorem off_path_adjacent_incidence_le_one [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {s r a z : (↑X : Type _)} (hsr : T.Adj s r) (hs : 3 ≤ T.degree s)
    (haz : T.Adj a z) (ha : (T.deleteEdges {s(s, r)}).Reachable r a)
    (hz : (T.deleteEdges {s(s, r)}).Reachable r z) (U : Finset (↑X : Type _))
    (hU : ∀ u ∈ U, T.degree u = 1 ∧ (T.deleteEdges {s(s, r)}).Reachable s u)
    (haOcc : (U.filter fun u => G.Adj u.val a.val).Nonempty)
    (hzOcc : (U.filter fun u => G.Adj u.val z.val).Nonempty) :
    #(U.filter fun u => G.Adj u.val a.val) ≤ 1 ∧
      #(U.filter fun u => G.Adj u.val z.val) ≤ 1 := by
  have same {u t : (↑X : Type _)} (hua : u ∈ U.filter fun u => G.Adj u.val a.val)
      (htz : t ∈ U.filter fun u => G.Adj u.val z.val) : u = t := by
    obtain ⟨hu, hua⟩ := Finset.mem_filter.mp hua
    obtain ⟨ht, htz⟩ := Finset.mem_filter.mp htz
    by_contra hne
    exact no_two_off_path_leaf_incidences hk hT hdeg hmin hsr hs haz ha hz
      (hU u hu).2 (hU t ht).2 (hU u hu).1 (hU t ht).1 hne hua htz
  obtain ⟨u, hu⟩ := haOcc
  obtain ⟨t, ht⟩ := hzOcc
  exact ⟨Finset.card_le_one.mpr (fun _ hv _ hw => (same hv ht).trans (same hw ht).symm),
    Finset.card_le_one.mpr (fun _ hv _ hw => (same hu hv).symm.trans (same hu hw))⟩

-- The descendant set of v consists of the vertices on its side of the parent edge.
private noncomputable def cutSubtree [Fintype V] (T : SimpleGraph V) (p v : V) : Finset V :=
  Finset.univ.filter fun w => (T.deleteEdges {s(p, v)}).Reachable v w

private theorem mem_cutSubtree [Fintype V] {T : SimpleGraph V} {p v w : V} :
    w ∈ cutSubtree T p v ↔ (T.deleteEdges {s(p, v)}).Reachable v w := by
  simp [cutSubtree]

private theorem cutSubtree_child_subset [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {p v c : V} (hvc : T.Adj v c) (hcp : c ≠ p) : cutSubtree T v c ⊆ cutSubtree T p v := by
  intro w hw
  have hsep := not_reachable_across_tree_cut hT hvc Reachable.rfl Reachable.rfl
  have hw' := reachable_delete_edge_of_not_reachable (z := p) (mem_cutSubtree.mp hw)
    (fun h => hsep h.symm)
  have hreach : (T.deleteEdges {s(p, v)}).Reachable c w := by
    rw [Sym2.eq_swap (a := v) (b := p)] at hw'
    exact hw'.mono (deleteEdges_mono (deleteEdges_le _))
  have he : (T.deleteEdges {s(p, v)}).Adj v c := deleteEdges_adj.mpr
    ⟨hvc, fun h => (Sym2.eq_iff.mp h).elim (fun h => hvc.ne h.2.symm) (fun h => hcp h.2)⟩
  exact mem_cutSubtree.mpr (he.reachable.trans hreach)

private theorem cutSubtree_sum [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {p v : V} (f : V → ℤ) :
    (∑ w ∈ cutSubtree T p v, f w) =
      f v + ∑ c ∈ (T.neighborFinset v).erase p, ∑ w ∈ cutSubtree T v c, f w := by
  let C := (T.neighborFinset v).erase p
  have hn {c : V} (hc : c ∈ C) : c ≠ p ∧ T.Adj v c := by simpa [C] using hc
  have hroot {c : V} (hc : c ∈ C) : v ∉ cutSubtree T v c := fun h =>
    not_reachable_across_tree_cut hT (hn hc).2 Reachable.rfl Reachable.rfl
      (mem_cutSubtree.mp h).symm
  have hdisj : Set.PairwiseDisjoint (↑C : Set V) (cutSubtree T v) := by
    intro c hc d hd hcd
    apply Finset.disjoint_left.mpr
    intro w hwc hwd
    have hw' := mem_cutSubtree.mp (cutSubtree_child_subset hT (hn hd).2 hcd.symm hwd)
    rw [Sym2.eq_swap (a := c) (b := v)] at hw'
    exact not_reachable_across_tree_cut hT (hn hc).2 hw' (mem_cutSubtree.mp hwc)
      Reachable.rfl
  have hpart : cutSubtree T p v = insert v (C.biUnion (cutSubtree T v)) := by
    ext w
    rw [Finset.mem_insert, Finset.mem_biUnion]
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · by_cases hwv : w = v
      · exact Or.inl hwv
      obtain ⟨q, hq⟩ := (mem_cutSubtree.mp hw).exists_isPath
      have hqn : ¬q.Nil := fun h => hwv h.eq.symm
      have he := deleteEdges_adj.mp (q.adj_snd hqn)
      have hcp : q.snd ≠ p := fun h => he.2 (by
        rw [h, Sym2.eq_swap (a := v) (b := p)]
        exact Set.mem_singleton _)
      let tail := q.tail.mapLe (deleteEdges_le {s(p, v)})
      have htrail := hq.isTrail.edges_nodup
      rw [← q.cons_tail_eq hqn, Walk.edges_cons, List.nodup_cons] at htrail
      exact Or.inr ⟨q.snd, by simp [C, hcp, he.1], mem_cutSubtree.mpr
        (reachable_deleteEdges_iff_exists_walk.mpr
          ⟨tail, by simpa only [tail, Walk.edges_mapLe_eq_edges] using htrail.1⟩)⟩
    · rcases hw with rfl | ⟨c, hc, hw⟩
      · exact mem_cutSubtree.mpr Reachable.rfl
      · exact cutSubtree_child_subset hT (hn hc).2 (hn hc).1 hw
  rw [hpart, Finset.sum_insert (fun h => by
    obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.mp h
    exact hroot hc hv), Finset.sum_biUnion hdisj]

private noncomputable def leafIncidence [Fintype V] (G : SimpleGraph V) {X : Finset V}
    (U : Finset (↑X : Type _)) (v : (↑X : Type _)) : ℕ :=
  #(U.filter fun u => G.Adj u.val v.val)

private noncomputable def subtreeScore [Fintype V] (G : SimpleGraph V) {X : Finset V}
    (T : SimpleGraph (↑X : Type _)) (U : Finset (↑X : Type _)) (p v : (↑X : Type _)) : ℤ :=
  ∑ w ∈ cutSubtree T p v, (1 - (leafIncidence G U w : ℤ))

-- The score of every descendant subtree, with the tight-edge premise at heavy vertices.
private theorem off_path_subtree_incidence_bounds [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {s r : (↑X : Type _)} (hsr : T.Adj s r) (hs : 3 ≤ T.degree s)
    (U : Finset (↑X : Type _)) (hUc : #U ≤ k)
    (hU : ∀ u ∈ U, T.degree u = 1 ∧ (T.deleteEdges {s(s, r)}).Reachable s u)
    (hno : ∀ u ∈ U, ∀ v, T.degree v = 1 → ¬ G.Adj u.val v.val)
    (htight : ∀ v ∈ cutSubtree T s r, 2 ≤ leafIncidence G U v → T.degree v < k →
      ∃ c, T.Adj v c ∧ T.degree v + T.degree c = k + 2) :
    let m := leafIncidence G U
    let S := subtreeScore G T U
    (1 ≤ S s r ∧ (3 ≤ T.degree r → (T.degree r : ℤ) ≤ S s r)) ∧
      ∀ p v, T.Adj p v → (p = s ∨ p ∈ cutSubtree T s r) →
        cutSubtree T p v ⊆ cutSubtree T s r →
        0 ≤ S p v ∧ (m v < 2 ∨ T.degree v < k → 1 ≤ S p v) ∧
          (m v = 0 → 3 ≤ T.degree v → (T.degree v : ℤ) ≤ S p v) := by
  intro m S
  let Q := cutSubtree T s r
  have incidence {v : (↑X : Type _)} (hv : 0 < m v) : ∃ u ∈ U, G.Adj u.val v.val := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hv
    exact ⟨u, Finset.mem_filter.mp hu⟩
  have outside {u : (↑X : Type _)} (hu : u ∈ U) : u ∉ Q := fun h =>
    not_reachable_across_tree_cut hT.2.1 hsr (hU u hu).2 (mem_cutSubtree.mp h) Reachable.rfl
  have parent_two {p v : (↑X : Type _)} (hpv : T.Adj p v) (hp : p = s ∨ p ∈ Q)
      (hsub : cutSubtree T p v ⊆ Q) (hm : 0 < m v) : T.degree p = 2 := by
    obtain ⟨u, hu, huv⟩ := incidence hm
    have hup : u ≠ p := by
      rcases hp with rfl | hp
      · intro h
        have hd := (hU u hu).1
        rw [h] at hd
        omega
      · exact fun h => outside hu (h.symm ▸ hp)
    exact degree_eq_two_of_leaf_adj_to_child (by omega) hT hdeg hmin hpv hup
      (hU u hu).1 huv (fun h => outside hu (hsub (mem_cutSubtree.mpr h)))
  have bounds (n : ℕ) (p v : (↑X : Type _)) (hpv : T.Adj p v) (hp : p = s ∨ p ∈ Q)
      (hsub : cutSubtree T p v ⊆ Q) (hn : #(cutSubtree T p v) = n) :
      0 ≤ S p v ∧ (m v < 2 ∨ T.degree v < k → 1 ≤ S p v) ∧
        (m v = 0 → 3 ≤ T.degree v → (T.degree v : ℤ) ≤ S p v) := by
    induction n using Nat.strong_induction_on generalizing p v with
    | h n ih =>
      let C := (T.neighborFinset v).erase p
      have hvc {c : (↑X : Type _)} (hc : c ∈ C) : c ≠ p ∧ T.Adj v c := by
        simpa [C] using hc
      have hvQ : v ∈ Q := hsub (mem_cutSubtree.mpr Reachable.rfl)
      have child_sub {c : (↑X : Type _)} (hc : c ∈ C) :
          cutSubtree T v c ⊆ cutSubtree T p v :=
        cutSubtree_child_subset hT.2.1 (hvc hc).2 (hvc hc).1
      have child_bounds {c : (↑X : Type _)} (hc : c ∈ C) := by
        have hlt : #(cutSubtree T v c) < n := by
          rw [← hn]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨child_sub hc, ?_⟩
          intro he
          have hv : v ∈ cutSubtree T v c := he ▸ mem_cutSubtree.mpr Reachable.rfl
          exact not_reachable_across_tree_cut hT.2.1 (hvc hc).2 Reachable.rfl Reachable.rfl
            (mem_cutSubtree.mp hv).symm
        exact ih _ hlt v c (hvc hc).2 (Or.inr hvQ) ((child_sub hc).trans hsub) rfl
      have child_empty (hbranch : 3 ≤ T.degree v) {c : (↑X : Type _)} (hc : c ∈ C) :
          m c = 0 := by
        by_contra! h
        have := parent_two (hvc hc).2 (Or.inr hvQ) ((child_sub hc).trans hsub) (by omega)
        omega
      have adjacent_light (hm : 0 < m v) {c : (↑X : Type _)} (hc : c ∈ C)
          (hmc : 0 < m c) : m v ≤ 1 ∧ m c ≤ 1 :=
        off_path_adjacent_incidence_le_one (by omega) hT hdeg hmin hsr hs (hvc hc).2
          (mem_cutSubtree.mp hvQ)
          (mem_cutSubtree.mp (hsub (child_sub hc (mem_cutSubtree.mpr Reachable.rfl))))
          U hU (Finset.card_pos.mp hm) (Finset.card_pos.mp hmc)
      have child_light (hm : 0 < m v) {c : (↑X : Type _)} (hc : c ∈ C) : m c < 2 := by
        by_cases hmc : 0 < m c
        · exact Nat.lt_succ_of_le (adjacent_light hm hc hmc).2
        · omega
      have hscore : S p v = 1 - (m v : ℤ) + ∑ c ∈ C, S v c := by
        simpa only [S, C, m, subtreeScore] using
          cutSubtree_sum hT.2.1 (p := p) (v := v) (fun w => 1 - (leafIncidence G U w : ℤ))
      have hcard : #C = T.degree v - 1 := by
        dsimp [C]
        rw [Finset.card_erase_of_mem ((T.mem_neighborFinset v p).mpr hpv.symm),
          card_neighborFinset_eq_degree]
      have sum_ones {D : Finset (↑X : Type _)} (h : ∀ c ∈ D, 1 ≤ S v c) :
          (#D : ℤ) ≤ ∑ c ∈ D, S v c := by
        simpa using Finset.sum_le_sum h
      have hmCap : m v ≤ k := (Finset.card_filter_le _ _).trans hUc
      have hpos : 0 < T.degree v := (T.degree_pos_iff_exists_adj v).mpr ⟨p, hpv.symm⟩
      by_cases hm : m v = 0
      · have hsum : 0 ≤ ∑ c ∈ C, S v c := Finset.sum_nonneg fun c hc => (child_bounds hc).1
        refine ⟨by omega, fun _ => by omega, fun _ hbranch => ?_⟩
        have hsum := sum_ones (D := C) fun c hc =>
          (child_bounds hc).2.1 (Or.inl (by rw [child_empty hbranch hc]; decide))
        omega
      have hmPos : 0 < m v := by omega
      obtain ⟨u, hu, huv⟩ := incidence hmPos
      have hvDeg : 2 ≤ T.degree v := by
        have hne : T.degree v ≠ 1 := fun h => hno u hu v h huv
        omega
      by_cases hmOne : m v = 1
      · have hsum := sum_ones (D := C) fun c hc =>
          (child_bounds hc).2.1 (Or.inl (child_light hmPos hc))
        exact ⟨by omega, fun _ => by omega, fun h => (hm h).elim⟩
      by_cases hvMax : T.degree v = k
      · have hbranch : 3 ≤ T.degree v := by omega
        have hsum := sum_ones (D := C) fun c hc =>
          (child_bounds hc).2.1 (Or.inl (by rw [child_empty hbranch hc]; decide))
        exact ⟨by omega, fun h => by omega, fun h => (hm h).elim⟩
      have hmHeavy : 2 ≤ m v := by omega
      obtain ⟨c, he, htc⟩ := htight v hvQ hmHeavy (lt_of_le_of_ne (hdeg v) hvMax)
      have hpTwo := parent_two hpv hp hsub hmPos
      have hcDeg : 3 ≤ T.degree c := by have := hdeg v; omega
      have hcp : c ≠ p := fun h => by rw [h] at hcDeg; omega
      have hc : c ∈ C := Finset.mem_erase.mpr ⟨hcp, (T.mem_neighborFinset v c).mpr he⟩
      have hmc : m c = 0 := by
        by_contra! h
        have := (adjacent_light hmPos hc (by omega)).1
        omega
      have hcScore := (child_bounds hc).2.2 hmc hcDeg
      have hsum := sum_ones (D := C.erase c) fun b hb =>
        (child_bounds (Finset.mem_of_mem_erase hb)).2.1
          (Or.inl (child_light hmPos (Finset.mem_of_mem_erase hb)))
      rw [Finset.card_erase_of_mem hc] at hsum
      have hsplit := Finset.sum_erase_add C (S v) hc
      exact ⟨by omega, fun _ => by omega, fun h => (hm h).elim⟩
  have all p v hpv hp hsub := bounds #(cutSubtree T p v) p v hpv hp hsub rfl
  have hrZero : m r = 0 := by
    by_contra! h
    have := parent_two hsr (Or.inl rfl) (Finset.Subset.refl _) (by omega)
    omega
  have hr := all s r hsr (Or.inl rfl) (Finset.Subset.refl _)
  exact ⟨⟨hr.2.1 (Or.inl (by omega)), hr.2.2 hrZero⟩, all⟩

-- A heavy vertex sees an external branch leaf, so the boundary criteria supply its tight edge.
private theorem branch_off_path_incidence_bounds [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    (u : BranchIndex T x y → (↑X : Type _))
    (hu : ∀ i, u i ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i) ∧
      T.degree (u i) = 1)
    (hindep : G.IsIndepSet (((leaves T).image Subtype.val : Finset V) : Set V))
    {j : BranchIndex T x y} {s r : (↑X : Type _)} (hsr : T.Adj s r) (hs : 3 ≤ T.degree s)
    (hQ : cutSubtree T s r ⊆ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (hoff : ∀ i, u i ∉ cutSubtree T s r)
    (hxside : ∀ {i : BranchIndex T x y}, i ≠ j → branchHead i = x → branchHead j = x →
      ∀ v ∈ cutSubtree T s r, G.Adj (u i).val v.val →
        ∃ c, T.Adj v c ∧ T.degree v + T.degree c = k + 2) :
    let U := Finset.univ.image u
    1 ≤ subtreeScore G T U s r ∧
      (3 ≤ T.degree r → (T.degree r : ℤ) ≤ subtreeScore G T U s r) := by
  intro U
  have hk' : 2 ≤ k := by omega
  have hUc : #U ≤ k := by
    calc
      #U ≤ #(Finset.univ : Finset (BranchIndex T x y)) := Finset.card_image_le
      _ = k := (Finset.card_univ).trans (card_branchIndex_of_tight hxy htight)
  have hU {a : (↑X : Type _)} (ha : a ∈ U) :
      T.degree a = 1 ∧ (T.deleteEdges {s(s, r)}).Reachable s a := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨(hu i).2, ?_⟩
    rcases reaches_cut_endpoint hT.2.1 s r (u i) with h | h
    · exact h.symm
    · exact (hoff i (mem_cutSubtree.mpr h.symm)).elim
  have hno (a : (↑X : Type _)) (ha : a ∈ U) (v : (↑X : Type _)) (hv : T.degree v = 1) :
      ¬ G.Adj a.val v.val := by
    intro he
    exact hindep (Finset.mem_image.mpr ⟨a, by simp [(hU ha).1], rfl⟩)
      (Finset.mem_image.mpr ⟨v, by simp [hv], rfl⟩) he.ne he
  have hexternal {v : (↑X : Type _)} (hm : 2 ≤ leafIncidence G U v) :
      ∃ i, i ≠ j ∧ G.Adj (u i).val v.val := by
    by_contra h
    have hsingle : leafIncidence G U v ≤ 1 := by
      apply Finset.card_le_one.mpr
      have heq {a : (↑X : Type _)} (ha : a ∈ U.filter fun b => G.Adj b.val v.val) :
          a = u j := by
        obtain ⟨ha, hev⟩ := Finset.mem_filter.mp ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        have hij : i = j := Classical.not_not.mp (fun hn => h ⟨i, hn, hev⟩)
        rw [hij]
      exact fun _ ha _ hb => (heq ha).trans (heq hb).symm
    omega
  refine (off_path_subtree_incidence_bounds hk hT hdeg hmin hsr hs U hUc
    (fun _ => hU) hno ?_).1
  intro v hv hm _
  obtain ⟨i, hij, hiv⟩ := hexternal hm
  rcases branchHead_eq_or j with hj | hj
  · rcases branchHead_eq_or i with hi | hi
    · exact hxside hij hi hj v hv hiv
    · exact boundary_incidence_x_branch hk' hT hdeg hmax hw hyw hxy htight hi hj
        (hu i).2 (hu i).1 (hQ hv) hiv
  · exact (boundary_incidence_y_branch hk' hT hdeg hmax hw hyw hxy htight hij hj
      (hu i).2 (hu i).1 (hQ hv) hiv).2

private noncomputable def tightNeighbors [Fintype V] (T : SimpleGraph V) (k : ℕ) (y : V) :
    Finset V :=
  (T.neighborFinset y).filter fun x => T.degree x + T.degree y = k + 2

-- Cutting the source stem makes the leaf chord cross the cut. The only possible
-- new leaf is the source root, and the only changed degree among y's neighbors is x's.
private theorem x_side_leaf_swap [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    {x y : (↑X : Type _)} (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    {i j : BranchIndex T x y} (hij : i ≠ j) (hi : branchHead i = x) (hj : branchHead j = x)
    {a z : (↑X : Type _)} (ha : T.degree a = 1) (hz : 2 ≤ T.degree z)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (haz : G.Adj a.val z.val)
    (hslack : ∀ v, T.Adj z v → T.degree z + T.degree v < k + 2) :
    let R := T.deleteEdges {s(x, (branchRoot i).val)} ⊔ edge a z
    IsBoundedTreeOn G k X R ∧ #(leaves R) ≤ #(leaves T) ∧
      #(tightNeighbors R k y) < #(tightNeighbors T k y) := by
  intro R
  let c := (branchRoot i).val
  let d := (branchRoot j).val
  let D := T.deleteEdges {s(x, c)}
  have y_out (b : BranchIndex T x y) :
      y ∉ branchVertices (branchComponentEquiv hT.2.1 hxy b) :=
    fun h => (mem_branchVertices.mp h).choose.2 rfl
  have distinct_branch {v : (↑X : Type _)}
      (hv : v ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j)) :
      v ∉ branchVertices (branchComponentEquiv hT.2.1 hxy i) := by
    obtain ⟨hv', _⟩ := mem_branchVertices.mp hv
    obtain ⟨b, _, hb⟩ := existsUnique_branch_of_ne hT.2.1 hxy hv'.1 hv'.2
    exact fun hv' => hij ((hb i hv').trans (hb j hv).symm)
  have hc_mem : c ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i) :=
    mem_branchVertices.mpr ⟨(branchRoot i).property, rfl⟩
  have hd_mem : d ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j) :=
    mem_branchVertices.mpr ⟨(branchRoot j).property, rfl⟩
  have hcd : c ≠ d := fun h => distinct_branch hd_mem (h ▸ hc_mem)
  have hxc : T.Adj x c := hi ▸ branchHead_adj_root i
  have hxd : T.Adj x d := hj ▸ branchHead_adj_root j
  have hcy : c ≠ y := (branchRoot i).property.2
  have hdy : d ≠ y := (branchRoot j).property.2
  have hx : 3 ≤ T.degree x := by
    have hsub : {c, d, y} ⊆ T.neighborFinset x := by
      simp [Finset.insert_subset_iff, hxc, hxd, hxy]
    simpa [hcd, hcy, hdy] using Finset.card_le_card hsub
  obtain ⟨ha', _⟩ := mem_branchVertices.mp hai
  obtain ⟨hz', _⟩ := mem_branchVertices.mp hzj
  have hzc : z ≠ c := fun h => distinct_branch hzj (h.symm ▸ hc_mem)
  have haz' : a ≠ z := fun h => haz.ne (congrArg Subtype.val h)
  have hsep : ¬ D.Reachable a z := by
    have h := not_reachable_across_branch_stem hT.2.1 hxy i hai (distinct_branch hzj)
    rwa [hi] at h
  have hd (v : (↑X : Type _)) :
      R.degree v + (if v = x ∨ v = c then 1 else 0) =
        T.degree v + (if v = a ∨ v = z then 1 else 0) := by
    change (D ⊔ edge a z).degree v + _ = _
    rw [degree_sup_edge D haz' (fun h => hsep h.reachable), Nat.add_right_comm]
    have hcut := degree_delete_edge T hxc v
    change D.degree v + _ = _ at hcut
    by_cases h : v = x ∨ v = c <;> simp only [h, ite_true, ite_false, Nat.add_zero] at hcut ⊢ <;>
      rw [hcut] <;> split_ifs <;> rfl
  have hdx : R.degree x + 1 = T.degree x := by
    simpa [ha'.1.symm, hz'.1.symm] using hd x
  have hdz : R.degree z = T.degree z + 1 := by
    simpa [hz'.1, hzc] using hd z
  have hda : R.degree a + (if a = c then 1 else 0) = 2 := by
    simpa [ha'.1, ha] using hd a
  have hstable {v : (↑X : Type _)} (hva : v ≠ a) (hvz : v ≠ z) :
      R.degree v ≤ T.degree v := by
    have h := hd v
    simp [hva, hvz] at h
    omega
  have ha_cap : R.degree a ≤ 2 := by omega
  have hz_cap : R.degree z ≤ k := by
    have := degree_lt_of_slack_at_tight_edge hT.2.1 hdeg hxy htight hslack
    omega
  have hcap (v : (↑X : Type _)) : R.degree v ≤ k := by
    by_cases hva : v = a
    · exact hva ▸ ha_cap.trans hk
    by_cases hvz : v = z
    · exact hvz ▸ hz_cap
    exact (hstable hva hvz).trans (hdeg v)
  have htarget {v : (↑X : Type _)} (hva : v ≠ a) (hzv : T.Adj z v) :
      R.degree z + R.degree v ≤ k + 2 := by
    have := hstable hva hzv.ne.symm
    have := hslack v hzv
    omega
  have hbound : AdjacentDegreeBound k R := by
    intro u v huv
    rcases huv with hold | hadd
    · have huv := (deleteEdges_adj.mp hold).1
      by_cases hua : u = a
      · subst u
        have := hcap v
        omega
      by_cases hva : v = a
      · subst v
        have := hcap u
        omega
      by_cases huz : u = z
      · subst u
        exact htarget hva huv
      by_cases hvz : v = z
      · subst v
        simpa [Nat.add_comm] using htarget hua huv.symm
      exact (Nat.add_le_add (hstable hua huz) (hstable hva hvz)).trans (hT.2.2 huv)
    · rcases ((edge_adj ..).mp hadd).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  refine ⟨⟨sup_le ((deleteEdges_le _).trans hT.1) ((edge_le_iff
    (G := G.induce (X : Set V))).mpr (Or.inr haz)), isTree_swap_across_cut hT.2.1 hsep,
    hbound⟩, ?_, ?_⟩
  · have oldLeaf {v : (↑X : Type _)} (hv : v ∈ leaves R) (hvc : v ≠ c) :
        v ∈ (leaves T).erase a := by
      have hvR := (Finset.mem_filter.mp hv).2
      have hvx : v ≠ x := fun h => by
        rw [h] at hvR
        omega
      have hvz : v ≠ z := fun h => by
        rw [h] at hvR
        omega
      have hva : v ≠ a := fun h => by
        have hne : a ≠ c := h ▸ hvc
        rw [h] at hvR
        simp [hne, hvR] at hda
      have hvT : T.degree v = 1 := by simpa [hvx, hvc, hva, hvz, hvR] using (hd v).symm
      simp [hva, hvT]
    have haT : a ∈ leaves T := by simp [ha]
    by_cases hac : a = c
    · apply Finset.card_le_card
      intro v hv
      by_cases hvc : v = c
      · exact (hvc.trans hac.symm) ▸ haT
      · exact (Finset.mem_erase.mp (oldLeaf hv hvc)).2
    · have hsub : leaves R ⊆ insert c ((leaves T).erase a) := by
        intro v hv
        by_cases hvc : v = c
        · exact Finset.mem_insert.mpr (Or.inl hvc)
        exact Finset.mem_insert.mpr (Or.inr (oldLeaf hv hvc))
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [Finset.card_erase_of_mem haT] at hc
      have hpos := Finset.card_pos.mpr ⟨a, haT⟩
      omega
  · have hya : ¬ T.Adj y a := fun h =>
      hxy.ne (((branch_crossing_iff hT.2.1 hxy i hai (y_out i)).mp h).1.trans hi).symm
    have hyz : ¬ T.Adj y z := fun h =>
      hxy.ne (((branch_crossing_iff hT.2.1 hxy j hzj (y_out j)).mp h).1.trans hj).symm
    have hy_adj (v : (↑X : Type _)) : R.Adj y v ↔ T.Adj y v := by
      change (D.Adj y v ∨ (edge a z).Adj y v) ↔ T.Adj y v
      simp [D, edge_adj, deleteEdges_adj, hxy.ne.symm, hcy.symm,
        ha'.2.symm, hz'.2.symm]
    have hdy' : R.degree y = T.degree y := by
      simpa [hxy.ne.symm, hcy.symm, ha'.2.symm, hz'.2.symm] using hd y
    have hdc : ¬ T.Adj y c := fun h =>
      hxy.ne (((branch_crossing_iff hT.2.1 hxy i hc_mem (y_out i)).mp h).1.trans hi).symm
    have hsub : tightNeighbors R k y ⊆ (tightNeighbors T k y).erase x := by
      intro v hv
      have hv' : R.Adj y v ∧ R.degree v + R.degree y = k + 2 := by
        simpa [tightNeighbors] using hv
      have hvT := (hy_adj v).mp hv'.1
      have hvx : v ≠ x := fun h => by
        have he := hv'.2
        rw [h, hdy'] at he
        omega
      have hvc : v ≠ c := fun h => hdc (h ▸ hvT)
      have hva : v ≠ a := fun h => hya (h ▸ hvT)
      have hvz : v ≠ z := fun h => hyz (h ▸ hvT)
      have hsame : R.degree v = T.degree v := by simpa [hvx, hvc, hva, hvz] using hd v
      exact Finset.mem_erase.mpr ⟨hvx, by
        simpa [tightNeighbors, hvT] using (hsame ▸ hdy' ▸ hv'.2)⟩
    have hxt : x ∈ tightNeighbors T k y := by simp [tightNeighbors, hxy.symm, htight]
    exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hxt)

-- The carrier and its ambient boundary edge are fixed during this minimization.
private theorem exists_boundary_tree_with_x_side_incidence [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    (hdeg : ∀ R, IsBoundedTreeOn G k X R → #(leaves R) = #(leaves T) → ∀ v, R.degree v ≤ k)
    {w : V} (hw : w ∉ X) {y : (↑X : Type _)} (hyw : G.Adj y.val w) :
    ∃ (R : SimpleGraph (↑X : Type _)) (hR : IsBoundedTreeOn G k X R),
      #(leaves R) = #(leaves T) ∧
      G.IsIndepSet (((leaves R).image Subtype.val : Finset V) : Set V) ∧
      ∀ {x : (↑X : Type _)} (hxy : R.Adj x y), R.degree x + R.degree y = k + 2 →
        ∀ {i j : BranchIndex R x y}, i ≠ j → branchHead i = x → branchHead j = x →
          ∀ {a z : (↑X : Type _)}, R.degree a = 1 →
            a ∈ branchVertices (branchComponentEquiv hR.2.1 hxy i) →
            z ∈ branchVertices (branchComponentEquiv hR.2.1 hxy j) →
            G.Adj a.val z.val → ∃ v, R.Adj z v ∧ R.degree z + R.degree v = k + 2 := by
  let P (n : ℕ) := ∃ R, IsBoundedTreeOn G k X R ∧ #(leaves R) = #(leaves T) ∧
    #(tightNeighbors R k y) = n
  have hp : ∃ n, P n := ⟨_, T, hT, rfl, rfl⟩
  obtain ⟨R, hR, hRl, hRn⟩ := Nat.find_spec hp
  have hcap := hdeg R hR hRl
  obtain ⟨b, hyb, hb⟩ := (old_neighbors_of_maximal_tree hR hcap hmax hw).2.1 y hyw.symm
  have hy : 2 ≤ R.degree y := by
    have := hcap b
    omega
  have hminR (S : SimpleGraph (↑X : Type _)) (hS : IsBoundedTreeOn G k X S) :
      #(leaves R) ≤ #(leaves S) := hRl ▸ hmin S hS
  have hnoChord {a z : (↑X : Type _)} (ha : R.degree a = 1) (hz : R.degree z = 1) :
      ¬ G.Adj a.val z.val :=
    no_leaf_chord_of_extremal_tree hk hR hcap hmax hminR hw hyw hyb hy ha hz
  refine ⟨R, hR, hRl, ?_, ?_⟩
  · intro a ha z hz _
    obtain ⟨a, haR, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp hz
    exact hnoChord (Finset.mem_filter.mp haR).2 (Finset.mem_filter.mp hzR).2
  · intro x hxy htight i j hij hi hj a z ha hai hzj haz
    obtain ⟨hz', _⟩ := mem_branchVertices.mp hzj
    have hz : 2 ≤ R.degree z := by
      have := (hR.2.1.connected z x).degree_pos_left hz'.1
      have hne : R.degree z ≠ 1 := fun h => hnoChord ha h haz
      omega
    by_contra! hn
    have hslack (v : (↑X : Type _)) (hzv : R.Adj z v) : R.degree z + R.degree v < k + 2 :=
      lt_of_le_of_ne (hR.2.2 hzv) (hn v hzv)
    let S := R.deleteEdges {s(x, (branchRoot i).val)} ⊔ edge a z
    obtain ⟨hS, hSl, hSn⟩ :=
      x_side_leaf_swap hk hR hcap hxy htight hij hi hj ha hz hai hzj haz hslack
    have hSl' : #(leaves S) = #(leaves T) := (le_antisymm hSl (hminR S hS)).trans hRl
    have hSn' := Nat.find_min' hp ⟨S, hS, hSl', rfl⟩
    exact (not_lt_of_ge hSn') (hSn.trans_eq hRn)

end BranchDecomposition

-- Count the same incidences by their endpoints in X, as required for the branch estimates.
private theorem leaf_degree_sum_eq_incidence_count [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ a, T.degree a ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {U : Finset V} (hu : ∀ u ∈ U, ∃ a : (↑X : Type _), a.val = u ∧ T.degree a = 1) :
    (∑ u ∈ U, G.degree u) = ∑ z ∈ X, #(U.filter fun u => G.Adj z u) := by
  calc
    (∑ u ∈ U, G.degree u) = ∑ u ∈ U, #(X.filter fun z => G.Adj u z) := by
      apply Finset.sum_congr rfl
      intro u huU
      obtain ⟨a, rfl, ha⟩ := hu u huU
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext z
      simp only [Finset.mem_filter, mem_neighborFinset]
      exact ⟨fun haz => ⟨leaves_confined_of_maximal_tree hT hdeg hmax ha haz, haz⟩, And.right⟩
    _ = ∑ u ∈ U, ∑ z ∈ X, if G.Adj u z then 1 else 0 := by simp [Finset.sum_boole]
    _ = ∑ z ∈ X, ∑ u ∈ U, if G.Adj u z then 1 else 0 := Finset.sum_comm
    _ = _ := by simp [Finset.sum_boole, adj_comm]

private theorem sharp_witness_of_leaf_incidence [Fintype V] {G : SimpleGraph V} {k : ℕ} {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hG : G.Connected) (hT : IsBoundedTreeOn G k X T)
    (hX : #X < Fintype.card V) (hdeg : ∀ a, T.degree a ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (U : Finset V) (hU : G.IsIndepSet (U : Set V))
    (hUc : #U = k) (hu : ∀ u ∈ U, ∃ a : (↑X : Type _), a.val = u ∧ T.degree a = 1)
    (hIncidence : ∑ z ∈ X, #(U.filter fun u => G.Adj z u) ≤ #X - 1) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ #I = k + 1 ∧
      k * (∑ v ∈ I, G.degree v) ≤ (k + 1) * (Fintype.card V - 2) := by
  obtain ⟨w, _, _, hw, _, _, _, hp⟩ := boundary_of_maximal_tree hG hT hX hdeg hmax
  have hS := (old_neighbors_of_maximal_tree hT hdeg hmax hw).1
  have hsum := (leaf_degree_sum_eq_incidence_count hT hdeg hmax hu).trans_le hIncidence
  have hwU : w ∉ U := fun h => by
    obtain ⟨a, rfl, _⟩ := hu w h
    exact hw a.property
  have hno {a : V} (ha : a ∈ U) : ¬G.Adj w a := by
    obtain ⟨a, rfl, hleaf⟩ := hu a ha
    exact fun h => hw (leaves_confined_of_maximal_tree hT hdeg hmax hleaf h.symm)
  have hsize := Finset.card_le_univ (insert w X)
  rw [Finset.card_insert_of_notMem hw] at hsize
  let S := X.filter fun a => G.Adj w a
  have hdegw : G.degree w ≤ #S + (Fintype.card V - #X - 1) := by
    have he : G.neighborFinset w ⊆ S ∪ (insert w X)ᶜ := by
      intro v hv
      have hv' := (G.mem_neighborFinset w v).mp hv
      by_cases hvX : v ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvX, hv'⟩)
      · exact Finset.mem_union_right _ (by simp [hvX, hv'.ne.symm])
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_compl, Finset.card_insert_of_notMem hw]
    omega
  refine ⟨insert w U, ?_, by rw [Finset.card_insert_of_notMem hwU, hUc], ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · exact hno (hb.resolve_left hab.symm)
    · rcases hb with rfl | hb
      · exact fun h => hno ha h.symm
      · exact hU ha hb hab
  · rw [Finset.sum_insert hwU, Nat.add_mul]
    have hsum' : G.degree w + ∑ v ∈ U, G.degree v ≤ (Fintype.card V - 2) + #S := by omega
    calc
      _ ≤ k * ((Fintype.card V - 2) + #S) := Nat.mul_le_mul_left k hsum'
      _ = k * (Fintype.card V - 2) + k * #S := Nat.mul_add ..
      _ ≤ k * (Fintype.card V - 2) + (Fintype.card V - 2) :=
        Nat.add_le_add_left (hS.trans (by omega)) _
      _ = _ := by omega

/-- A counterexample to the integer degree-sum bound requires `3 ≤ k` and has a maximum-order,
minimum-leaf proper tree of maximum degree at most `k`. Its leaves are independent
in the ambient graph, and no `k` of them have ambient degree sum at most its order minus one. -/
theorem extremal_tree_of_no_sharp_witness [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hG : G.Connected)
    (hno : ¬ ∃ T ≤ G, T.IsTree ∧ AdjacentDegreeBound k T)
    (hI : ¬ ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ #I = k + 1 ∧
      k * (∑ v ∈ I, G.degree v) ≤ (k + 1) * (Fintype.card V - 2)) :
    3 ≤ k ∧ ∃ (X : Finset V) (T : SimpleGraph (↑X : Type _)), IsBoundedTreeOn G k X T ∧
      #X < Fintype.card V ∧ (∀ a, T.degree a ≤ k) ∧
      (∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X) ∧
      (∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R →
        #Y = #X → #(leaves T) ≤ #(leaves R)) ∧
      G.IsIndepSet (((leaves T).image Subtype.val : Finset V) : Set V) ∧
      ¬ ∃ U : Finset V, #U = k ∧
        (∀ u ∈ U, ∃ a : (↑X : Type _), a.val = u ∧ T.degree a = 1) ∧
        ∑ v ∈ U, G.degree v ≤ #X - 1 := by
  have := hG.nonempty
  obtain ⟨X, T₀, ht₀, hmax, hmin₀⟩ := exists_extremal_tree G k
  have hX : #X < Fintype.card V := by
    by_contra! h
    have hXu : X = Finset.univ := Finset.eq_univ_of_card X (le_antisymm (Finset.card_le_univ _) h)
    let e : (↑X : Type _) ≃ V := Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun v => ⟨⟨v, by simp [hXu]⟩, rfl⟩⟩
    let R := T₀.map e.toEmbedding
    refine hno ⟨R, (map_le_iff_le_comap (f := e.toEmbedding)).mpr (fun _ _ hab => ht₀.1 hab),
      (Iso.map e T₀).isTree_iff.mp ht₀.2.1, ?_⟩
    intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    have hd (x : (↑X : Type _)) : R.degree (e x) = T₀.degree x := by
      simpa only [← ncard_neighborSet, R, Equiv.coe_toEmbedding] using
        T₀.degree_map_apply e.toEmbedding x
    rw [hd, hd]
    exact ht₀.2.2 (map_adj_apply.mp hab)
  have hcap (R : SimpleGraph (↑X : Type _)) (hR : IsBoundedTreeOn G k X R)
      (hRl : #(leaves R) = #(leaves T₀)) (a : (↑X : Type _)) : R.degree a ≤ k := by
    by_contra! hd
    obtain ⟨rfl, hc⟩ := eq_starGraph_of_large_degree hk hR.2.1 hR.2.2 hd
    have hcard : #X = k + 2 := by
      have hdc : (starGraph a).degree a = #X - 1 := by
        simpa only [← ncard_neighborSet, Fintype.card_coe] using degree_starGraph_center (r := a)
      omega
    exact hI (extremal_star_witness hk hX a hcard hR.1
      (fun Y S hS hY => hRl ▸ hmin₀ Y S hS hY))
  obtain ⟨w, y, _, hw, hyw, _, _, hcard⟩ :=
    boundary_of_maximal_tree hG ht₀ hX (hcap T₀ ht₀ rfl) hmax
  obtain ⟨T, ht, hTl, hIndep, _⟩ :=
    exists_boundary_tree_with_x_side_incidence hk ht₀ hmax
      (fun R hR => hmin₀ X R hR rfl) hcap hw hyw
  have hdeg := hcap T ht hTl
  have hmin (Y : Finset V) (R : SimpleGraph (↑Y : Type _)) (hR : IsBoundedTreeOn G k Y R)
      (hY : #Y = #X) : #(leaves T) ≤ #(leaves R) := hTl ▸ hmin₀ Y R hR hY
  have hleafWitness (U : Finset V) (hUc : #U = k)
      (hleaf : ∀ u ∈ U, ∃ a : (↑X : Type _), a.val = u ∧ T.degree a = 1)
      (hsum : ∑ v ∈ U, G.degree v ≤ #X - 1) : False := by
    have hU : G.IsIndepSet (U : Set V) := by
      apply hIndep.mono
      intro u hu
      obtain ⟨a, rfl, ha⟩ := hleaf u hu
      exact Finset.mem_image.mpr ⟨a, by simp [ha], rfl⟩
    rw [leaf_degree_sum_eq_incidence_count ht hdeg hmax hleaf] at hsum
    exact hI (sharp_witness_of_leaf_incidence hG ht hX hdeg hmax U hU hUc hleaf hsum)
  by_cases hk2 : k = 2
  · subst k
    obtain ⟨a, b, hab, ha, hb, _, hsum⟩ :=
      extremal_path_endpoints ht hdeg hmax hw hyw hcard
    have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    exfalso
    apply hleafWitness {a.val, b.val}
    · simp [hab']
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨a, rfl, ha⟩
      · exact ⟨b, rfl, hb⟩
    · simpa [Finset.sum_insert, hab'] using hsum
  refine ⟨by omega, X, T, ht, hX, hdeg, hmax, hmin, hIndep, ?_⟩
  rintro ⟨U, hUc, hleaf, hsum⟩
  exact hleafWitness U hUc hleaf hsum

end D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
