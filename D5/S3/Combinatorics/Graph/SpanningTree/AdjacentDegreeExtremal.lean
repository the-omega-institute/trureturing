/- GID: D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Star]
   utility: none
   digest: Extremal partial trees in the adjacent-degree spanning-tree problem. -/

import D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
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

private theorem leaf_chord_path_spans [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R : SimpleGraph (↑X : Type _), IsBoundedTreeOn G k X R →
      #(leaves T) ≤ #(leaves R))
    {a b : (↑X : Type _)} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hab : G.Adj a.val b.val) {p : T.Walk a b} (hp : p.IsPath) :
    (∀ v, v ∈ p.support) ∧ ∀ v, T.degree v ≤ 2 := by
  have hne : a ≠ b := fun h => hab.ne (congrArg Subtype.val h)
  have hnil : ¬p.Nil := fun h => hne h.eq
  have hpathDegree {v : (↑X : Type _)} (hv : v ∈ p.support) : T.degree v ≤ 2 := by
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
  have hclosed {v z : (↑X : Type _)} (hv : v ∈ p.support) (hvz : T.Adj v z) :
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
    have hthree : #({q.penultimate, r.snd, z} : Finset (↑X : Type _)) = 3 := by
      rw [Finset.card_insert_of_notMem (by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using (not_or.mpr ⟨hdistinct, hqz⟩)),
        Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hrz),
        Finset.card_singleton]
    have hsub : ({q.penultimate, r.snd, z} : Finset (↑X : Type _)) ⊆ T.neighborFinset v := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_neighborFinset]
      exact ⟨hqp.symm, hrs, hvz⟩
    have hcard := Finset.card_le_card hsub
    rw [hthree, card_neighborFinset_eq_degree] at hcard
    have hle := hpathDegree hv
    omega
  have hspan (v : (↑X : Type _)) : v ∈ p.support := by
    by_contra hv
    obtain ⟨q⟩ := hT.2.1.connected.preconnected a v
    obtain ⟨d, _, hd, hdOut⟩ := q.exists_boundary_dart {v | v ∈ p.support} p.start_mem_support hv
    exact hdOut (hclosed hd d.adj)
  exact ⟨hspan, fun v => hpathDegree (hspan v)⟩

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

/-- A counterexample to the integer degree-sum bound has a maximum-order,
minimum-leaf proper tree of maximum degree at most `k`. Such a tree
cannot have `k` independent leaves of ambient degree sum at most its order minus one. -/
theorem extremal_tree_of_no_sharp_witness [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hG : G.Connected)
    (hno : ¬ ∃ T ≤ G, T.IsTree ∧ AdjacentDegreeBound k T)
    (hI : ¬ ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ #I = k + 1 ∧
      k * (∑ v ∈ I, G.degree v) ≤ (k + 1) * (Fintype.card V - 2)) :
    ∃ (X : Finset V) (T : SimpleGraph (↑X : Type _)), IsBoundedTreeOn G k X T ∧
      #X < Fintype.card V ∧ (∀ a, T.degree a ≤ k) ∧
      (∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X) ∧
      (∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R →
        #Y = #X → #(leaves T) ≤ #(leaves R)) ∧
      ¬ ∃ U : Finset V, G.IsIndepSet (U : Set V) ∧ #U = k ∧
        (∀ u ∈ U, ∃ a : (↑X : Type _), a.val = u ∧ T.degree a = 1) ∧
        ∑ v ∈ U, G.degree v ≤ #X - 1 := by
  have := hG.nonempty
  obtain ⟨X, T, ht, hmax, hmin⟩ := exists_extremal_tree G k
  have hX : #X < Fintype.card V := by
    by_contra! h
    have hXu : X = Finset.univ := Finset.eq_univ_of_card X (le_antisymm (Finset.card_le_univ _) h)
    let e : (↑X : Type _) ≃ V := Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun v => ⟨⟨v, by simp [hXu]⟩, rfl⟩⟩
    let R := T.map e.toEmbedding
    refine hno ⟨R, (map_le_iff_le_comap (f := e.toEmbedding)).mpr (fun _ _ hab => ht.1 hab),
      (Iso.map e T).isTree_iff.mp ht.2.1, ?_⟩
    intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    have hd (x : (↑X : Type _)) : R.degree (e x) = T.degree x := by
      simpa only [← ncard_neighborSet, R, Equiv.coe_toEmbedding] using T.degree_map_apply e.toEmbedding x
    rw [hd, hd]
    exact ht.2.2 (map_adj_apply.mp hab)
  have hdeg (a : (↑X : Type _)) : T.degree a ≤ k := by
    by_contra! hd
    obtain ⟨hstar, hc⟩ := eq_starGraph_of_large_degree hk ht.2.1 ht.2.2 hd
    subst T
    have hdc : (starGraph a).degree a = #X - 1 := by
      simpa only [← ncard_neighborSet, Fintype.card_coe] using degree_starGraph_center (r := a)
    have hcard : #X = k + 2 := by omega
    exact hI (extremal_star_witness hk hX a hcard ht.1 hmin)
  refine ⟨X, T, ht, hX, hdeg, hmax, hmin, ?_⟩
  rintro ⟨U, hU, hUc, hleaf, hsum⟩
  rw [leaf_degree_sum_eq_incidence_count ht hdeg hmax hleaf] at hsum
  exact hI (sharp_witness_of_leaf_incidence hG ht hX hdeg hmax U hU hUc hleaf hsum)

end D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
