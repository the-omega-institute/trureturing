/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/BadBlockReplacement
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Strict replacements of bad inner blocks. -/

import D5.S3.Combinatorics.Graph.CutVertexChains.BadCutReplacement

/-! # Strict replacements of bad inner blocks -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open Finset SimpleGraph
open UnicyclicMinimization
open scoped Sym2

universe u

namespace Implementation

private theorem hasArmCounts_of_rootedIso {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : V} {l p : ℕ} (e : G ≃g gadgetPath p l) (he : e r = gadgetPathRoot p l) :
    HasArmCounts G r l p := by
  have hr := (rootedCount_congr_iso e r).trans
    (congrArg (rootedCount (gadgetPath p l)) he)
  have ha := connectedSetCount_iso e
  have h₁ := connectedSetCount_split G r
  have h₂ := connectedSetCount_split (gadgetPath p l) (gadgetPathRoot p l)
  have hc : connectedSetsCard G (fun S => r ∉ S) =
      connectedSetsCard (gadgetPath p l) (fun S => gadgetPathRoot p l ∉ S) := by omega
  exact ⟨by rw [hr]; exact (gadget_path_hasArmCounts p l).rooted,
    by rw [hc]; exact (gadget_path_hasArmCounts p l).avoiding⟩

private theorem cutCount_eq_cutAway_of_not_cut {V : Type*} [Finite V] (G : SimpleGraph V)
    (r : V) (hr : ¬ Score.IsCut G r) : cutCount G = Nat.card (CutAway G r) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) fun v =>
    ⟨fun hv => ⟨hv, fun he => hr (he ▸ hv)⟩, And.left⟩

private def blockArmVertices {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) (i : D.Index) : List (D.bag i × Arm) → Set V
  | [] => D.bag i
  | a :: rest => blockArmVertices D i rest ∪ D.vertexSide a.1.val i

private theorem mem_blockArmVertices {V : Type*} {G : SimpleGraph V}
    {D : BlockIncidence G} {i : D.Index} {arms : List (D.bag i × Arm)} {v : V} :
    v ∈ blockArmVertices D i arms ↔
      v ∈ D.bag i ∨ ∃ a ∈ arms, v ∈ D.vertexSide a.1.val i := by
  induction arms with
  | nil => simp [blockArmVertices]
  | cons a rest ih =>
    simp only [blockArmVertices, Set.mem_union, ih, List.mem_cons]
    constructor
    · rintro ((hv | ⟨b, hb, hv⟩) | hv)
      · exact Or.inl hv
      · exact Or.inr ⟨b, Or.inr hb, hv⟩
      · exact Or.inr ⟨a, Or.inl rfl, hv⟩
    · rintro (hv | ⟨b, rfl | hb, hv⟩)
      · exact Or.inl (Or.inl hv)
      · exact Or.inr hv
      · exact Or.inl (Or.inr ⟨b, hb, hv⟩)

/-- Attach the child sides as induced subgraphs, keeping the central bag
inclusion and tracking the cut predicate at every possible attachment mark. -/
private theorem attach_block_arms {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (i : D.Index)
    (arms : List (D.bag i × Arm)) (hmarks : (arms.map Prod.fst).Nodup)
    (hdata : ∀ a ∈ arms, InTwoBags D.bag a.1.val ∧
      1 ≤ a.2.2 ∧
      ∃ e : G.induce (D.vertexSide a.1.val i) ≃g gadgetPath a.2.2 a.2.1,
        e ⟨a.1.val, Reachable.rfl⟩ = gadgetPathRoot a.2.2 a.2.1) :
    let S := blockArmVertices D i arms
    let embed : D.bag i ↪ S := ⟨Set.inclusion (fun _ hv =>
      mem_blockArmVertices.mpr (Or.inl hv)), Set.inclusion_injective _⟩
    ArmAttachments (G.induce (D.bag i)) (G.induce S) embed arms ∧
      (G.induce S).Connected ∧
      Nat.card S = Nat.card (D.bag i) + ((arms.map Prod.snd).map fun a => a.1 + a.2).sum ∧
      cutCount (G.induce S) = ((arms.map Prod.snd).map fun a => a.1 + 1).sum ∧
      ∀ v, Score.IsCut (G.induce S) (embed v) ↔ v ∈ arms.map Prod.fst := by
  classical
  induction arms with
  | nil =>
    have hn (v : D.bag i) : ¬ Score.IsCut (G.induce (D.bag i)) v :=
      fun h => h ((D.block i).delete_connected v)
    have hEmpty : IsEmpty {v // Score.IsCut (G.induce (D.bag i)) v} := ⟨fun v => hn v v.property⟩
    exact ⟨ArmAttachments.base, (D.block i).connected, by simp [blockArmVertices],
      Finite.card_eq_zero_iff.mpr hEmpty, fun v => by
        change Score.IsCut (G.induce (D.bag i)) v ↔ v ∈ ([] : List (D.bag i))
        simpa using hn v⟩
  | cons a rest ih =>
    obtain ⟨hnew, hnodup⟩ := List.nodup_cons.mp hmarks
    obtain ⟨hcut, hp, e, he⟩ := hdata a List.mem_cons_self
    obtain ⟨hattach, hC, hcard, hcount, hmarksRest⟩ :=
      ih hnodup (fun b hb => hdata b (List.mem_cons_of_mem a hb))
    let P := blockArmVertices D i rest
    let B := D.vertexSide a.1.val i
    let A := D.blockSide a.1.val i
    let S := P ∪ B
    let sep := D.edgeSeparation hG a.1.property ((D.cut_iff _).mpr hcut)
    have hPA : P ⊆ A := by
      intro v hv
      rcases mem_blockArmVertices.mp hv with hv | ⟨b, hb, hv⟩
      · exact sep.block_bag_subset Reachable.rfl hv
      · have hne : a.1.val ≠ b.1.val := fun h =>
          hnew (List.mem_map.mpr ⟨b, hb, Subtype.ext h.symm⟩)
        exact (D.vertexSide_subset_blockSide_diff a.1.property b.1.property hne hv).1
    have hAP : A ∩ S = P := by
      ext v
      constructor
      · rintro ⟨hvA, hvP | hvB⟩
        · exact hvP
        · have hr := sep.overlap ▸ (show v ∈ B ∩ A from ⟨hvB, hvA⟩)
          exact mem_blockArmVertices.mpr (Or.inl (Set.mem_singleton_iff.mp hr ▸ a.1.property))
      · exact fun h => ⟨hPA h, Or.inl h⟩
    obtain ⟨q, hqa, hqb, hleft, hgraph⟩ : ∃ q : OnePoint P B S,
        q.a.val = sep.onePoint.b.val ∧ q.b = sep.onePoint.a ∧
        (∀ v, (q.left v).val = v.val) ∧ G.induce S = q.graph (G.induce P) (G.induce B) := by
      rw [← hAP]
      exact restrict_induced_gluing sep.onePoint.swap sep.right_apply sep.left_apply
        (sep.graph_eq.trans (sep.onePoint.swap_graph _ _).symm) Set.subset_union_right
    let j : D.bag i ↪ P := ⟨Set.inclusion (fun _ hv =>
      mem_blockArmVertices.mpr (Or.inl hv)), Set.inclusion_injective _⟩
    have hroot : q.a = j a.1 := by
      apply Subtype.ext
      exact hqa.trans (by
        rw [← sep.right_apply, ← sep.onePoint.root_eq]
        exact sep.root)
    have ha : sep.onePoint.a.val = a.1.val := (sep.left_apply _).symm.trans sep.root
    have htip : e q.b = gadgetPathRoot a.2.2 a.2.1 := by
      rw [hqb]
      exact (congrArg e (Subtype.ext ha)).trans he
    have hAcounts := hasArmCounts_of_rootedIso e htip
    have hBcard := (Nat.card_congr e.toEquiv).trans (gadgetPath_card a.2.2 a.2.1)
    have hBcut : Nat.card (CutAway (G.induce B) q.b) = a.2.1 := by
      rw [← gadgetPath_cutAway hp a.2.1]
      apply Nat.card_congr
      exact Equiv.subtypeEquiv e.toEquiv fun v => by
        change (Score.IsCut (G.induce B) v ∧ v ≠ q.b) ↔
          (Score.IsCut (gadgetPath a.2.2 a.2.1) (e v) ∧ e v ≠ gadgetPathRoot a.2.2 a.2.1)
        rw [← htip, e.injective.ne_iff]
        exact and_congr_left' (isCut_congr_iso e v)
    let : Nontrivial (D.bag i) := Finite.one_lt_card_iff_nontrivial.mp (D.block i).card
    let : Nontrivial P := j.injective.nontrivial
    let : Nontrivial B := sep.vertex_nontrivial
    let embed : D.bag i ↪ S := ⟨Set.inclusion (fun _ hv =>
      (mem_blockArmVertices (arms := a :: rest)).mpr (Or.inl hv)), Set.inclusion_injective _⟩
    have hembed : j.trans q.left = embed :=
      Function.Embedding.ext fun v => Subtype.ext (hleft (j v))
    refine ⟨?_, hgraph ▸ q.connected _ _ hC sep.vertex_connected, ?_, ?_, ?_⟩
    · change ArmAttachments _ (G.induce S) embed _
      rw [hgraph, ← hembed]
      exact ArmAttachments.add hattach q hroot hAcounts
    · have h := onePoint_card q
      change Nat.card P = _ at hcard
      change Nat.card B = _ at hBcard
      rw [hcard, hBcard] at h
      simp only [List.map_cons, List.sum_cons]
      change Nat.card S = _
      omega
    · change cutCount (G.induce S) = _
      have hn : ¬ Score.IsCut (G.induce P) q.a := by
        rw [hroot]
        exact fun h => hnew ((hmarksRest a.1).mp h)
      rw [hgraph, cutCount_eq_away_add_one _ _ (q.not_connected_delete_root _ _),
        onePoint_cutAway q hC sep.vertex_connected, hBcut,
        ← cutCount_eq_cutAway_of_not_cut _ _ hn]
      change cutCount (G.induce P) = _ at hcount
      rw [hcount]
      simp only [List.map_cons, List.sum_cons]
      omega
    · intro v
      change Score.IsCut (G.induce S) (embed v) ↔ _
      rw [← hembed, hgraph]
      change Score.IsCut (q.graph (G.induce P) (G.induce B)) (q.left (j v)) ↔ _
      rw [Score.IsCut, q.cut_left_iff _ _ sep.vertex_connected, hroot, j.injective.eq_iff]
      exact (or_comm.trans (or_congr Iff.rfl (hmarksRest v))).trans List.mem_cons.symm

set_option maxHeartbeats 500000 in
/-- The deepest large inner block can be replaced in the original connected
graph without changing the order or cut count. -/
private theorem deepest_bad_block_strict_replacement {V : Type u} [Finite V]
    {G : SimpleGraph V} (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    {r : V} (hr : InTwoBags D.bag r)
    (hrdeg : OneJoinedPathTrees.degree (coreGraph D) (coreCut D r hr) = 1)
    (hm : 1 ≤ flowerMass D r)
    (hLargest : ∀ v (hv : InTwoBags D.bag v),
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D v hv) = 1 →
      flowerMass D v ≤ flowerMass D r)
    (hFlowers : ∀ v : actualCuts D,
      ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val))
    {i : D.Index} (hi : D.IsInnerBlock i) (hlarge : 3 ≤ Nat.card (D.bag i))
    (hmax : ∀ z, badCoreNode D z → (coreGraph D).dist (coreCut D r hr) z ≤
      (coreGraph D).dist (coreCut D r hr) ⟨.inr i, hi⟩) :
    ∃ (X : Type u) (_ : Finite X) (H : SimpleGraph X),
      H.Connected ∧ Nat.card X = Nat.card V ∧ cutCount H = cutCount G ∧
      connectedSetCount H < connectedSetCount G := by
  classical
  let : Finite D.Index := D.finiteIndex
  let T := coreGraph D
  let b : D.coreNodes := ⟨.inr i, hi⟩
  let root := coreCut D r hr
  have hT := D.core_isTree hr
  have hbr : b ≠ root := fun h => Sum.inr_ne_inl (congrArg Subtype.val h)
  obtain ⟨path, hpath, hlen⟩ := hT.connected.exists_path_of_dist b root
  have hnil := Walk.not_nil_of_ne hbr (p := path)
  have hAdj := path.adj_snd hnil
  obtain ⟨x, hx, hxi, hparent⟩ : ∃ (x : V) (hx : InTwoBags D.bag x),
      x ∈ D.bag i ∧ path.snd = coreCut D x hx := by
    rcases h : path.snd with ⟨y | j, hy⟩
    · rw [h] at hAdj
      exact ⟨y, hy, hAdj, rfl⟩
    · rw [h] at hAdj
      exact hAdj.elim
  let sep := D.edgeSeparation hG hxi ((D.cut_iff _).mpr hx)
  let W := D.vertexSide x i
  let B := D.blockSide x i
  let mark : D.bag i := ⟨x, hxi⟩
  let Children := {v : D.bag i // InTwoBags D.bag v.val ∧ v ≠ mark}
  have hchild (v : Children) :
      ∃ l p : ℕ, 1 ≤ p ∧ p ≤ flowerMass D r ∧
        ∃ e : G.induce (D.vertexSide v.val.val i) ≃g gadgetPath p l,
          e ⟨v.val.val, Reachable.rfl⟩ = gadgetPathRoot p l := by
    let c := coreCut D v.val.val v.property.1
    have hadj : T.Adj b c := v.val.property
    have hne : c ≠ path.snd := by
      rw [hparent]
      exact fun h => v.property.2 (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
    have hout := outward_neighbor_of_ne_first hT hpath hadj hne
    have hsector := deepest_core_sector D hT hmax hadj hout
    obtain ⟨t, ht, l, hdeg, _, hp, _, _, e, he⟩ :=
      outward_sector_gadgetPath_aux D hG v.property.1 hi v.val.property
        (b := b) (c := c) (Or.inr ⟨rfl, rfl⟩) hsector hFlowers
    have hIso : ∃ f : G.induce (D.sectorVertices v.val.val i (.inl v.val.val)) ≃g
        gadgetPath (flowerMass D t) l,
        ∀ a, a.val = v.val.val → f a = gadgetPathRoot (flowerMass D t) l :=
      ⟨e, fun a ha => (congrArg e (Subtype.ext ha)).trans he⟩
    rw [D.sectorVertices_cut_eq_vertexSide] at hIso
    obtain ⟨f, hf⟩ := hIso
    exact ⟨l, flowerMass D t, hp, hLargest t ht hdeg, f, hf _ rfl⟩
  choose l p hpos hmass e he using hchild
  let := Fintype.ofFinite Children
  let children : List Children := (Finset.univ : Finset Children).toList
  let entry (v : Children) : D.bag i × Arm := (v.val, l v, p v)
  let arms := children.map entry
  have hmem (v : Children) : v ∈ children := Finset.mem_toList.mpr (Finset.mem_univ _)
  have hmarkmap : arms.map Prod.fst = children.map Subtype.val := List.map_map
  have hmarks : (mark :: arms.map Prod.fst).Nodup := by
    rw [List.nodup_cons, hmarkmap]
    refine ⟨?_, Finset.nodup_toList _ |>.map Subtype.val_injective⟩
    intro h
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    exact v.property.2 hv
  have hdata (a : D.bag i × Arm) (ha : a ∈ arms) :
      InTwoBags D.bag a.1.val ∧ 1 ≤ a.2.2 ∧
      ∃ e : G.induce (D.vertexSide a.1.val i) ≃g gadgetPath a.2.2 a.2.1,
        e ⟨a.1.val, Reachable.rfl⟩ = gadgetPathRoot a.2.2 a.2.1 := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨v.property.1, hpos v, e v, he v⟩
  have hS : blockArmVertices D i arms = B := by
    change _ = D.blockSide x i
    rw [D.blockSide_eq_bag_union_vertexSides hG hx hxi]
    ext v
    rw [mem_blockArmVertices]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨a, ha, hv⟩
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨c.val.val, c.val.property, c.property.1,
        fun h => c.property.2 (Subtype.ext h), hv⟩
    · rintro ⟨y, hyi, hy, hyx, hv⟩
      let c : Children := ⟨⟨y, hyi⟩, hy, fun h => hyx (congrArg Subtype.val h)⟩
      exact ⟨entry c, List.mem_map.mpr ⟨c, hmem c, rfl⟩, hv⟩
  have hBundle : ∃ embed : D.bag i ↪ B,
      ArmAttachments (G.induce (D.bag i)) (G.induce B) embed arms ∧
        (∀ v, (embed v).val = v.val) ∧
        (G.induce B).Connected ∧
        Nat.card B = Nat.card (D.bag i) + ((arms.map Prod.snd).map fun a => a.1 + a.2).sum ∧
        cutCount (G.induce B) = ((arms.map Prod.snd).map fun a => a.1 + 1).sum ∧
        ∀ v, Score.IsCut (G.induce B) (embed v) ↔ v ∈ arms.map Prod.fst := by
    rw [← hS]
    obtain ⟨hattach, hBconn, hBcard, hBcut, hBmarks⟩ :=
      attach_block_arms D hG i arms (List.nodup_cons.mp hmarks).2 hdata
    exact ⟨_, hattach, fun _ => rfl, hBconn, hBcard, hBcut, hBmarks⟩
  obtain ⟨embed, hattach, hEmbed, hBconn, hBcard, hBcut, hBmarks⟩ := hBundle
  let old := sep.onePoint
  have hOld : old.b = embed mark := by
    apply Subtype.ext
    rw [hEmbed]
    change old.b.val = x
    rw [← sep.right_apply, ← old.root_eq]
    exact sep.root
  have hnold : ¬ Score.IsCut (G.induce B) old.b := by
    rw [hOld, hBmarks]
    exact (List.nodup_cons.mp hmarks).1
  have hdist : T.dist root (coreCut D x hx) < T.dist root b := by
    have hle : T.dist root (coreCut D x hx) ≤ path.tail.length :=
      (show T.dist root (coreCut D x hx) = T.dist path.snd root by rw [hparent, dist_comm]).le.trans
        (dist_le path.tail)
    have hadd := path.length_tail_add_one hnil
    change path.length = T.dist b root at hlen
    rw [dist_comm] at hlen
    omega
  have hRet := terminal_flower_retained D hG hx hr hi hxi hdist
  have hInner := (core_flowers D hr (by omega)).1 r hr
  obtain ⟨z, hz, _, hLeaf⟩ := coreLeaf_cut D root hrdeg
  have hLeaf' : ∃ j, D.IsLeafAt r j := (Sum.inl.inj hz).symm ▸ hLeaf
  obtain ⟨g, hg⟩ := hFlowers ⟨r, hr⟩
  have ha : old.a.val = x := (sep.left_apply _).symm.trans sep.root
  have hR : 1 + triangular (flowerMass D r : ℚ) ≤ (rootedCount (G.induce W) old.a : ℚ) := by
    by_cases hxr : x = r
    · let fsep := D.flowerSeparation hG hr hInner hLeaf'
      obtain ⟨q, hqa, hqb, hleft, hgraph⟩ :=
        restrict_induced_gluing fsep.onePoint (fun _ => rfl) (fun _ => rfl) fsep.graph_eq hRet
      have hroot : old.a = q.right q.b := by
        apply Subtype.ext
        rw [← q.root_eq, hleft, hqa]
        exact ha.trans hxr
      rw [hroot, ← q.root_eq, hgraph, q.rootedCount_root, Nat.cast_mul]
      have hge : (1 : ℚ) ≤ rootedCount (G.induce (D.flowerOutside r ∩ W)) q.a := by
        exact_mod_cast rootedCount_pos _ _
      have hright : (rootedCount (G.induce (D.flower r)) q.b : ℚ) =
          1 + triangular (flowerMass D r : ℚ) := by
        rw [hqb, rootedCount_congr_iso g, show g fsep.onePoint.b = _ from hg,
          (gadget_hasArmCounts _).rooted]
        simp [armRooted]
      rw [hright]
      exact le_mul_of_one_le_left
        (by linarith only [mass_le_triangular (flowerMass D r), Nat.cast_nonneg (α := ℚ) (flowerMass D r)]) hge
    · have h := retained_rooted_ge_terminal D hG sep.vertex_connected old.a
        (ha.symm ▸ hx) hr (ha.symm ▸ hxr) hInner hLeaf' hRet g hg
      linarith only [h]
  have hRtwo : 2 ≤ (rootedCount (G.induce W) old.a : ℚ) := by
    have hm' : (1 : ℚ) ≤ flowerMass D r := by exact_mod_cast hm
    linarith only [hR, hm', mass_le_triangular (flowerMass D r)]
  have hchildBound (a : Arm) (ha : a ∈ arms.map Prod.snd) :
      1 ≤ a.2 ∧ triangular (a.2 : ℚ) ≤ (rootedCount (G.induce W) old.a : ℚ) - 1 := by
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp ha
    obtain ⟨v, _, hvb⟩ := List.mem_map.mp hb
    rw [← hba, ← hvb]
    have hle : (p v : ℚ) ≤ flowerMass D r := by exact_mod_cast hmass v
    have ht : triangular (p v : ℚ) ≤ triangular (flowerMass D r : ℚ) := by
      unfold triangular
      gcongr
    exact ⟨hpos v, by dsimp [entry]; linarith only [hR, ht]⟩
  have hnonempty : 1 ≤ arms.length := by
    obtain ⟨v, w, hne, hvi, hwi, hv, hw⟩ := hi
    have h : ∃ v : D.bag i, InTwoBags D.bag v.val ∧ v ≠ mark := by
      by_cases he : v = x
      · exact ⟨⟨w, hwi⟩, hw, fun h => hne (he.trans (congrArg Subtype.val h).symm)⟩
      · exact ⟨⟨v, hvi⟩, hv, fun h => he (congrArg Subtype.val h)⟩
    obtain ⟨v, hv⟩ := h
    exact List.length_pos_of_mem (List.mem_map.mpr ⟨⟨v, hv⟩, hmem _, rfl⟩)
  have hle : (mark :: arms.map Prod.fst).length ≤ Nat.card (D.bag i) := by
    let := Fintype.ofFinite (D.bag i)
    rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hmarks]
    exact Finset.card_le_univ _
  let extra := Nat.card (D.bag i) - (arms.length + 1)
  have hcoreCard : Nat.card (D.bag i) = arms.length + extra + 1 := by
    simp only [List.length_cons, List.length_map] at hle
    change Nat.card (D.bag i) = arms.length + (Nat.card (D.bag i) - (arms.length + 1)) + 1
    rw [add_comm arms.length, add_assoc, Nat.sub_add_cancel hle]
  let len := arms.length + ((arms.map Prod.snd).map Prod.fst).sum
  let mass := extra + totalMass (arms.map Prod.snd)
  have hmassPos : 1 ≤ mass := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil (arms.map Prod.snd)
      (show arms.map Prod.snd ≠ [] from fun h => by
        have := congrArg List.length h
        simp only [List.length_map, List.length_nil] at this
        omega)
    have hb := (hchildBound a ha).1
    have hle := List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩ :
      a.2 ∈ (arms.map Prod.snd).map Prod.snd)
    exact Nat.le_trans (hb.trans hle) (Nat.le_add_left _ _)
  let K := gadgetPath mass len
  let seam := joinAt old.a (gadgetPathRoot mass len)
  let X := W ⊕ {v : GadgetPathVertex mass len // v ≠ gadgetPathRoot mass len}
  let H : SimpleGraph X := seam.graph (G.induce W) K
  let : Finite X := inferInstanceAs (Finite (W ⊕ {v : GadgetPathVertex mass len //
    v ≠ gadgetPathRoot mass len}))
  let : Nontrivial W := sep.vertex_nontrivial
  let : Nontrivial B := sep.block_nontrivial
  let : Nontrivial (GadgetPathVertex mass len) := gadgetPath_nontrivial hmassPos len
  have hK : K.Connected := Score.extendPath_connected (gadget_connected mass) _ _
  have hsum (a : List Arm) :
      (a.map (fun v => v.1 + v.2)).sum = (a.map Prod.fst).sum + totalMass a ∧
      (a.map (fun v => v.1 + 1)).sum = a.length + (a.map Prod.fst).sum := by
    induction a with
    | nil => simp [totalMass]
    | cons v a ih =>
      simp only [totalMass, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  have hcard : Nat.card B = Nat.card (GadgetPathVertex mass len) := by
    rw [hBcard, (hsum _).1, hcoreCard, gadgetPath_card]
    dsimp [mass, len]
    omega
  have hcnt : cutCount (G.induce B) = len := by
    rw [hBcut, (hsum _).2, List.length_map]
  refine ⟨X, inferInstance, H, seam.connected _ _ sep.vertex_connected hK, ?_, ?_, ?_⟩
  · have hold : Nat.card V + 1 = Nat.card W + Nat.card B := onePoint_card old
    have hnew : Nat.card X + 1 = Nat.card W + Nat.card (GadgetPathVertex mass len) :=
      onePoint_card seam
    omega
  · have hcut : cutCount H = Nat.card (CutAway (G.induce W) old.a) + len + 1 := by
      change cutCount (seam.graph (G.induce W) K) = _
      rw [cutCount_eq_away_add_one _ _ (seam.not_connected_delete_root _ _),
        onePoint_cutAway seam sep.vertex_connected hK]
      exact congrArg (fun n => Nat.card (CutAway (G.induce W) old.a) + n + 1)
        (gadgetPath_cutAway hmassPos len)
    have hold := congrArg cutCount sep.graph_eq
    change cutCount G = cutCount (old.graph (G.induce W) (G.induce B)) at hold
    rw [cutCount_eq_away_add_one _ _ (old.not_connected_delete_root _ _),
      onePoint_cutAway old sep.vertex_connected hBconn,
      ← cutCount_eq_cutAway_of_not_cut _ _ hnold, hcnt] at hold
    exact hcut.trans hold.symm
  · have hmt : 2 ≤ arms.length + extra := by omega
    exact (replace_two_connected_block (G.induce (D.bag i)) (G.induce W)
      (G.induce B) K old seam rfl embed mark hOld arms hattach extra hnonempty
      hmt hmarks hcoreCard (D.block i).connected (D.block i).delete_connected
      hRtwo hchildBound (gadget_path_hasArmCounts mass len)).trans_eq
        (congrArg connectedSetCount sep.graph_eq).symm

/-- With at least three cuts, a minimizer has a cut path with flowers at its endpoints. -/
theorem minimizer_core_path_with_endpoint_flowers
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H) :
    ∃ r : actualCuts D,
      let root := coreCut D r.val r.property
      OneJoinedPathTrees.degree (coreGraph D) root = 1 ∧
      1 ≤ flowerMass D r.val ∧
      (∀ v : actualCuts D,
        OneJoinedPathTrees.degree (coreGraph D) (coreCut D v.val v.property) = 1 →
        flowerMass D v.val ≤ flowerMass D r.val) ∧
      (∀ v : actualCuts D, ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) ∧
      (∀ x, ¬ badCoreNode D x) ∧
      ∃ e : pathGraph (cutCount G) ≃g G.induce (actualCuts D),
        EndpointFlowerCover D (e ⟨0, by omega⟩) (e ⟨cutCount G - 1, by omega⟩) := by
  obtain ⟨r, hr, hm, hLargest, hFlowers, hgood | ⟨i, hi, hbad, hmax, _⟩⟩ :=
    minimizer_core_path_or_deepest_bad_block D hG hc hmin
  · exact ⟨r, hr, hm, hLargest, hFlowers, hgood⟩
  · obtain ⟨W, _, H, hH, hn, hk, hlt⟩ :=
      deepest_bad_block_strict_replacement D hG hc r.property hr hm
        (fun v hv => hLargest ⟨v, hv⟩) hFlowers hi hbad hmax
    exact False.elim ((hmin W H hH hn hk).not_gt hlt)

end Implementation

end D5.S3.Combinatorics.Graph.CutVertexChains
