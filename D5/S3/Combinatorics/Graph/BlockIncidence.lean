/- GID: D5/S3/Combinatorics/Graph/BlockIncidence
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Induced blocks and the incidence tree of a finite connected graph. -/

import D5.S3.Combinatorics.Graph.Brooks.Cuts
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.BridgeLocalization
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Block incidence of finite graphs
-/

open SimpleGraph
open D5.S3.Combinatorics.Graph.UnicyclicMinimization
  (BridgeSplit OnePoint connectedSetCount connectedSetsCard rootedCount)

namespace D5.S3.Combinatorics.Graph

universe u
variable {V : Type u}

private def inducedOnePoint {A B : Set V} {x : V} (hxA : x ∈ A) (hxB : x ∈ B)
    (cover : ∀ v, v ∈ A ∨ v ∈ B)
    (onlyRoot : ∀ ⦃v⦄, v ∈ A → v ∈ B → v = x) : OnePoint A B V where
  left := ⟨Subtype.val, Subtype.val_injective⟩
  right := ⟨Subtype.val, Subtype.val_injective⟩
  a := ⟨x, hxA⟩
  b := ⟨x, hxB⟩
  identify := by
    intro a b
    change a.val = b.val ↔ _
    constructor
    · intro h
      have hv : a.val = x := onlyRoot a.property (h.symm ▸ b.property)
      exact ⟨Subtype.ext hv, Subtype.ext (h.symm.trans hv)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  cover := by
    intro v
    rcases cover v with h | h
    · exact Or.inl ⟨⟨v, h⟩, rfl⟩
    · exact Or.inr ⟨⟨v, h⟩, rfl⟩

private theorem inducedOnePoint_graph {G : SimpleGraph V} {A B : Set V} {x : V}
    (hxA : x ∈ A) (hxB : x ∈ B) (cover : ∀ v, v ∈ A ∨ v ∈ B)
    (onlyRoot : ∀ ⦃v⦄, v ∈ A → v ∈ B → v = x)
    (edgeCover : ∀ ⦃v w⦄, G.Adj v w → (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B)) :
    G = (inducedOnePoint hxA hxB cover onlyRoot).graph (G.induce A) (G.induce B) := by
  ext v w
  change G.Adj v w ↔ ((G.induce A).map _).Adj v w ∨ ((G.induce B).map _).Adj v w
  constructor
  · intro h
    rcases edgeCover h with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inl ((map_adj _ _ _ _).mpr ⟨⟨v, hv⟩, ⟨w, hw⟩, h, rfl, rfl⟩)
    · exact Or.inr ((map_adj _ _ _ _).mpr ⟨⟨v, hv⟩, ⟨w, hw⟩, h, rfl, rfl⟩)
  · rintro (h | h)
    · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
      exact hab
    · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
      exact hab

/-- A cut of a finite connected nontrivial graph splits it into two strictly
smaller connected induced graphs, each still nontrivial. -/
theorem exists_cutSplit [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {x : V} (hx : ¬ (G.induce ({x}ᶜ : Set V)).Connected) :
    ∃ (A B : Set V) (p : OnePoint A B V),
      p.left p.a = x ∧ G = p.graph (G.induce A) (G.induce B) ∧
      (G.induce A).Connected ∧ (G.induce B).Connected ∧
      2 ≤ Nat.card A ∧ 2 ≤ Nat.card B ∧ Nat.card A < Nat.card V ∧
      Nat.card B < Nat.card V := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨w, hw⟩ := exists_ne x
  obtain ⟨d, e, hd, he, hsep⟩ := BrooksSubcubic.exists_unreachable_of_cutVertex G x w hw hx
  obtain ⟨L, R, hL, hR, hxL, hxR, hdisj, hcover, hcross, hconnL, hconnR⟩ :=
    BrooksSubcubic.cut_partition_of_unreachable G hG x d e hd he hsep
  let A : Set V := (↑(insert x L) : Set V)
  let B : Set V := (↑(insert x R) : Set V)
  have cover (v : V) : v ∈ A ∨ v ∈ B := by
    have hv : v ∈ insert x (L ∪ R) := by rw [hcover]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_union] at hv
    change v ∈ insert x L ∨ v ∈ insert x R
    simp only [Finset.mem_insert]
    tauto
  have onlyRoot {v : V} (ha : v ∈ A) (hb : v ∈ B) : v = x := by
    change v ∈ insert x L at ha
    change v ∈ insert x R at hb
    rcases Finset.mem_insert.mp ha with h | h
    · exact h
    rcases Finset.mem_insert.mp hb with k | k
    · exact k
    exact (Finset.disjoint_left.mp hdisj h k).elim
  let p : OnePoint A B V :=
    inducedOnePoint (x := x) (by simp [A]) (by simp [B]) cover (fun {_} => onlyRoot)
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := hR
  have leftOnly : l ∈ A ∧ l ∉ B := by
    refine ⟨by simp [A, hl], fun h => ?_⟩
    exact hxL ((onlyRoot (by simp [A, hl]) h) ▸ hl)
  have rightOnly : r ∈ B ∧ r ∉ A := by
    refine ⟨by simp [B, hr], fun h => ?_⟩
    exact hxR ((onlyRoot h (by simp [B, hr])) ▸ hr)
  have hAc : 2 ≤ Nat.card A := by
    change 1 < Nat.card A
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨⟨l, leftOnly.1⟩, p.a, fun h => hxL ((show l = x from congrArg Subtype.val h) ▸ hl)⟩
  have hBc : 2 ≤ Nat.card B := by
    change 1 < Nat.card B
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨⟨r, rightOnly.1⟩, p.b, fun h => hxR ((show r = x from congrArg Subtype.val h) ▸ hr)⟩
  refine ⟨A, B, p, rfl, ?_, hconnL, hconnR, hAc, hBc, ?_, ?_⟩
  · apply inducedOnePoint_graph
    have cross {v w : V} (hv : v ∈ A) (hw : w ∈ B) (h : G.Adj v w) :
        (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
      by_cases hvB : v ∈ B
      · exact Or.inr ⟨hvB, hw⟩
      by_cases hwA : w ∈ A
      · exact Or.inl ⟨hv, hwA⟩
      have hvx : v ≠ x := fun he => hvB (he.symm ▸ p.b.property)
      have hwx : w ≠ x := fun he => hwA (he.symm ▸ p.a.property)
      exact (hcross v (Finset.mem_insert.mp hv |>.resolve_left hvx)
        w (Finset.mem_insert.mp hw |>.resolve_left hwx) h).elim
    intro v w h
    rcases cover v with hv | hv <;> rcases cover w with hw | hw
    · exact Or.inl ⟨hv, hw⟩
    · exact cross hv hw h
    · exact (cross hw hv h.symm).imp And.symm And.symm
    · exact Or.inr ⟨hv, hw⟩
  · simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt rightOnly.2
  · simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt leftOnly.2


/-- The incidence graph has a node for each vertex and a node for each bag,
with edges given by membership. -/
def incidenceGraph {V I : Type*} (bag : I → Set V) : SimpleGraph (V ⊕ I) where
  Adj x y := match x, y with
    | .inl v, .inr i => v ∈ bag i
    | .inr i, .inl v => v ∈ bag i
    | _, _ => False
  symm := ⟨by rintro (v | i) (w | j) <;> exact id⟩
  loopless := ⟨by rintro (v | i) <;> exact id⟩

/-- A vertex belongs to at least two distinct indexed bags. -/
def InTwoBags {V I : Type*} (bag : I → Set V) (v : V) : Prop :=
  ∃ i j, i ≠ j ∧ v ∈ bag i ∧ v ∈ bag j

/-- An induced block is connected, has at least two vertices, and remains connected
after deleting any of its vertices. -/
structure IsInducedBlock {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop where
  card : 2 ≤ Nat.card S
  connected : (G.induce S).Connected
  delete_connected : ∀ v : S, ((G.induce S).induce ({v}ᶜ : Set S)).Connected

/-- Induced blocks whose membership graph is a tree and recognizes cuts. -/
structure BlockIncidence (G : SimpleGraph V) where
  Index : Type u
  finiteIndex : Finite Index
  bag : Index → Set V
  block : ∀ i, IsInducedBlock G (bag i)
  cover_edge : ∀ ⦃v w⦄, G.Adj v w → ∃ i, v ∈ bag i ∧ w ∈ bag i
  isTree : (incidenceGraph bag).IsTree
  cut_iff : ∀ v, (¬ (G.induce ({v}ᶜ : Set V)).Connected) ↔ InTwoBags bag v

private theorem IsInducedBlock.image {A X : Type*} {H : SimpleGraph A} {G : SimpleGraph X}
    (f : H ↪g G) {S : Set A} (h : IsInducedBlock H S) :
    IsInducedBlock G (f '' S) := by
  let e : H.induce S ≃g G.induce (f '' S) :=
    { toEquiv := Equiv.Set.image f S f.injective
      map_rel_iff' := by
        intro a b
        change G.Adj (f a.val) (f b.val) ↔ H.Adj a.val b.val
        exact f.map_rel_iff }
  refine ⟨?_, e.connected_iff.mp h.connected, ?_⟩
  · rw [← Nat.card_congr e.toEquiv]
    exact h.card
  · intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    have hb : Set.BijOn e ({x}ᶜ : Set S) ({e x}ᶜ : Set (f '' S)) := by
      convert e.toEquiv.bijective.bijOn_preimage (t := ({e x}ᶜ : Set (f '' S))) using 1
      ext y
      simp [e.injective.eq_iff]
    exact (e.induce hb).connected_iff.mp (h.delete_connected x)

private def leftGraphEmbedding {A B X : Type*} (p : OnePoint A B X)
    (H : SimpleGraph A) (K : SimpleGraph B) : H ↪g p.graph H K where
  toEmbedding := p.left
  map_rel_iff' := by
    intro a b
    change (H.map p.left).Adj (p.left a) (p.left b) ∨
      (K.map p.right).Adj (p.left a) (p.left b) ↔ H.Adj a b
    rw [map_adj_apply, or_iff_left_iff_imp]
    intro h
    obtain ⟨x, y, hxy, hx, hy⟩ := (map_adj _ _ _ _).mp h
    exact (hxy.ne (((p.identify _ _).mp hx.symm).2.trans
      ((p.identify _ _).mp hy.symm).2.symm)).elim

private theorem onePoint_card {A B X : Type*} [Finite A] [Finite B] [Finite X]
    (p : OnePoint A B X) : Nat.card X + 1 = Nat.card A + Nat.card B := by
  have hu : Set.range p.left ∪ Set.range p.right = Set.univ := by
    exact Set.eq_univ_of_forall p.cover
  have hi : Set.range p.left ∩ Set.range p.right = {p.left p.a} := by
    ext x
    constructor
    · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      exact congrArg p.left ((p.identify a b).mp hb.symm).1
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨⟨p.a, rfl⟩, ⟨p.b, p.root_eq.symm⟩⟩
  simpa [hu, hi, Set.ncard_range_of_injective p.left.injective,
    Set.ncard_range_of_injective p.right.injective] using
    Set.ncard_union_add_ncard_inter (Set.range p.left) (Set.range p.right)

private theorem onePoint_isTree {A B X : Type*} [Finite A] [Finite B] [Finite X]
    (p : OnePoint A B X) {H : SimpleGraph A} {K : SimpleGraph B}
    (hH : H.IsTree) (hK : K.IsTree) : (p.graph H K).IsTree := by
  have hl := (isTree_iff_connected_and_card.mp hH).2
  have hr := (isTree_iff_connected_and_card.mp hK).2
  have hv := onePoint_card p
  refine isTree_iff_connected_and_card.mpr ⟨p.connected H K hH.connected hK.connected, ?_⟩
  rw [p.edge_card]
  omega

private def incidenceOnePoint {A B X I J : Type*} (p : OnePoint A B X) :
    OnePoint (A ⊕ I) (B ⊕ J) (X ⊕ (I ⊕ J)) where
  left := p.left.sumMap Function.Embedding.inl
  right := p.right.sumMap Function.Embedding.inr
  a := .inl p.a
  b := .inl p.b
  identify := by
    rintro (a | i) (b | j) <;>
      simp [Function.Embedding.sumMap, Function.Embedding.inl, Function.Embedding.inr, p.identify]
  cover := by
    rintro (x | i | j)
    · rcases p.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨.inl a, rfl⟩
      · exact Or.inr ⟨.inl b, rfl⟩
    · exact Or.inl ⟨.inr i, rfl⟩
    · exact Or.inr ⟨.inr j, rfl⟩

private def gluedBags {A B X I J : Type*} (p : OnePoint A B X)
    (L : I → Set A) (R : J → Set B) : I ⊕ J → Set X
  | .inl i => p.left '' L i
  | .inr j => p.right '' R j

private theorem map_incidenceGraph {A X I J : Type*} (f : A ↪ X) (g : I ↪ J)
    (L : I → Set A) (x : X) (j : J) :
    ((incidenceGraph L).map (f.sumMap g)).Adj (.inl x) (.inr j) ↔
      ∃ i, g i = j ∧ x ∈ f '' L i := by
  rw [map_adj]
  constructor
  · rintro ⟨a | i, b | k, hab, ha, hb⟩
    · cases hb
    · exact ⟨k, Sum.inr.inj hb, a, hab, Sum.inl.inj ha⟩
    · cases ha
    · cases ha
  · rintro ⟨i, rfl, a, ha, rfl⟩
    exact ⟨.inl a, .inr i, ha, rfl, rfl⟩

private theorem map_incidenceGraph_not_adj_same_side {A X I J : Type*}
    (f : A ↪ X) (g : I ↪ J) (L : I → Set A) {x y : X ⊕ J}
    (hxy : x.isLeft = y.isLeft) : ¬ ((incidenceGraph L).map (f.sumMap g)).Adj x y := by
  intro h
  obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
  cases a <;> cases b <;> first | exact hab | cases hxy

private theorem incidenceGraph_gluedBags {A B X I J : Type*} (p : OnePoint A B X)
    (L : I → Set A) (R : J → Set B) :
    incidenceGraph (gluedBags p L R) =
      (incidenceOnePoint p).graph (incidenceGraph L) (incidenceGraph R) := by
  have cross (x : X) (k : I ⊕ J) :
      (incidenceGraph (gluedBags p L R)).Adj (.inl x) (.inr k) ↔
        ((incidenceOnePoint p).graph (incidenceGraph L) (incidenceGraph R)).Adj
          (.inl x) (.inr k) := by
    change x ∈ gluedBags p L R k ↔
      ((incidenceGraph L).map (p.left.sumMap Function.Embedding.inl)).Adj _ _ ∨
      ((incidenceGraph R).map (p.right.sumMap Function.Embedding.inr)).Adj _ _
    rw [map_incidenceGraph, map_incidenceGraph]
    cases k <;> simp [gluedBags]
  have nonadj {x y : X ⊕ (I ⊕ J)} (hxy : x.isLeft = y.isLeft) :
      ¬ ((incidenceOnePoint p).graph (incidenceGraph L) (incidenceGraph R)).Adj x y := by
    intro h
    rcases h with h | h
    · exact map_incidenceGraph_not_adj_same_side p.left Function.Embedding.inl L hxy h
    · exact map_incidenceGraph_not_adj_same_side p.right Function.Embedding.inr R hxy h
  ext (x | i) (y | j)
  · exact iff_of_false (fun h => h) (nonadj rfl)
  · exact cross x j
  · exact (cross y i).trans (adj_comm _ _ _)
  · exact iff_of_false (fun h => h) (nonadj rfl)

private theorem twoBags_glue_left {A B X I J : Type*} (p : OnePoint A B X)
    (L : I → Set A) (R : J → Set B) {a : A} (ha : a ≠ p.a) :
    InTwoBags (gluedBags p L R) (p.left a) ↔ InTwoBags L a := by
  have noRight (j : J) : p.left a ∉ p.right '' R j := by
    rintro ⟨b, _, hb⟩
    exact ha ((p.identify a b).mp hb.symm).1
  constructor
  · rintro ⟨i | i, j | j, hij, hi, hj⟩
    · exact ⟨i, j, fun h => hij (congrArg Sum.inl h),
        p.left.injective.mem_set_image.mp hi, p.left.injective.mem_set_image.mp hj⟩
    · exact (noRight j hj).elim
    · exact (noRight i hi).elim
    · exact (noRight i hi).elim
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨.inl i, .inl j, fun h => hij (Sum.inl.inj h),
      Set.mem_image_of_mem _ hi, Set.mem_image_of_mem _ hj⟩

private theorem twoBags_glue_right {A B X I J : Type*} (p : OnePoint A B X)
    (L : I → Set A) (R : J → Set B) {b : B} (hb : b ≠ p.b) :
    InTwoBags (gluedBags p L R) (p.right b) ↔ InTwoBags R b := by
  have noLeft (i : I) : p.right b ∉ p.left '' L i := by
    rintro ⟨a, _, ha⟩
    exact hb ((p.identify a b).mp ha).2
  constructor
  · rintro ⟨i | i, j | j, hij, hi, hj⟩
    · exact (noLeft i hi).elim
    · exact (noLeft i hi).elim
    · exact (noLeft j hj).elim
    · exact ⟨i, j, fun h => hij (congrArg Sum.inr h),
        p.right.injective.mem_set_image.mp hi, p.right.injective.mem_set_image.mp hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨.inr i, .inr j, fun h => hij (Sum.inr.inj h),
      Set.mem_image_of_mem _ hi, Set.mem_image_of_mem _ hj⟩

namespace BlockIncidence

private theorem vertex_mem_bag {G : SimpleGraph V} [Nontrivial V]
    (D : BlockIncidence G) (hG : G.Connected) (v : V) : ∃ i, v ∈ D.bag i := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨z, hz⟩ := (hG v w).nonempty_neighborSet_left hw.symm
  obtain ⟨i, hi, _⟩ := D.cover_edge hz
  exact ⟨i, hi⟩

private def glue {A B : Type u} [Finite A] [Finite B] [Finite V]
    [Nontrivial A] [Nontrivial B] (p : OnePoint A B V)
    {H : SimpleGraph A} {K : SimpleGraph B} (hH : H.Connected) (hK : K.Connected)
    (L : BlockIncidence H) (R : BlockIncidence K) : BlockIncidence (p.graph H K) := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  letI : Fintype L.Index := @Fintype.ofFinite _ L.finiteIndex
  letI : Fintype R.Index := @Fintype.ofFinite _ R.finiteIndex
  refine
    { Index := L.Index ⊕ R.Index
      finiteIndex := inferInstance
      bag := gluedBags p L.bag R.bag
      block := ?_
      cover_edge := ?_
      isTree := ?_
      cut_iff := ?_ }
  · rintro (i | j)
    · exact (L.block i).image (leftGraphEmbedding p H K)
    · have hb := (R.block j).image (leftGraphEmbedding p.swap K H)
      change IsInducedBlock (p.swap.graph K H) (p.right '' R.bag j) at hb
      exact p.swap_graph H K ▸ hb
  · intro v w h
    change (H.map p.left).Adj v w ∨ (K.map p.right).Adj v w at h
    rcases h with h | h
    · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
      obtain ⟨i, ha, hb⟩ := L.cover_edge hab
      exact ⟨.inl i, Set.mem_image_of_mem _ ha, Set.mem_image_of_mem _ hb⟩
    · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
      obtain ⟨j, ha, hb⟩ := R.cover_edge hab
      exact ⟨.inr j, Set.mem_image_of_mem _ ha, Set.mem_image_of_mem _ hb⟩
  · rw [incidenceGraph_gluedBags]
    exact onePoint_isTree (incidenceOnePoint p) L.isTree R.isTree
  · intro v
    have root : InTwoBags (gluedBags p L.bag R.bag) (p.left p.a) := by
      obtain ⟨i, hi⟩ := L.vertex_mem_bag hH p.a
      obtain ⟨j, hj⟩ := R.vertex_mem_bag hK p.b
      exact ⟨.inl i, .inr j, Sum.inl_ne_inr, Set.mem_image_of_mem _ hi,
        p.root_eq.symm ▸ Set.mem_image_of_mem _ hj⟩
    rcases p.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a = p.a
      · subst a
        exact iff_of_true (p.not_connected_delete_root H K) root
      · exact (not_congr (p.connected_delete_left_iff H K hK ha)).trans
          ((L.cut_iff a).trans (twoBags_glue_left p L.bag R.bag ha).symm)
    · by_cases hb : b = p.b
      · subst b
        rw [← p.root_eq]
        exact iff_of_true (p.not_connected_delete_root H K) root
      · have hc := p.swap.connected_delete_left_iff K H hH hb
        rw [p.swap_graph] at hc
        exact (not_congr hc).trans
          ((R.cut_iff b).trans (twoBags_glue_right p L.bag R.bag hb).symm)

private def single {G : SimpleGraph V} (hG : G.Connected) (hV : 2 ≤ Nat.card V)
    (h : ∀ v, (G.induce ({v}ᶜ : Set V)).Connected) : BlockIncidence G := by
  let bag : PUnit.{u+1} → Set V := fun _ => Set.univ
  refine
    { Index := PUnit.{u+1}
      finiteIndex := inferInstance
      bag := bag
      block := fun _ => ⟨?_, G.induceUnivIso.connected_iff.mpr hG, ?_⟩
      cover_edge := fun {_ _} _ => ⟨PUnit.unit, Set.mem_univ _, Set.mem_univ _⟩
      isTree := ?_
      cut_iff := ?_ }
  · exact (Nat.card_congr (Equiv.Set.univ V)).symm ▸ hV
  · intro v
    have hb : Set.BijOn G.induceUnivIso ({v}ᶜ : Set (Set.univ : Set V))
        ({v.val}ᶜ : Set V) := by
      convert G.induceUnivIso.toEquiv.bijective.bijOn_preimage (t := ({v.val}ᶜ : Set V)) using 1
      ext x
      simp [Subtype.ext_iff]
    exact (G.induceUnivIso.induce hb).connected_iff.mpr (h v.val)
  · have he : incidenceGraph bag = starGraph (.inr PUnit.unit) := by
      ext (v | i) (w | j) <;> simp [incidenceGraph, starGraph_adj, bag]
    exact he.symm ▸ isTree_starGraph _
  · intro v
    constructor
    · exact fun hv => (hv (h v)).elim
    · rintro ⟨i, j, hij, _, _⟩ hv
      exact hij (Subsingleton.elim i j)

private theorem nontrivial_of_two_le [Finite V] (h : 2 ≤ Nat.card V) : Nontrivial V := by
  letI := Fintype.ofFinite V
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [← Nat.card_eq_fintype_card]
  exact h

/-- A connected finite graph with at least two vertices admits an induced block
decomposition with a tree as its vertex–block incidence graph. -/
theorem exists_blockIncidence [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 2 ≤ Nat.card V) : Nonempty (BlockIncidence G) := by
  classical
  suffices ∀ n, ∀ (W : Type u) [Finite W] (F : SimpleGraph W),
      Nat.card W = n → 2 ≤ Nat.card W → F.Connected → Nonempty (BlockIncidence F) from
    this _ V G rfl hV hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W inst F hn hw hF
    by_cases ha : ∀ v, (F.induce ({v}ᶜ : Set W)).Connected
    · exact ⟨single hF hw ha⟩
    · push Not at ha
      obtain ⟨v, hv⟩ := ha
      let := nontrivial_of_two_le hw
      obtain ⟨A, B, p, _, he, hA, hB, hAc, hBc, hAlt, hBlt⟩ := exists_cutSplit hF hv
      obtain ⟨L⟩ := ih (Nat.card A) (hn ▸ hAlt) A (F.induce A) rfl hAc hA
      obtain ⟨R⟩ := ih (Nat.card B) (hn ▸ hBlt) B (F.induce B) rfl hBc hB
      let := nontrivial_of_two_le hAc
      let := nontrivial_of_two_le hBc
      exact ⟨he.symm ▸ glue p hA hB L R⟩

/-- Distinct vertices cannot belong together to two different blocks. -/
theorem eq_index_of_mem_pair {G : SimpleGraph V} (D : BlockIncidence G)
    {v w : V} (hvw : v ≠ w) {i j : D.Index}
    (hvi : v ∈ D.bag i) (hwi : w ∈ D.bag i)
    (hvj : v ∈ D.bag j) (hwj : w ∈ D.bag j) : i = j := by
  let via (k : D.Index) (hv : v ∈ D.bag k) (hw : w ∈ D.bag k) :
      (incidenceGraph D.bag).Path (.inl v) (.inl w) := by
    have hvk : (incidenceGraph D.bag).Adj (.inl v) (.inr k) := hv
    have hkw : (incidenceGraph D.bag).Adj (.inr k) (.inl w) := hw
    exact ⟨.cons hvk hkw.toWalk, hkw.isPath_toWalk.cons (by simp [Adj.toWalk, hvw])⟩
  have he := (D.isTree.isAcyclic.subsingleton_path (.inl v) (.inl w)).elim
    (via i hvi hwi) (via j hvj hwj)
  exact Sum.inr.inj (congrArg (fun p => p.val.getVert 1) he)

/-- Every edge is covered by a unique block. -/
theorem existsUnique_block_of_adj {G : SimpleGraph V} (D : BlockIncidence G) {v w : V}
    (h : G.Adj v w) : ∃! i, v ∈ D.bag i ∧ w ∈ D.bag i := by
  obtain ⟨i, hvi, hwi⟩ := D.cover_edge h
  exact ⟨i, ⟨hvi, hwi⟩, fun j hj => D.eq_index_of_mem_pair h.ne hj.1 hj.2 hvi hwi⟩

/-- A vertex is a cut vertex exactly when its node has degree at least two
in the vertex–block incidence tree. -/
theorem cut_iff_two_le_degree {G : SimpleGraph V} (D : BlockIncidence G) (v : V)
    [Fintype ((incidenceGraph D.bag).neighborSet (.inl v))] :
    (¬ (G.induce ({v}ᶜ : Set V)).Connected) ↔
      2 ≤ (incidenceGraph D.bag).degree (.inl v) := by
  change _ ↔ 1 < (incidenceGraph D.bag).degree (.inl v)
  rw [D.cut_iff, ← card_neighborSet_eq_degree, Fintype.one_lt_card_iff]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨⟨.inr i, hi⟩, ⟨.inr j, hj⟩,
      fun h => hij (Sum.inr.inj (congrArg Subtype.val h))⟩
  · rintro ⟨⟨i | i, hi⟩, ⟨j | j, hj⟩, hne⟩
    · exact hi.elim
    · exact hi.elim
    · exact hj.elim
    · exact ⟨i, j, fun h => hne (Subtype.ext (congrArg Sum.inr h)), hi, hj⟩

/-- Delete the incidence edge from vertex `x` to block `i`. -/
def deleteIncidenceEdge {G : SimpleGraph V} (D : BlockIncidence G) (x : V) (i : D.Index) :
    SimpleGraph (V ⊕ D.Index) :=
  (incidenceGraph D.bag).deleteEdges {s(Sum.inl x, Sum.inr i)}

/-- Original vertices in the component of the vertex endpoint. -/
def vertexSide {G : SimpleGraph V} (D : BlockIncidence G) (x : V) (i : D.Index) : Set V :=
  {v | (D.deleteIncidenceEdge x i).Reachable (.inl x) (.inl v)}

/-- Original vertices in the component of the block endpoint, with the root restored. -/
def blockSide {G : SimpleGraph V} (D : BlockIncidence G) (x : V) (i : D.Index) : Set V :=
  insert x {v | (D.deleteIncidenceEdge x i).Reachable (.inr i) (.inl v)}

/-- The induced sides of an incidence edge and their reconstruction in the original graph. -/
structure EdgeSeparation {G : SimpleGraph V} (D : BlockIncidence G) (x : V) (i : D.Index) where
  onePoint : OnePoint (D.vertexSide x i) (D.blockSide x i) V
  left_apply : ∀ v, onePoint.left v = v.val
  right_apply : ∀ v, onePoint.right v = v.val
  root : onePoint.left onePoint.a = x
  cover : D.vertexSide x i ∪ D.blockSide x i = Set.univ
  overlap : D.vertexSide x i ∩ D.blockSide x i = {x}
  vertex_bag_subset : ∀ ⦃j : D.Index⦄,
    (D.deleteIncidenceEdge x i).Reachable (.inl x) (.inr j) → D.bag j ⊆ D.vertexSide x i
  block_bag_subset : ∀ ⦃j : D.Index⦄,
    (D.deleteIncidenceEdge x i).Reachable (.inr i) (.inr j) → D.bag j ⊆ D.blockSide x i
  no_cross : ∀ ⦃v w : V⦄, v ∈ D.vertexSide x i \ D.blockSide x i →
    w ∈ D.blockSide x i \ D.vertexSide x i → ¬ G.Adj v w
  graph_eq : G = onePoint.graph (G.induce (D.vertexSide x i)) (G.induce (D.blockSide x i))
  vertex_connected : (G.induce (D.vertexSide x i)).Connected
  block_connected : (G.induce (D.blockSide x i)).Connected
  vertex_nontrivial : Nontrivial (D.vertexSide x i)
  block_nontrivial : Nontrivial (D.blockSide x i)

/-- Cutting an incidence edge at a cut vertex gives two nontrivial connected induced
subgraphs on the original vertices, glued by the subtype inclusions at that vertex. -/
def edgeSeparation [Finite V] {G : SimpleGraph V} (D : BlockIncidence G) (hG : G.Connected)
    {x : V} {i : D.Index} (hxi : x ∈ D.bag i)
    (hx : ¬ (G.induce ({x}ᶜ : Set V)).Connected) : D.EdgeSeparation x i := by
  classical
  let T := incidenceGraph D.bag
  have he : T.Adj (.inl x) (.inr i) := hxi
  have hb := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic he
  let split := BridgeSplit.ofBridge he hb
  let A := D.vertexSide x i
  let B := D.blockSide x i
  have hxA : x ∈ A := split.source
  have hxB : x ∈ B := Set.mem_insert _ _
  have hsides := BridgeSplit.ofBridge_compl_eq D.isTree.connected he hb
  have memB (v : V) : v ∈ B ↔ v = x ∨ Sum.inl v ∉ split.side := by
    have hv := Set.ext_iff.mp hsides (Sum.inl v)
    exact Set.mem_insert_iff.trans (or_congr Iff.rfl hv.symm)
  have covers (v : V) : v ∈ A ∨ v ∈ B := by
    by_cases hv : v ∈ A
    · exact Or.inl hv
    · exact Or.inr ((memB v).mpr (Or.inr hv))
  have onlyRoot {v : V} (hvA : v ∈ A) (hvB : v ∈ B) : v = x :=
    ((memB v).mp hvB).resolve_right (not_not_intro hvA)
  have bagLeft {j : D.Index} (hj : Sum.inr j ∈ split.side) : D.bag j ⊆ A := by
    intro v hv
    by_contra hn
    have h : T.Adj (.inr j) (.inl v) := hv
    exact Sum.inr_ne_inl ((split.cross hj hn).mp h).1
  have bagRight {j : D.Index} (hj : Sum.inr j ∉ split.side) : D.bag j ⊆ B := by
    intro v hv
    apply (memB v).mpr
    by_cases hvA : v ∈ A
    · have h : T.Adj (.inl v) (.inr j) := hv
      exact Or.inl (Sum.inl.inj ((split.cross hvA hj).mp h).1)
    · exact Or.inr hvA
  have edgeCover {v w : V} (h : G.Adj v w) :
      (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
    obtain ⟨j, hv, hw⟩ := D.cover_edge h
    by_cases hj : Sum.inr j ∈ split.side
    · exact Or.inl ⟨bagLeft hj hv, bagLeft hj hw⟩
    · exact Or.inr ⟨bagRight hj hv, bagRight hj hw⟩
  let p := inducedOnePoint hxA hxB covers (fun {_} => onlyRoot)
  have graph_eq : G = p.graph (G.induce A) (G.induce B) :=
    inducedOnePoint_graph hxA hxB covers (fun {_} => onlyRoot) (fun {_ _} => edgeCover)
  have hfull := (p.graph (G.induce A) (G.induce B)).induceUnivIso.connected_iff.mpr (graph_eq ▸ hG)
  have hA := p.connected_left (G.induce A) (G.induce B) hfull ⟨p.a, Set.mem_univ _⟩
  have hB := p.connected_right (G.induce A) (G.induce B) hfull ⟨p.b, Set.mem_univ _⟩
  rw [Set.preimage_univ] at hA hB
  have nontrivialSide {S : Set V} {j : D.Index} (hsub : D.bag j ⊆ S) : Nontrivial S := by
    let := nontrivial_of_two_le (D.block j).card
    exact (Set.inclusion_injective hsub).nontrivial
  have vertexNontrivial : Nontrivial A := by
    obtain ⟨j, k, hjk, hj, hk⟩ := (D.cut_iff x).mp hx
    have hother : ∃ j, j ≠ i ∧ x ∈ D.bag j := by
      by_cases hji : j = i
      · exact ⟨k, fun hki => hjk (hji.trans hki.symm), hk⟩
      · exact ⟨j, hji, hj⟩
    obtain ⟨l, hli, hxl⟩ := hother
    apply nontrivialSide (j := l)
    apply bagLeft
    by_contra hl
    have h : T.Adj (.inl x) (.inr l) := hxl
    exact hli (Sum.inr.inj ((split.cross split.source hl).mp h).2)
  refine
    { onePoint := p
      left_apply := fun _ => rfl
      right_apply := fun _ => rfl
      root := rfl
      cover := Set.eq_univ_of_forall covers
      overlap := ?_
      vertex_bag_subset := fun {_} hj => bagLeft hj
      block_bag_subset := fun {j} hj => bagRight ((Set.ext_iff.mp hsides (.inr j)).mpr hj)
      no_cross := ?_
      graph_eq := graph_eq
      vertex_connected := (G.induce A).induceUnivIso.connected_iff.mp hA
      block_connected := (G.induce B).induceUnivIso.connected_iff.mp hB
      vertex_nontrivial := vertexNontrivial
      block_nontrivial := nontrivialSide (bagRight split.target) }
  · ext v
    exact ⟨fun hv => onlyRoot hv.1 hv.2, fun hv => by
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact ⟨hxA, hxB⟩⟩
  · intro v w hv hw he
    rcases edgeCover he with h | h
    · exact hw.2 h.2
    · exact hv.2 h.1

/-- An inner block contains at least two cut vertices. -/
def IsInnerBlock {G : SimpleGraph V} (D : BlockIncidence G) (i : D.Index) : Prop :=
  ∃ v w, v ≠ w ∧ v ∈ D.bag i ∧ w ∈ D.bag i ∧ InTwoBags D.bag v ∧ InTwoBags D.bag w

/-- A leaf block attached at the specified cut vertex. -/
def IsLeafAt {G : SimpleGraph V} (D : BlockIncidence G) (r : V) (i : D.Index) : Prop :=
  r ∈ D.bag i ∧ ¬ D.IsInnerBlock i

private theorem IsLeafAt.not_cut_other {G : SimpleGraph V} {D : BlockIncidence G}
    {r v : V} {i : D.Index} (hi : D.IsLeafAt r i) (hr : InTwoBags D.bag r)
    (hv : v ∈ D.bag i) (hne : v ≠ r) : ¬ InTwoBags D.bag v :=
  fun hc => hi.2 ⟨r, v, hne.symm, hi.1, hv, hr, hc⟩

private theorem IsLeafAt.unique_bag_other {G : SimpleGraph V} {D : BlockIncidence G}
    {r v : V} {i j : D.Index} (hi : D.IsLeafAt r i) (hr : InTwoBags D.bag r)
    (hv : v ∈ D.bag i) (hne : v ≠ r) (hvj : v ∈ D.bag j) : j = i := by
  by_contra hij
  exact hi.not_cut_other hr hv hne ⟨j, i, hij, hvj, hv⟩

/-- The union of the leaf blocks at a cut vertex, with the root included even
when there are no such blocks. -/
def flower {G : SimpleGraph V} (D : BlockIncidence G) (r : V) : Set V :=
  insert r {v | ∃ i, D.IsLeafAt r i ∧ v ∈ D.bag i}

/-- The graph left after removing the nonroot vertices of the flower. -/
def flowerOutside {G : SimpleGraph V} (D : BlockIncidence G) (r : V) : Set V :=
  insert r (D.flower r)ᶜ

/-- The induced flower and its complement, joined at the cut vertex. -/
structure FlowerSeparation {G : SimpleGraph V} (D : BlockIncidence G) (r : V) where
  onePoint : OnePoint (D.flowerOutside r) (D.flower r) V
  root : onePoint.left onePoint.a = r
  flowerRoot : onePoint.b.val = r
  graph_eq : G = onePoint.graph (G.induce (D.flowerOutside r)) (G.induce (D.flower r))
  outside_connected : (G.induce (D.flowerOutside r)).Connected
  flower_connected : (G.induce (D.flower r)).Connected
  outside_nontrivial : Nontrivial (D.flowerOutside r)
  flower_nontrivial : Nontrivial (D.flower r)
  delete_flower_other : ∀ v : D.flower r, v ≠ onePoint.b →
    ((G.induce (D.flower r)).induce ({v}ᶜ : Set (D.flower r))).Connected

/-- A cut incident to both an inner block and a leaf block splits off its full
flower. Every nonroot vertex in the removed piece has connected deletion. -/
def flowerSeparation [Finite V] {G : SimpleGraph V} (D : BlockIncidence G) (hG : G.Connected)
    {r : V} (hr : InTwoBags D.bag r)
    (hinner : ∃ i, r ∈ D.bag i ∧ D.IsInnerBlock i) (hleaf : ∃ i, D.IsLeafAt r i) :
    D.FlowerSeparation r := by
  classical
  let A := D.flowerOutside r
  let B := D.flower r
  have hrA : r ∈ A := Set.mem_insert _ _
  have hrB : r ∈ B := Set.mem_insert _ _
  have covers (v : V) : v ∈ A ∨ v ∈ B := by
    by_cases hv : v ∈ B
    · exact Or.inr hv
    · exact Or.inl (Set.mem_insert_of_mem _ hv)
  have onlyRoot {v : V} (hvA : v ∈ A) (hvB : v ∈ B) : v = r :=
    (Set.mem_insert_iff.mp hvA).resolve_right (not_not_intro hvB)
  have adjB {v w : V} (hv : v ∈ B) (hne : v ≠ r) (h : G.Adj v w) : w ∈ B := by
    obtain ⟨i, hi, hv⟩ := (Set.mem_insert_iff.mp hv).resolve_left hne
    obtain ⟨j, hvj, hwj⟩ := D.cover_edge h
    have hji := hi.unique_bag_other hr hv hne hvj
    exact Set.mem_insert_of_mem _ ⟨i, hi, hji ▸ hwj⟩
  have edgeCover {v w : V} (h : G.Adj v w) :
      (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
    by_cases hv : v ∈ A
    · by_cases hw : w ∈ A
      · exact Or.inl ⟨hv, hw⟩
      · have hwB := (covers w).resolve_left hw
        exact Or.inr ⟨adjB hwB (fun he => hw (he.symm ▸ hrA)) h.symm, hwB⟩
    · have hvB := (covers v).resolve_left hv
      exact Or.inr ⟨hvB, adjB hvB (fun he => hv (he.symm ▸ hrA)) h⟩
  let seam := inducedOnePoint hrA hrB covers (fun {_} => onlyRoot)
  have hgraph : G = seam.graph (G.induce A) (G.induce B) :=
    inducedOnePoint_graph hrA hrB covers (fun {_} => onlyRoot) (fun {_ _} => edgeCover)
  have hfull := (seam.graph (G.induce A) (G.induce B)).induceUnivIso.connected_iff.mpr
    (hgraph ▸ hG)
  have hA := seam.connected_left (G.induce A) (G.induce B) hfull ⟨seam.a, Set.mem_univ _⟩
  have hB := seam.connected_right (G.induce A) (G.induce B) hfull ⟨seam.b, Set.mem_univ _⟩
  rw [Set.preimage_univ] at hA hB
  have hAc := (G.induce A).induceUnivIso.connected_iff.mp hA
  have hBc := (G.induce B).induceUnivIso.connected_iff.mp hB
  have nontrivial_of_bag {S : Set V} {i : D.Index} (hsub : D.bag i ⊆ S) : Nontrivial S := by
    let := nontrivial_of_two_le (D.block i).card
    exact (Set.inclusion_injective hsub).nontrivial
  have hAnt : Nontrivial A := by
    obtain ⟨i, _, hi⟩ := hinner
    apply nontrivial_of_bag (i := i)
    intro v hv
    by_cases he : v = r
    · exact he.symm ▸ hrA
    · apply Set.mem_insert_of_mem
      intro hvB
      obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hvB).resolve_left he
      exact hj.2 ((hj.unique_bag_other hr hvj he hv) ▸ hi)
  have hBnt : Nontrivial B := by
    obtain ⟨i, hi⟩ := hleaf
    exact nontrivial_of_bag (i := i) (fun _ hv => Set.mem_insert_of_mem _ ⟨i, hi, hv⟩)
  refine ⟨seam, rfl, rfl, hgraph, hAc, hBc, hAnt, hBnt, ?_⟩
  let := hAnt
  let := hBnt
  intro v hv
  have hv' : v.val ≠ r := fun he => hv (Subtype.ext he)
  obtain ⟨i, hi, hvi⟩ := (Set.mem_insert_iff.mp v.property).resolve_left hv'
  have hnot := mt (D.cut_iff v.val).mp (hi.not_cut_other hr hvi hv')
  have hcut := seam.swap.cut_left_iff (G.induce B) (G.induce A) hAc v
  rw [seam.swap_graph, ← hgraph] at hcut
  exact not_not.mp (fun hd => hnot (hcut.mpr (Or.inl hd)))

private def flowerUnion {G : SimpleGraph V} (D : BlockIncidence G) (r : V)
    (I : Finset {i // D.IsLeafAt r i}) : Set V :=
  insert r {v | ∃ i ∈ I, v ∈ D.bag i.val}

private theorem flowerUnion_counts [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r)
    (I : Finset {i // D.IsLeafAt r i}) :
    let F := D.flowerUnion r I
    let root : F := ⟨r, Set.mem_insert _ _⟩
    Nat.card F = (∑ i ∈ I, (Nat.card (D.bag i.val) - 1)) + 1 ∧
      rootedCount (G.induce F) root =
        ∏ i ∈ I, rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩ ∧
      connectedSetsCard (G.induce F) (fun S => root ∉ S) =
        ∑ i ∈ I, connectedSetsCard (G.induce (D.bag i.val)) (fun S => ⟨r, i.property.1⟩ ∉ S) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    let F := D.flowerUnion r ∅
    let root : F := ⟨r, Set.mem_insert _ _⟩
    have hsub : Subsingleton F := by
      refine ⟨fun v w => Subtype.ext ?_⟩
      have hv : v.val = r := by simpa [F, flowerUnion] using v.property
      have hw : w.val = r := by simpa [F, flowerUnion] using w.property
      exact hv.trans hw.symm
    let := hsub
    let : Nonempty F := ⟨root⟩
    change Nat.card F = _ ∧ rootedCount (G.induce F) root = _ ∧
      connectedSetsCard (G.induce F) (fun S => root ∉ S) = _
    rw [Finset.sum_empty, Finset.prod_empty, Finset.sum_empty, zero_add]
    refine ⟨Nat.card_unique, ?_, ?_⟩
    · unfold rootedCount connectedSetsCard
      have hsets : Unique (UnicyclicMinimization.ConnectedSets (G.induce F)
          (fun S => root ∈ S)) := by
        refine ⟨⟨⟨Set.univ, ?_, Set.mem_univ _⟩⟩, ?_⟩
        · exact ⟨fun x y => (Subsingleton.elim x y) ▸ Reachable.rfl⟩
        · intro S
          apply Subtype.ext
          exact Set.eq_univ_of_forall fun v => (Subsingleton.elim root v) ▸ S.property.2
      let := hsets
      exact Nat.card_unique
    · unfold connectedSetsCard
      apply Nat.card_eq_zero.mpr
      refine Or.inl ⟨fun ⟨S, hconn, hroot⟩ => ?_⟩
      obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
      exact hroot ((Subsingleton.elim v root) ▸ hv)
  | @insert i I hi ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    let A := D.flowerUnion r I
    let B := D.bag i.val
    let X := D.flowerUnion r (insert i I)
    have hA : A ⊆ X := by
      intro v hv
      rcases Set.mem_insert_iff.mp hv with he | ⟨j, hj, hvj⟩
      · exact he.symm ▸ Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨j, Finset.mem_insert_of_mem hj, hvj⟩
    have hB : B ⊆ X := fun _ h => Set.mem_insert_of_mem _ ⟨i, Finset.mem_insert_self _ _, h⟩
    have cover (v : X) : v.val ∈ A ∨ v.val ∈ B := by
      rcases Set.mem_insert_iff.mp v.property with he | ⟨j, hj, hvj⟩
      · exact Or.inl (he.symm ▸ Set.mem_insert _ _)
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inr hvj
        · exact Or.inl (Set.mem_insert_of_mem _ ⟨j, hj, hvj⟩)
    have onlyRoot {v : V} (hvA : v ∈ A) (hvB : v ∈ B) : v = r := by
      by_contra hne
      obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hvA).resolve_left hne
      have hji := i.property.unique_bag_other hr hvB hne hvj
      exact hi (Subtype.ext hji ▸ hj)
    let seam : OnePoint A B X :=
      { left := ⟨Set.inclusion hA, Set.inclusion_injective hA⟩
        right := ⟨Set.inclusion hB, Set.inclusion_injective hB⟩
        a := ⟨r, Set.mem_insert _ _⟩
        b := ⟨r, i.property.1⟩
        identify := by
          intro a b
          constructor
          · intro he
            have he' := congrArg Subtype.val he
            have ha := onlyRoot a.property (he'.symm ▸ b.property)
            exact ⟨Subtype.ext ha, Subtype.ext (he'.symm.trans ha)⟩
          · rintro ⟨rfl, rfl⟩
            rfl
        cover := fun v => (cover v).imp (fun hv => ⟨⟨v.val, hv⟩, rfl⟩)
          (fun hv => ⟨⟨v.val, hv⟩, rfl⟩) }
    have adjB {v w : X} (hv : v.val ∈ B) (hne : v.val ≠ r) (hadj : G.Adj v.val w.val) :
        w.val ∈ B := by
      obtain ⟨j, hvj, hwj⟩ := D.cover_edge hadj
      change w.val ∈ D.bag i.val
      exact (i.property.unique_bag_other hr hv hne hvj) ▸ hwj
    have hgraph : G.induce X = seam.graph (G.induce A) (G.induce B) := by
      ext v w
      change G.Adj v.val w.val ↔ ((G.induce A).map seam.left).Adj v w ∨
        ((G.induce B).map seam.right).Adj v w
      rw [map_adj, map_adj]
      constructor
      · intro h
        by_cases hv : v.val ∈ A
        · by_cases hw : w.val ∈ A
          · exact Or.inl ⟨⟨v.val, hv⟩, ⟨w.val, hw⟩, h, rfl, rfl⟩
          · have hwB := (cover w).resolve_left hw
            have hne : w.val ≠ r := fun he => hw (he.symm ▸ Set.mem_insert _ _)
            exact Or.inr ⟨⟨v.val, adjB hwB hne h.symm⟩, ⟨w.val, hwB⟩, h, rfl, rfl⟩
        · have hvB := (cover v).resolve_left hv
          have hne : v.val ≠ r := fun he => hv (he.symm ▸ Set.mem_insert _ _)
          exact Or.inr ⟨⟨v.val, hvB⟩, ⟨w.val, adjB hvB hne h⟩, h, rfl, rfl⟩
      · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
        · exact hab
        · exact hab
    have hc := onePoint_card seam
    have hsize : 2 ≤ Nat.card B := (D.block i.val).card
    have hmass := ih.1
    change Nat.card A = _ at hmass
    change _ + 1 = Nat.card A + Nat.card B at hc
    have hroot := seam.rootedCount_root (G.induce A) (G.induce B)
    have htotal := seam.connectedSetCount_graph (G.induce A) (G.induce B)
    rw [← hgraph] at hroot htotal
    change Nat.card X = _ ∧ rootedCount (G.induce X) (seam.left seam.a) = _ ∧
      connectedSetsCard (G.induce X) (fun S => seam.left seam.a ∉ S) = _
    refine ⟨?_, ?_, ?_⟩
    · change Nat.card X = (Nat.card B - 1) +
        (∑ k ∈ I, (Nat.card (D.bag k.val) - 1)) + 1
      rw [hmass] at hc
      omega
    · rw [hroot]
      exact (congrArg (· * _) ih.2.1).trans (Nat.mul_comm _ _)
    · rw [UnicyclicMinimization.connectedSetCount_eq,
        UnicyclicMinimization.connectedSetsCard_partition _ _ (fun S => seam.left seam.a ∈ S)]
        at htotal
      have h₁ := UnicyclicMinimization.connectedSetsCard_congr (G := G.induce X)
        (P := fun S => True ∧ seam.left seam.a ∈ S) (Q := fun S => seam.left seam.a ∈ S)
        (fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩)
      have h₂ := UnicyclicMinimization.connectedSetsCard_congr (G := G.induce X)
        (P := fun S => True ∧ seam.left seam.a ∉ S) (Q := fun S => seam.left seam.a ∉ S)
        (fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩)
      rw [h₁, h₂, ← rootedCount, hroot] at htotal
      change _ + connectedSetsCard (G.induce X) _ =
        _ + connectedSetsCard (G.induce A) _ + connectedSetsCard (G.induce B) _ at htotal
      have havoid := Nat.add_left_cancel (htotal.trans (Nat.add_assoc _ _ _))
      rw [havoid]
      exact (congrArg (· + _) ih.2.2).trans (Nat.add_comm _ _)

/-- The mass, rooted count and root-avoiding count of the actual induced flower
are the sum of masses, product of rooted counts and sum of avoiding counts
of its incident leaf blocks. -/
theorem flower_counts [Finite V] {G : SimpleGraph V} (D : BlockIncidence G) {r : V}
    (hr : InTwoBags D.bag r) [Fintype {i // D.IsLeafAt r i}] :
    let root : D.flower r := ⟨r, Set.mem_insert _ _⟩
    Nat.card (D.flower r) =
        (∑ i : {i // D.IsLeafAt r i}, (Nat.card (D.bag i.val) - 1)) + 1 ∧
      rootedCount (G.induce (D.flower r)) root =
        ∏ i : {i // D.IsLeafAt r i}, rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩ ∧
      connectedSetsCard (G.induce (D.flower r)) (fun S => root ∉ S) =
        ∑ i : {i // D.IsLeafAt r i},
          connectedSetsCard (G.induce (D.bag i.val)) (fun S => ⟨r, i.property.1⟩ ∉ S) := by
  classical
  have he : D.flowerUnion r Finset.univ = D.flower r := by
    apply congrArg (insert r)
    ext v
    exact ⟨fun ⟨i, _, hv⟩ => ⟨i.val, i.property, hv⟩,
      fun ⟨i, hi, hv⟩ => ⟨⟨i, hi⟩, Finset.mem_univ _, hv⟩⟩
  have counts (S : Set V) (hS : r ∈ S) (heS : D.flowerUnion r Finset.univ = S) :
      let root : S := ⟨r, hS⟩
      Nat.card S =
          (∑ i : {i // D.IsLeafAt r i}, (Nat.card (D.bag i.val) - 1)) + 1 ∧
        rootedCount (G.induce S) root =
          ∏ i : {i // D.IsLeafAt r i},
            rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩ ∧
        connectedSetsCard (G.induce S) (fun T => root ∉ T) =
          ∑ i : {i // D.IsLeafAt r i},
            connectedSetsCard (G.induce (D.bag i.val)) (fun T => ⟨r, i.property.1⟩ ∉ T) := by
    subst S
    exact D.flowerUnion_counts hr Finset.univ
  exact counts _ _ he

/-- The core consists of the cut vertices and the inner blocks. -/
def coreNodes {G : SimpleGraph V} (D : BlockIncidence G) : Set (V ⊕ D.Index)
  | .inl v => InTwoBags D.bag v
  | .inr i => D.IsInnerBlock i

private def cutAndBlockNodes {G : SimpleGraph V} (D : BlockIncidence G) : Set (V ⊕ D.Index)
  | .inl v => InTwoBags D.bag v
  | .inr _ => True

/-- Removing the noncut vertices and then the blocks with at most one cut
preserves the tree on the remaining nodes, provided there is a cut vertex. -/
theorem core_isTree {G : SimpleGraph V} (D : BlockIncidence G) {x : V}
    (hx : InTwoBags D.bag x) : ((incidenceGraph D.bag).induce D.coreNodes).IsTree := by
  classical
  let T := incidenceGraph D.bag
  let S := D.cutAndBlockNodes
  let K : Set S := Subtype.val ⁻¹' D.coreNodes
  have hS : (T.induce S).Preconnected := by
    apply D.isTree.connected.preconnected.induce_of_degree_eq_one
    rintro (v | i) hv
    · rintro (w | j) hw (z | k) hz
      · exact hw.elim
      · exact hw.elim
      · exact hz.elim
      · apply congrArg Sum.inr
        by_contra hne
        exact hv ⟨j, k, hne, hw, hz⟩
    · exact (hv trivial).elim
  have hK : ((T.induce S).induce K).Preconnected := by
    apply hS.induce_of_degree_eq_one
    rintro ⟨v | i, hv⟩ hn
    · exact (hn hv).elim
    · rintro ⟨v | j, hv⟩ hvAdj ⟨w | k, hw⟩ hwAdj
      · apply Subtype.ext
        apply congrArg Sum.inl
        by_contra hne
        exact hn ⟨v, w, hne, hvAdj, hwAdj, hv, hw⟩
      · exact hwAdj.elim
      · exact hvAdj.elim
      · exact hvAdj.elim
  have hsub : D.coreNodes ⊆ S := by
    rintro (v | i) h
    · exact h
    · trivial
  let e : (T.induce S).induce K ≃g T.induce D.coreNodes :=
    { toEquiv := Equiv.subtypeSubtypeEquivSubtype (fun {_} h => hsub h)
      map_rel_iff' := by
        intro a b
        rfl }
  let : Nonempty K := ⟨⟨⟨.inl x, hx⟩, hx⟩⟩
  have hconn : ((T.induce S).induce K).Connected := ⟨hK⟩
  exact ⟨e.connected_iff.mp hconn, D.isTree.isAcyclic.induce _⟩

end BlockIncidence

end D5.S3.Combinatorics.Graph
