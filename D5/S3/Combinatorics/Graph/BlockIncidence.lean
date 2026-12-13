/- GID: D5/S3/Combinatorics/Graph/BlockIncidence
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Induced blocks and the incidence tree of a finite connected graph. -/

import D5.S3.Combinatorics.Graph.Brooks.Cuts
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.BridgeLocalization
import Mathlib.Combinatorics.SimpleGraph.Hasse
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

section SectorProjection

variable {G : SimpleGraph V} (D : BlockIncidence G)
variable {x : V} {i : D.Index}

/-- The core retains exactly the deleted-edge reachability of its nodes. -/
theorem core_delete_reachable_iff
    (hx : InTwoBags D.bag x) (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    (a b : D.coreNodes) :
    (((incidenceGraph D.bag).induce D.coreNodes).deleteEdges
        {s(⟨.inl x, hx⟩, ⟨.inr i, hi⟩)}).Reachable a b ↔
      (D.deleteIncidenceEdge x i).Reachable a.val b.val := by
  let H := (incidenceGraph D.bag).induce D.coreNodes
  let u : D.coreNodes := ⟨.inl x, hx⟩
  let v : D.coreNodes := ⟨.inr i, hi⟩
  let K := H.deleteEdges {s(u, v)}
  have huv : H.Adj u v := hxi
  have hb := isAcyclic_iff_forall_adj_isBridge.mp (D.core_isTree hx).isAcyclic huv
  have hb' := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic
    (show (incidenceGraph D.bag).Adj u.val v.val from hxi)
  let f : K →g D.deleteIncidenceEdge x i :=
    ⟨Subtype.val, fun {p q} hpq => by
      obtain ⟨hpq, hdel⟩ := deleteEdges_adj.mp hpq
      refine deleteEdges_adj.mpr ⟨hpq, fun he => hdel ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
      · exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
          (Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩))
      · exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
          (Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩))⟩
  change K.Reachable a b ↔ _
  refine ⟨fun h => h.map f, fun h => ?_⟩
  have split (w : D.coreNodes) : K.Reachable u w ∨ K.Reachable v w := by
    by_cases hw : K.Reachable u w
    · exact Or.inl hw
    · exact Or.inr ((Set.ext_iff.mp
        (BridgeSplit.ofBridge_compl_eq (D.core_isTree hx).connected huv hb) w).mp hw)
  rcases split a with ha | ha <;> rcases split b with hb₁ | hb₁
  · exact ha.symm.trans hb₁
  · exact (isBridge_iff.mp hb' ((ha.map f).trans (h.trans (hb₁.map f).symm))).elim
  · exact (isBridge_iff.mp hb' ((hb₁.map f).trans (h.symm.trans (ha.map f).symm))).elim
  · exact ha.symm.trans hb₁

/-- Project a component of a deleted incidence edge onto original vertices,
retaining the vertex of attachment. -/
def sectorVertices (x : V) (i : D.Index) (a : V ⊕ D.Index) : Set V :=
  insert x {w | (D.deleteIncidenceEdge x i).Reachable a (.inl w)}

theorem sectorVertices_cut_eq_vertexSide :
    D.sectorVertices x i (.inl x) = D.vertexSide x i := by
  ext w
  change (w = x ∨ (D.deleteIncidenceEdge x i).Reachable (.inl x) (.inl w)) ↔ _
  exact ⟨fun h => h.elim (fun e => e.symm ▸ Reachable.rfl) id, Or.inr⟩

private theorem reachable_bag_of_mem {a : V ⊕ D.Index} {v : V} {j : D.Index}
    (hv : (D.deleteIncidenceEdge x i).Reachable a (.inl v))
    (hvj : v ∈ D.bag j) (h : v ≠ x ∨ j ≠ i) :
    (D.deleteIncidenceEdge x i).Reachable a (.inr j) := by
  apply hv.trans
  apply Adj.reachable
  refine deleteEdges_adj.mpr ⟨hvj, fun he => ?_⟩
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with he | he
  · exact h.elim (fun hn => hn (Sum.inl.inj he.1)) (fun hn => hn (Sum.inr.inj he.2))
  · exact Sum.inl_ne_inr he.1

private theorem reachable_vertex_of_mem {a : V ⊕ D.Index} {v : V} {j : D.Index}
    (hj : (D.deleteIncidenceEdge x i).Reachable a (.inr j))
    (hvj : v ∈ D.bag j) (h : v ≠ x ∨ j ≠ i) :
    (D.deleteIncidenceEdge x i).Reachable a (.inl v) := by
  have he : (D.deleteIncidenceEdge x i).Reachable (.inl v) (.inr j) :=
    D.reachable_bag_of_mem Reachable.rfl hvj h
  exact hj.trans he.symm

private theorem bag_subset_sectorVertices {a : V ⊕ D.Index} {j : D.Index}
    (hj : (D.deleteIncidenceEdge x i).Reachable a (.inr j)) :
    D.bag j ⊆ D.sectorVertices x i a := by
  intro v hv
  by_cases h : v = x
  · exact Set.mem_insert_iff.mpr (Or.inl h)
  · exact Set.mem_insert_iff.mpr (Or.inr (D.reachable_vertex_of_mem hj hv (Or.inl h)))

private theorem exists_cut_mem_bag (hx : InTwoBags D.bag x) (j : D.Index) :
    ∃ v, InTwoBags D.bag v ∧ v ∈ D.bag j := by
  by_contra! h
  have hstay : ∀ ⦃b c : V ⊕ D.Index⦄, (incidenceGraph D.bag).Adj b c →
      (b = .inr j ∨ ∃ v ∈ D.bag j, b = .inl v) →
      (c = .inr j ∨ ∃ v ∈ D.bag j, c = .inl v) := by
    rintro b c hbc (rfl | ⟨v, hv, rfl⟩)
    · rcases c with w | k
      · exact Or.inr ⟨w, hbc, rfl⟩
      · exact hbc.elim
    · rcases c with w | k
      · exact hbc.elim
      · exact Or.inl (congrArg Sum.inr (by
          by_contra hne
          exact h v ⟨k, j, hne, hbc, hv⟩ hv))
  have stays {b : V ⊕ D.Index} (hr : Relation.ReflTransGen (incidenceGraph D.bag).Adj (.inr j) b) :
      b = .inr j ∨ ∃ v ∈ D.bag j, b = .inl v := by
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ e ih => exact hstay e ih
  rcases stays ((reachable_iff_reflTransGen _ _).mp (D.isTree.connected (.inr j) (.inl x))) with
    hne | ⟨v, hv, he⟩
  · exact Sum.inl_ne_inr hne
  · exact h v (Sum.inl.inj he ▸ hx) hv

/-- In a component whose inner bags contain only cut vertices and whose leaf
bags attach at a single terminal cut, the only vertices away from the
attachment are sector cuts and vertices of the terminal flower. -/
theorem sectorVertices_eq_cuts_union_flower [Finite V] (hG : G.Connected)
    {a : V ⊕ D.Index} {t : V} (hx : InTwoBags D.bag x)
    (hi : D.IsInnerBlock i) (ht : InTwoBags D.bag t)
    (ht' : (D.deleteIncidenceEdge x i).Reachable a (.inl t))
    (hinner : ∀ j, (D.deleteIncidenceEdge x i).Reachable a (.inr j) →
      D.IsInnerBlock j → ∀ v ∈ D.bag j, InTwoBags D.bag v)
    (hleaf : ∀ v j, InTwoBags D.bag v → D.IsLeafAt v j →
      (D.deleteIncidenceEdge x i).Reachable a (.inl v) → v = t) :
    D.sectorVertices x i a =
      insert x ({v | InTwoBags D.bag v ∧
        (D.deleteIncidenceEdge x i).Reachable a (.inl v)} ∪ D.flower t) := by
  ext v
  by_cases hvx : v = x
  · subst v
    simp [sectorVertices]
  simp only [sectorVertices, Set.mem_insert_iff, hvx, false_or, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · intro hv
    by_cases hcut : InTwoBags D.bag v
    · exact Or.inl ⟨hcut, hv⟩
    · have hnt : Nontrivial V := by
        obtain ⟨k, l, hkl, hxk, hxl⟩ := hx
        let := nontrivial_of_two_le (D.block k).card
        exact Subtype.val_injective.nontrivial (α := D.bag k)
      let := hnt
      obtain ⟨j, hvj⟩ := D.vertex_mem_bag hG v
      have hj := D.reachable_bag_of_mem hv hvj (Or.inl hvx)
      have hnj : ¬ D.IsInnerBlock j := fun hh => hcut (hinner j hj hh v hvj)
      obtain ⟨w, hw, hwj⟩ := D.exists_cut_mem_bag hx j
      have hji : j ≠ i := fun he => hnj (he.symm ▸ hi)
      have hw' := D.reachable_vertex_of_mem hj hwj (Or.inr hji)
      have hwt := hleaf w j hw ⟨hwj, hnj⟩ hw'
      exact Or.inr (Set.mem_insert_of_mem _ ⟨j, ⟨hwt ▸ hwj, hnj⟩, hvj⟩)
  · rintro (⟨_, hv⟩ | hv)
    · exact hv
    · rcases Set.mem_insert_iff.mp hv with rfl | ⟨j, hj, hvj⟩
      · exact ht'
      · have hji : j ≠ i := fun he => hj.2 (he.symm ▸ hi)
        have hj' := D.reachable_bag_of_mem ht' hj.1 (Or.inr hji)
        exact D.reachable_vertex_of_mem hj' hvj (Or.inl hvx)

/-- Every edge incident to an exclusive flower vertex lies in its leaf bag. -/
theorem flower_adj_mem {t v w : V} (ht : InTwoBags D.bag t)
    (hv : v ∈ D.flower t) (hne : v ≠ t) (ha : G.Adj v w) :
    w ∈ D.flower t := by
  obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hv).resolve_left hne
  obtain ⟨k, hvk, hwk⟩ := D.cover_edge ha
  have hkj := hj.unique_bag_other ht hvj hne hvk
  exact Set.mem_insert_of_mem _ ⟨j, hj, hkj ▸ hwk⟩

/-- The edges of a projected sector are exactly the flower edges and the
edges carried by its inner bags, when those bags are two-vertex edges
and all its leaf bags attach at the terminal cut. -/
theorem sector_adj_iff {a : V ⊕ D.Index} {t v w : V}
    (hx : InTwoBags D.bag x) (hi : D.IsInnerBlock i)
    (hv : v ∈ D.sectorVertices x i a) (hw : w ∈ D.sectorVertices x i a)
    (hinner : ∀ j, (D.deleteIncidenceEdge x i).Reachable a (.inr j) →
      D.IsInnerBlock j → ∀ v w, v ∈ D.bag j → w ∈ D.bag j → v ≠ w → G.Adj v w)
    (hleaf : ∀ v j, InTwoBags D.bag v → D.IsLeafAt v j →
      (D.deleteIncidenceEdge x i).Reachable a (.inl v) → v = t) :
    G.Adj v w ↔ (G.Adj v w ∧ v ∈ D.flower t ∧ w ∈ D.flower t) ∨
      (v ≠ w ∧ ∃ j, (D.deleteIncidenceEdge x i).Reachable a (.inr j) ∧
        D.IsInnerBlock j ∧ v ∈ D.bag j ∧ w ∈ D.bag j) := by
  classical
  constructor
  · intro ha
    obtain ⟨j, hvj, hwj⟩ := D.cover_edge ha
    have hj : (D.deleteIncidenceEdge x i).Reachable a (.inr j) := by
      by_cases hvx : v = x
      · have hwx : w ≠ x := hvx ▸ ha.ne.symm
        exact D.reachable_bag_of_mem ((Set.mem_insert_iff.mp hw).resolve_left hwx) hwj (Or.inl hwx)
      · exact D.reachable_bag_of_mem ((Set.mem_insert_iff.mp hv).resolve_left hvx) hvj (Or.inl hvx)
    by_cases hji : D.IsInnerBlock j
    · exact Or.inr ⟨ha.ne, j, hj, hji, hvj, hwj⟩
    · obtain ⟨r, hr, hrj⟩ := D.exists_cut_mem_bag hx j
      have hne : j ≠ i := fun h => hji (h.symm ▸ hi)
      have he := hleaf r j hr ⟨hrj, hji⟩ (D.reachable_vertex_of_mem hj hrj (Or.inr hne))
      have hf : D.IsLeafAt t j := ⟨he ▸ hrj, hji⟩
      exact Or.inl ⟨ha, Set.mem_insert_of_mem _ ⟨j, hf, hvj⟩, Set.mem_insert_of_mem _ ⟨j, hf, hwj⟩⟩
  · rintro (⟨ha, _, _⟩ | ⟨hne, j, hj, hji, hvj, hwj⟩)
    · exact ha
    · exact hinner j hj hji v w hvj hwj hne

private theorem path_entry_eq_end {n : ℕ} (r : Fin (n + 1))
    (h : ((pathGraph (n + 1)).neighborSet r).ncard ≤ 1) :
    r = 0 ∨ r = Fin.last n := by
  by_contra! hn
  have h₀ : r.val ≠ 0 := fun h => hn.1 (Fin.ext h)
  have hn' : r.val ≠ n := fun h => hn.2 (Fin.ext h)
  let a : Fin (n + 1) := ⟨r.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨r.val + 1, by omega⟩
  have ha : a ∈ (pathGraph (n + 1)).neighborSet r := pathGraph_adj.mpr (Or.inr (by
    change r.val - 1 + 1 = r.val
    omega))
  have hb : b ∈ (pathGraph (n + 1)).neighborSet r := pathGraph_adj.mpr (Or.inl rfl)
  have hab : a ≠ b := by
    intro he
    have hv : r.val - 1 = r.val + 1 := congrArg Fin.val he
    omega
  have hpair : ({a, b} : Set (Fin (n + 1))) ⊆ (pathGraph (n + 1)).neighborSet r := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ha
    · exact (Set.mem_singleton_iff.mp hz).symm ▸ hb
  have htwo := Set.ncard_le_ncard hpair (Set.toFinite _)
  rw [Set.ncard_pair hab] at htwo
  omega

private def reversePath (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    simp only [pathGraph_adj, Fin.revPerm_apply, Fin.val_rev]
    have ha := a.isLt
    have hb := b.isLt
    omega

/-- A path isomorphism with a distinguished vertex of degree at most one
can be oriented with that vertex first, including a singleton path. -/
theorem exists_path_iso_at_zero {W : Type*} [Finite W] {H : SimpleGraph W} {r : W} {n : ℕ}
    (e : pathGraph (n + 1) ≃g H) (hr : (H.neighborSet r).ncard ≤ 1) :
    ∃ f : pathGraph (n + 1) ≃g H, f 0 = r := by
  have h : ((pathGraph (n + 1)).neighborSet (e.symm r)).ncard ≤ 1 := by
    refine (Set.ncard_le_ncard_of_injOn e (fun y hy => ?_) e.injective.injOn).trans hr
    change H.Adj r (e y)
    rw [← e.apply_symm_apply r]
    exact e.map_rel_iff.mpr hy
  rcases path_entry_eq_end (e.symm r) h with h₀ | hn
  · exact ⟨e, h₀ ▸ e.apply_symm_apply r⟩
  · refine ⟨(reversePath (n + 1)).trans e, ?_⟩
    change e (Fin.rev 0) = r
    rw [show Fin.rev (0 : Fin (n + 1)) = Fin.last n from Fin.ext (by simp), ← hn]
    exact e.apply_symm_apply r

/-- The child component of a deleted edge of the induced core. -/
def outwardCore (b c : D.coreNodes) : Set D.coreNodes :=
  {z | (((incidenceGraph D.bag).induce D.coreNodes).deleteEdges {s(b, c)}).Reachable c z}

private theorem parent_not_mem_outwardCore {b c : D.coreNodes}
    (hT : ((incidenceGraph D.bag).induce D.coreNodes).IsTree)
    (hbc : ((incidenceGraph D.bag).induce D.coreNodes).Adj b c) :
    b ∉ D.outwardCore b c :=
  fun h => isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hbc) h.symm

private theorem outwardCore_neighbor {b c u v : D.coreNodes} (hu : u ∈ D.outwardCore b c)
    (ha : ((incidenceGraph D.bag).induce D.coreNodes).Adj u v) :
    v ∈ D.outwardCore b c ∨ (u = c ∧ v = b) := by
  by_cases hv : v ∈ D.outwardCore b c
  · exact Or.inl hv
  · have he : s(u, v) = s(b, c) := by
      by_contra hne
      exact hv (hu.trans (deleteEdges_adj.mpr ⟨ha, hne⟩).reachable)
    rcases Sym2.eq_iff.mp he with h | h
    · exact (hv (h.2.symm ▸ Reachable.rfl)).elim
    · exact Or.inr h

/-- An oriented core path has a terminal cut supporting a leaf bag. If the
other cuts with two core neighbors carry no leaves, every leaf on the
outward side is attached at this terminal cut. -/
theorem outwardCore_terminal {b c : D.coreNodes} {n : ℕ}
    (hT : ((incidenceGraph D.bag).induce D.coreNodes).IsTree)
    (hbc : ((incidenceGraph D.bag).induce D.coreNodes).Adj b c)
    (e : pathGraph (n + 1) ≃g ((incidenceGraph D.bag).induce D.coreNodes).induce
      (D.outwardCore b c))
    (he : (e 0).val = c)
    (hleaf : ∀ ⦃v : V⦄ (hv : InTwoBags D.bag v),
      (⟨.inl v, hv⟩ : D.coreNodes) ∈ D.outwardCore b c →
      ∀ ⦃a a' : D.coreNodes⦄, a ≠ a' →
        ((incidenceGraph D.bag).induce D.coreNodes).Adj ⟨.inl v, hv⟩ a →
        ((incidenceGraph D.bag).induce D.coreNodes).Adj ⟨.inl v, hv⟩ a' →
        ∀ j, ¬ D.IsLeafAt v j) :
    ∃ (t : V) (ht : InTwoBags D.bag t),
      (e (Fin.last n)).val = ⟨.inl t, ht⟩ ∧
      (∃ j, D.IsLeafAt t j) ∧
      ∀ v (hv : InTwoBags D.bag v) j, D.IsLeafAt v j →
        (⟨.inl v, hv⟩ : D.coreNodes) ∈ D.outwardCore b c → v = t := by
  let H := (incidenceGraph D.bag).induce D.coreNodes
  let last := (e (Fin.last n)).val
  have hnbr {a a' : D.coreNodes} (ha : H.Adj last a) (ha' : H.Adj last a') : a = a' := by
    have inside {z : D.coreNodes} (hz : z ∈ D.outwardCore b c) (hadj : H.Adj last z) :
        ((e.symm ⟨z, hz⟩).val + 1 = n) := by
      have h := e.symm.map_rel_iff.mpr (show
        (H.induce (D.outwardCore b c)).Adj (e (Fin.last n)) ⟨z, hz⟩ from hadj)
      rw [e.symm_apply_apply] at h
      rcases pathGraph_adj.mp h with h | h
      · have hh := (e.symm ⟨z, hz⟩).isLt
        change n + 1 = (e.symm ⟨z, hz⟩).val at h
        omega
      · exact h
    have outside (hl : last = c) : n = 0 := by
      have hh : e (Fin.last n) = e 0 := Subtype.ext (hl.trans he.symm)
      exact congrArg Fin.val (e.injective hh)
    rcases D.outwardCore_neighbor (e (Fin.last n)).property ha with hz | ⟨hl, rfl⟩ <;>
      rcases D.outwardCore_neighbor (e (Fin.last n)).property ha' with hz' | ⟨hl', rfl⟩
    · have hh := inside hz ha
      have hh' := inside hz' ha'
      have harg : e.symm ⟨a, hz⟩ = e.symm ⟨a', hz'⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (e.symm.injective harg)
    · have hh := inside hz ha
      have hh' := outside hl'
      omega
    · have hh := inside hz' ha'
      have hh' := outside hl
      omega
    · rfl
  have hterminal : ∃ (t : V) (ht : InTwoBags D.bag t), last = ⟨.inl t, ht⟩ := by
    rcases hl : last with ⟨t | j, h⟩
    · exact ⟨t, h, rfl⟩
    · obtain ⟨v, w, hvw, hv, hw, hvc, hwc⟩ := h
      have heq := hnbr (a := ⟨.inl v, hvc⟩) (a' := ⟨.inl w, hwc⟩)
        (hl.symm ▸ hv) (hl.symm ▸ hw)
      exact (hvw (Sum.inl.inj (congrArg Subtype.val heq))).elim
  obtain ⟨t, ht, hlast⟩ := hterminal
  have hsome : ∃ j, D.IsLeafAt t j := by
    obtain ⟨j, k, hjk, hj, hk⟩ := ht
    by_cases hji : D.IsInnerBlock j
    · refine ⟨k, hk, fun hki => hjk ?_⟩
      exact Sum.inr.inj (congrArg Subtype.val
        (hnbr (a := ⟨.inr j, hji⟩) (a' := ⟨.inr k, hki⟩)
          (hlast.symm ▸ hj) (hlast.symm ▸ hk)))
    · exact ⟨j, hj, hji⟩
  refine ⟨t, ht, hlast, hsome, fun v hv j hj hmem => ?_⟩
  let k : Fin (n + 1) := e.symm ⟨⟨.inl v, hv⟩, hmem⟩
  have hk : (e k).val = ⟨.inl v, hv⟩ := congrArg Subtype.val (e.apply_symm_apply _)
  by_cases hk' : k = Fin.last n
  · have heq : (e k).val = (⟨.inl t, ht⟩ : D.coreNodes) := by
      rw [hk']
      exact hlast
    exact Sum.inl.inj (congrArg Subtype.val (hk.symm.trans heq))
  have hkn : k.val < n := lt_of_le_of_ne (by omega) (fun h => hk' (Fin.ext h))
  let s : Fin (n + 1) := ⟨k.val + 1, by omega⟩
  have hs : H.Adj ⟨.inl v, hv⟩ (e s).val := by
    rw [← hk]
    exact e.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
  by_cases hzero : k.val = 0
  · have hc : (⟨.inl v, hv⟩ : D.coreNodes) = c := hk.symm.trans ((Fin.ext hzero : k = 0) ▸ he)
    have hb : H.Adj ⟨.inl v, hv⟩ b := hc.symm ▸ hbc.symm
    have hne : b ≠ (e s).val := by
      intro hab
      exact D.parent_not_mem_outwardCore hT hbc
        ((congrArg (fun z => z ∈ D.outwardCore b c) hab).mpr (e s).property)
    exact (hleaf hv hmem hne hb hs j hj).elim
  · let p : Fin (n + 1) := ⟨k.val - 1, by omega⟩
    have hp : H.Adj ⟨.inl v, hv⟩ (e p).val := by
      rw [← hk]
      exact e.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inr (by
        change k.val - 1 + 1 = k.val
        omega)))
    have hps : (e p).val ≠ (e s).val := by
      intro h
      have hval : p.val = s.val := congrArg Fin.val (e.injective (Subtype.ext h))
      change k.val - 1 = k.val + 1 at hval
      omega
    exact (hleaf hv hmem hps hp hs j hj).elim

/-- Cut vertices in the projection, including the entry cut. -/
def sectorCuts (x : V) (i : D.Index) (a : V ⊕ D.Index) : Set V :=
  D.sectorVertices x i a ∩ {v | InTwoBags D.bag v}

/-- The outer separation uses actual induced subgraphs, with the ordered
side selected by the endpoint from which it is reached. -/
theorem sectorVertices_onePoint [Finite V] (hG : G.Connected)
    (hx : InTwoBags D.bag x) (hxi : x ∈ D.bag i)
    (a : V ⊕ D.Index) (ha : a = .inl x ∨ a = .inr i) :
    ∃ (S : Set V) (p : OnePoint S (D.sectorVertices x i a) V),
      (∀ v, p.left v = v.val) ∧ (∀ v, p.right v = v.val) ∧
      p.right p.b = x ∧ G = p.graph (G.induce S) (G.induce (D.sectorVertices x i a)) ∧
      ∀ ⦃v w⦄, v ∈ S \ D.sectorVertices x i a →
        w ∈ D.sectorVertices x i a \ S → ¬ G.Adj v w := by
  let q := D.edgeSeparation hG hxi ((D.cut_iff x).mpr hx)
  rcases ha with rfl | rfl
  · rw [D.sectorVertices_cut_eq_vertexSide]
    exact ⟨D.blockSide x i, q.onePoint.swap, q.right_apply, q.left_apply, q.root,
      q.graph_eq.trans (q.onePoint.swap_graph _ _).symm,
      fun {_ _} hv hw he => q.no_cross hw hv he.symm⟩
  · exact ⟨D.vertexSide x i, q.onePoint, q.left_apply, q.right_apply,
      q.onePoint.root_eq.symm.trans q.root, q.graph_eq, q.no_cross⟩

private def inducedSectorOnePoint {A B S : Set V} {t : V}
    (hA : A ⊆ S) (hB : B ⊆ S) (htA : t ∈ A) (htB : t ∈ B)
    (hcover : ∀ v ∈ S, v ∈ A ∨ v ∈ B)
    (hoverlap : ∀ ⦃v⦄, v ∈ A → v ∈ B → v = t) : OnePoint A B S where
  left := ⟨Set.inclusion hA, Set.inclusion_injective _⟩
  right := ⟨Set.inclusion hB, Set.inclusion_injective _⟩
  a := ⟨t, htA⟩
  b := ⟨t, htB⟩
  identify a b := by
    constructor
    · intro h
      have he : a.val = b.val := congrArg Subtype.val h
      have hat := hoverlap a.property (he.symm ▸ b.property)
      exact ⟨Subtype.ext hat, Subtype.ext (he.symm.trans hat)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  cover v := (hcover v.val v.property).imp
    (fun h => ⟨⟨v.val, h⟩, rfl⟩) (fun h => ⟨⟨v.val, h⟩, rfl⟩)

private theorem inducedSectorOnePoint_graph {A B S : Set V} {t : V}
    (hA : A ⊆ S) (hB : B ⊆ S) (htA : t ∈ A) (htB : t ∈ B)
    (hcover : ∀ v ∈ S, v ∈ A ∨ v ∈ B)
    (hoverlap : ∀ ⦃v⦄, v ∈ A → v ∈ B → v = t)
    (hedge : ∀ ⦃v w⦄, v ∈ S → w ∈ S → G.Adj v w →
      (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B)) :
    G.induce S = (inducedSectorOnePoint hA hB htA htB hcover hoverlap).graph
      (G.induce A) (G.induce B) := by
  ext v w
  rw [OnePoint.graph, sup_adj, map_adj, map_adj]
  constructor
  · intro h
    rcases hedge v.property w.property h with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inl ⟨⟨v.val, hv⟩, ⟨w.val, hw⟩, h, rfl, rfl⟩
    · exact Or.inr ⟨⟨v.val, hv⟩, ⟨w.val, hw⟩, h, rfl, rfl⟩
  · rintro (⟨v', w', h, rfl, rfl⟩ | ⟨v', w', h, rfl, rfl⟩) <;> exact h

/-- The projected sector is the graph on its cut vertices with the terminal
flower glued at their only common vertex. -/
theorem sectorVertices_spine_onePoint [Finite V] (hG : G.Connected)
    {a : V ⊕ D.Index} {t : V} (hx : InTwoBags D.bag x)
    (hi : D.IsInnerBlock i) (ht : InTwoBags D.bag t)
    (ht' : (D.deleteIncidenceEdge x i).Reachable a (.inl t))
    (hinner : ∀ j, (D.deleteIncidenceEdge x i).Reachable a (.inr j) →
      D.IsInnerBlock j → ∀ v ∈ D.bag j, InTwoBags D.bag v)
    (hleaf : ∀ v j, InTwoBags D.bag v → D.IsLeafAt v j →
      (D.deleteIncidenceEdge x i).Reachable a (.inl v) → v = t) :
    ∃ p : OnePoint (D.sectorCuts x i a) (D.flower t) (D.sectorVertices x i a),
      (∀ v, (p.left v).val = v.val) ∧ (∀ v, (p.right v).val = v.val) ∧
      (p.right p.b).val = t ∧
      G.induce (D.sectorVertices x i a) =
        p.graph (G.induce (D.sectorCuts x i a)) (G.induce (D.flower t)) := by
  let A := D.sectorCuts x i a
  let B := D.flower t
  let S := D.sectorVertices x i a
  have hS : S = insert x ({v | InTwoBags D.bag v ∧
      (D.deleteIncidenceEdge x i).Reachable a (.inl v)} ∪ B) :=
    D.sectorVertices_eq_cuts_union_flower hG hx hi ht ht' hinner hleaf
  have hA : A ⊆ S := fun _ hv => hv.1
  have hB : B ⊆ S := fun v hv => hS.symm ▸ Set.mem_insert_of_mem x (Or.inr hv)
  have htB : t ∈ B := Set.mem_insert _ _
  have htA : t ∈ A := ⟨hB htB, ht⟩
  have hoverlap {v : V} (hv : v ∈ A) (hvB : v ∈ B) : v = t := by
    rcases Set.mem_insert_iff.mp hvB with h | ⟨j, hj, hvj⟩
    · exact h
    · by_contra hne
      exact hj.not_cut_other ht hvj hne hv.2
  have hcover (v : V) (hv : v ∈ S) : v ∈ A ∨ v ∈ B := by
    rcases Set.mem_insert_iff.mp (hS ▸ hv) with h | ⟨hcut, _⟩ | h
    · exact Or.inl ⟨hv, h.symm ▸ hx⟩
    · exact Or.inl ⟨hv, hcut⟩
    · exact Or.inr h
  have hedge {v w : V} (hv : v ∈ S) (hw : w ∈ S) (ha : G.Adj v w) :
      (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
    by_cases hvA : v ∈ A
    · by_cases hwA : w ∈ A
      · exact Or.inl ⟨hvA, hwA⟩
      · have hwB := (hcover w hw).resolve_left hwA
        exact Or.inr ⟨D.flower_adj_mem ht hwB (fun h => hwA (h.symm ▸ htA)) ha.symm, hwB⟩
    · have hvB := (hcover v hv).resolve_left hvA
      exact Or.inr ⟨hvB, D.flower_adj_mem ht hvB (fun h => hvA (h.symm ▸ htA)) ha⟩
  exact ⟨inducedSectorOnePoint hA hB htA htB hcover (fun {_} => hoverlap),
    fun _ => rfl, fun _ => rfl, rfl,
    inducedSectorOnePoint_graph hA hB htA htB hcover (fun {_} => hoverlap) (fun {_ _} => hedge)⟩

private theorem outwardCore_mem_iff
    (hx : InTwoBags D.bag x) (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    {b c : D.coreNodes}
    (hends : (b.val = .inl x ∧ c.val = .inr i) ∨ (b.val = .inr i ∧ c.val = .inl x))
    (z : D.coreNodes) :
    z ∈ D.outwardCore b c ↔ (D.deleteIncidenceEdge x i).Reachable c.val z.val := by
  rcases hends with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · have hb' : b = (⟨.inl x, hx⟩ : D.coreNodes) := Subtype.ext hb
    have hc' : c = (⟨.inr i, hi⟩ : D.coreNodes) := Subtype.ext hc
    subst b c
    exact D.core_delete_reachable_iff hx hi hxi _ _
  · have hb' : b = (⟨.inr i, hi⟩ : D.coreNodes) := Subtype.ext hb
    have hc' : c = (⟨.inl x, hx⟩ : D.coreNodes) := Subtype.ext hc
    subst b c
    unfold outwardCore
    rw [Sym2.eq_swap (a := (⟨.inr i, hi⟩ : D.coreNodes))]
    exact D.core_delete_reachable_iff hx hi hxi _ _

private def prependCore {b c : D.coreNodes} {n : ℕ}
    (hT : ((incidenceGraph D.bag).induce D.coreNodes).IsTree)
    (hbc : ((incidenceGraph D.bag).induce D.coreNodes).Adj b c)
    (e : pathGraph (n + 1) ≃g ((incidenceGraph D.bag).induce D.coreNodes).induce
      (D.outwardCore b c)) : Fin (n + 2) ↪ D.coreNodes where
  toFun := Fin.cases b (fun j => (e j).val)
  inj' := by
    intro j k
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
    · exact fun _ => rfl
    · intro h
      change b = (e k).val at h
      exact (D.parent_not_mem_outwardCore hT hbc
        ((congrArg (fun z => z ∈ D.outwardCore b c) h).mpr (e k).property)).elim
    · intro h
      change (e j).val = b at h
      exact (D.parent_not_mem_outwardCore hT hbc
        ((congrArg (fun z => z ∈ D.outwardCore b c) h).mp (e j).property)).elim
    · exact fun h => congrArg Fin.succ (e.injective (Subtype.ext h))

private theorem prependCore_adj_iff {b c : D.coreNodes} {n : ℕ}
    (hT : ((incidenceGraph D.bag).induce D.coreNodes).IsTree)
    (hbc : ((incidenceGraph D.bag).induce D.coreNodes).Adj b c)
    (e : pathGraph (n + 1) ≃g ((incidenceGraph D.bag).induce D.coreNodes).induce
      (D.outwardCore b c)) (he : (e 0).val = c) (j k : Fin (n + 2)) :
    ((incidenceGraph D.bag).induce D.coreNodes).Adj
      (D.prependCore hT hbc e j) (D.prependCore hT hbc e k) ↔ (pathGraph (n + 2)).Adj j k := by
  let H := (incidenceGraph D.bag).induce D.coreNodes
  have entry (l : Fin (n + 1)) : H.Adj b (e l).val ↔ l = 0 := by
    constructor
    · intro ha
      rcases D.outwardCore_neighbor (e l).property ha.symm with hb | ⟨hl, _⟩
      · exact (D.parent_not_mem_outwardCore hT hbc hb).elim
      · exact e.injective (Subtype.ext (hl.trans he.symm))
    · rintro rfl
      exact he.symm ▸ hbc
  refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
  · change H.Adj b b ↔ (pathGraph (n + 2)).Adj 0 0
    exact iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl)
  · change H.Adj b (e k).val ↔ (pathGraph (n + 2)).Adj 0 k.succ
    rw [entry k, pathGraph_adj, Fin.ext_iff]
    change k.val = 0 ↔ 0 + 1 = k.val + 1 ∨ k.val + 1 + 1 = 0
    omega
  · change H.Adj (e j).val b ↔ (pathGraph (n + 2)).Adj j.succ 0
    rw [adj_comm (G := H), entry j, pathGraph_adj, Fin.ext_iff]
    change j.val = 0 ↔ j.val + 1 + 1 = 0 ∨ 0 + 1 = j.val + 1
    omega
  · change (H.induce (D.outwardCore b c)).Adj (e j) (e k) ↔
      (pathGraph (n + 2)).Adj j.succ k.succ
    rw [e.map_rel_iff, pathGraph_adj, pathGraph_adj]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]

private def nodeParity (z : V ⊕ D.Index) : ℕ :=
  z.elim (fun _ => 0) (fun _ => 1)

private theorem path_nodeParity {n : ℕ} (q : Fin (n + 1) → V ⊕ D.Index)
    (h : ∀ j (hj : j + 1 < n + 1),
      (incidenceGraph D.bag).Adj (q ⟨j, by omega⟩) (q ⟨j + 1, hj⟩)) (j : Fin (n + 1)) :
    D.nodeParity (q j) = (D.nodeParity (q 0) + j.val) % 2 := by
  have step {u v : V ⊕ D.Index} (h : (incidenceGraph D.bag).Adj u v) :
      D.nodeParity v = 1 - D.nodeParity u := by
    rcases u with u | u <;> rcases v with v | v <;> first | rfl | exact h.elim
  have hbase : D.nodeParity (q 0) < 2 := by
    cases q 0 <;> simp [nodeParity]
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact (Nat.mod_eq_of_lt hbase).symm
  | succ j ih =>
    have hh := step (h j hj)
    rw [ih (by omega)] at hh
    change D.nodeParity (q ⟨j + 1, hj⟩) = 1 - (D.nodeParity (q 0) + j) % 2 at hh
    change D.nodeParity (q ⟨j + 1, hj⟩) = (D.nodeParity (q 0) + (j + 1)) % 2
    omega

/-- Contract the two-vertex blocks on an outward core path and glue its
terminal flower onto the resulting path of actual cuts. Both orientations
of the deleted incidence edge are allowed. -/
theorem outwardCore_project [Finite V] (hG : G.Connected)
    (hx : InTwoBags D.bag x) (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    {b c : D.coreNodes} {n : ℕ}
    (hends : (b.val = .inl x ∧ c.val = .inr i) ∨ (b.val = .inr i ∧ c.val = .inl x))
    (e : pathGraph (n + 1) ≃g ((incidenceGraph D.bag).induce D.coreNodes).induce
      (D.outwardCore b c)) (he : (e 0).val = c)
    (hbridges : ∀ j (hj : D.IsInnerBlock j),
      (⟨.inr j, hj⟩ : D.coreNodes) ∈ D.outwardCore b c →
      ∃ v w, InTwoBags D.bag v ∧ InTwoBags D.bag w ∧ D.bag j = {v, w} ∧ G.Adj v w)
    (hleaf : ∀ ⦃v : V⦄ (hv : InTwoBags D.bag v),
      (⟨.inl v, hv⟩ : D.coreNodes) ∈ D.outwardCore b c →
      ∀ ⦃a a' : D.coreNodes⦄, a ≠ a' →
        ((incidenceGraph D.bag).induce D.coreNodes).Adj ⟨.inl v, hv⟩ a →
        ((incidenceGraph D.bag).induce D.coreNodes).Adj ⟨.inl v, hv⟩ a' →
        ∀ j, ¬ D.IsLeafAt v j) :
    ∃ (t : V) (m : ℕ)
      (f : pathGraph (m + 1) ≃g G.induce (D.sectorCuts x i c.val))
      (p : OnePoint (D.sectorCuts x i c.val) (D.flower t) (D.sectorVertices x i c.val)),
      (f 0).val = x ∧ f (Fin.last m) = p.a ∧ (p.right p.b).val = t ∧
      (e (Fin.last n)).val.val = .inl t ∧ (∃ j, D.IsLeafAt t j) ∧
      (∀ v, (p.left v).val = v.val) ∧ (∀ v, (p.right v).val = v.val) ∧
      G.induce (D.sectorVertices x i c.val) =
        p.graph (G.induce (D.sectorCuts x i c.val)) (G.induce (D.flower t)) := by
  classical
  let H := (incidenceGraph D.bag).induce D.coreNodes
  let A := D.sectorCuts x i c.val
  have hT := D.core_isTree hx
  have hbc : H.Adj b c := by
    change (incidenceGraph D.bag).Adj b.val c.val
    rcases hends with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> rw [hb, hc] <;> exact hxi
  have hreach := D.outwardCore_mem_iff hx hi hxi hends
  obtain ⟨t, ht, hlast, htf, hl⟩ := D.outwardCore_terminal hT hbc e he hleaf
  have htmem : (⟨.inl t, ht⟩ : D.coreNodes) ∈ D.outwardCore b c := hlast ▸ (e (Fin.last n)).property
  have hl' (v : V) (j : D.Index) (hv : InTwoBags D.bag v) (hj : D.IsLeafAt v j)
      (hr : (D.deleteIncidenceEdge x i).Reachable c.val (.inl v)) : v = t :=
    hl v hv j hj ((hreach ⟨.inl v, hv⟩).mpr hr)
  have pair (j : D.Index) (hj : (D.deleteIncidenceEdge x i).Reachable c.val (.inr j))
      (hji : D.IsInnerBlock j) :
      ∃ v w, InTwoBags D.bag v ∧ InTwoBags D.bag w ∧ D.bag j = {v, w} ∧ G.Adj v w :=
    hbridges j hji ((hreach ⟨.inr j, hji⟩).mpr hj)
  have hbcut (j : D.Index) (hj : (D.deleteIncidenceEdge x i).Reachable c.val (.inr j))
      (hji : D.IsInnerBlock j) (v : V) (hv : v ∈ D.bag j) : InTwoBags D.bag v := by
    obtain ⟨a, a', ha, ha', hb, _⟩ := pair j hj hji
    rw [hb, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    exact hv.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ ha')
  have hbadj (j : D.Index) (hj : (D.deleteIncidenceEdge x i).Reachable c.val (.inr j))
      (hji : D.IsInnerBlock j) (v w : V) (hv : v ∈ D.bag j) (hw : w ∈ D.bag j) (hne : v ≠ w) :
      G.Adj v w := by
    obtain ⟨a, a', _, _, hb, ha⟩ := pair j hj hji
    rw [hb, Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact (hne rfl).elim
    · exact ha
    · exact ha.symm
    · exact (hne rfl).elim
  obtain ⟨p, hpl, hpr, hpt, hp⟩ :=
    D.sectorVertices_spine_onePoint hG hx hi ht ((hreach _).mp htmem) hbcut hl'
  let q := D.prependCore hT hbc e
  have hq (j k : Fin (n + 2)) : H.Adj (q j) (q k) ↔ (pathGraph (n + 2)).Adj j k :=
    D.prependCore_adj_iff hT hbc e he j k
  have hqend : (q (Fin.last (n + 1))).val = .inl t :=
    congrArg Subtype.val hlast
  let phase := D.nodeParity (q 0).val
  have hphase : phase < 2 := by
    change D.nodeParity b.val < 2
    rcases hends with ⟨hb, _⟩ | ⟨hb, _⟩ <;> simp [hb, nodeParity]
  have parity (j : Fin (n + 2)) : D.nodeParity (q j).val = (phase + j.val) % 2 :=
    D.path_nodeParity (fun j => (q j).val)
      (fun _ _ => (hq _ _).mpr (pathGraph_adj.mpr (Or.inl rfl))) j
  have hendParity : (n + 1) % 2 = phase := by
    have hh := parity (Fin.last (n + 1))
    rw [hqend] at hh
    change 0 = (phase + (n + 1)) % 2 at hh
    omega
  have locate (v : V) : v ∈ A ↔ ∃ j, (q j).val = .inl v := by
    constructor
    · rintro ⟨hv, hcut⟩
      rcases Set.mem_insert_iff.mp hv with rfl | hr
      · rcases hends with ⟨hb, hc⟩ | ⟨hb, hc⟩
        · exact ⟨0, hb⟩
        · exact ⟨(0 : Fin (n + 1)).succ, (congrArg Subtype.val he).trans hc⟩
      · let z : D.outwardCore b c := ⟨⟨.inl v, hcut⟩, (hreach _).mpr hr⟩
        refine ⟨(e.symm z).succ, ?_⟩
        change (e (e.symm z)).val.val = .inl v
        rw [e.apply_symm_apply]
    · rintro ⟨j, hj⟩
      have hv : InTwoBags D.bag v := by
        have hh := (q j).property
        rw [hj] at hh
        exact hh
      refine ⟨?_, hv⟩
      revert hj
      refine Fin.cases ?_ (fun k => ?_) j
      · intro hj
        change b.val = .inl v at hj
        rcases hends with ⟨hb, _⟩ | ⟨hb, _⟩
        · exact Set.mem_insert_iff.mpr (Or.inl (Sum.inl.inj (hj.symm.trans hb)))
        · exact (Sum.inr_ne_inl (hb.symm.trans hj)).elim
      · intro hj
        have hh := (hreach (e k).val).mp (e k).property
        change (e k).val.val = .inl v at hj
        rw [hj] at hh
        exact Set.mem_insert_iff.mpr (Or.inr hh)
  let m := (n + 1) / 2
  let ix (k : Fin (m + 1)) : Fin (n + 2) :=
    ⟨2 * k.val + phase, by have hk := k.isLt; dsimp [m] at hk; omega⟩
  have atCut (k : Fin (m + 1)) : ∃ v, (q (ix k)).val = .inl v := by
    have hh := parity (ix k)
    have hzero : D.nodeParity (q (ix k)).val = 0 := by
      change _ = (phase + (2 * k.val + phase)) % 2 at hh
      omega
    rcases h : (q (ix k)).val with v | j
    · exact ⟨v, rfl⟩
    · rw [h] at hzero
      exact (show (1 : ℕ) ≠ 0 by decide) hzero |>.elim
  let f (k : Fin (m + 1)) : A :=
    ⟨(atCut k).choose, (locate _).mpr ⟨ix k, (atCut k).choose_spec⟩⟩
  have hf (k : Fin (m + 1)) : (q (ix k)).val = .inl (f k).val := (atCut k).choose_spec
  have hinj : Function.Injective f := by
    intro j k hj
    have heq := congrArg Fin.val (q.injective (Subtype.ext
      ((hf j).trans ((congrArg (fun v : A => Sum.inl v.val) hj).trans (hf k).symm))))
    change 2 * j.val + phase = 2 * k.val + phase at heq
    exact Fin.ext (by omega)
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨j, hj⟩ := (locate v.val).mp v.property
    have hh := parity j
    rw [hj] at hh
    change 0 = (phase + j.val) % 2 at hh
    let k : Fin (m + 1) := ⟨j.val / 2, by have := j.isLt; dsimp [m]; omega⟩
    have heq : ix k = j := Fin.ext (by change 2 * (j.val / 2) + phase = j.val; omega)
    exact ⟨k, Subtype.ext (Sum.inl.inj ((hf k).symm.trans (heq.symm ▸ hj)))⟩
  have hfadj (k l : Fin (m + 1)) :
      G.Adj (f k).val (f l).val ↔ (pathGraph (m + 1)).Adj k l := by
    have incidence j (hj : D.IsInnerBlock j)
        (hr : (D.deleteIncidenceEdge x i).Reachable c.val (.inr j)) :
        ∃ r : Fin (n + 2), (q r).val = .inr j := by
      let z : D.outwardCore b c := ⟨⟨.inr j, hj⟩, (hreach _).mpr hr⟩
      refine ⟨(e.symm z).succ, ?_⟩
      change (e (e.symm z)).val.val = .inr j
      rw [e.apply_symm_apply]
    have step (k l : Fin (m + 1)) (hkl : k.val + 1 = l.val) :
        G.Adj (f k).val (f l).val := by
      let r : Fin (n + 1) := ⟨(ix k).val, by
        have hh := (ix l).isLt
        change 2 * l.val + phase < n + 2 at hh
        change 2 * k.val + phase < n + 1
        omega⟩
      have hkr : H.Adj (q (ix k)) (q r.succ) :=
        (hq _ _).mpr (pathGraph_adj.mpr (Or.inl rfl))
      have hrl : H.Adj (q r.succ) (q (ix l)) :=
        (hq _ _).mpr (pathGraph_adj.mpr (Or.inl (by
          change 2 * k.val + phase + 1 + 1 = 2 * l.val + phase
          omega)))
      change (incidenceGraph D.bag).Adj (q (ix k)).val (q r.succ).val at hkr
      change (incidenceGraph D.bag).Adj (q r.succ).val (q (ix l)).val at hrl
      rw [hf k] at hkr
      rw [hf l] at hrl
      rcases hrj : (q r.succ).val with v | j
      · rw [hrj] at hkr
        exact hkr.elim
      · have hj := (q r.succ).property
        rw [hrj] at hj hkr hrl
        change (e r).val.val = .inr j at hrj
        have hr := (hreach (e r).val).mp (e r).property
        exact hbadj j (hrj ▸ hr) hj _ _ hkr hrl (fun heq =>
          (show k ≠ l from fun h => by
            have hv := congrArg Fin.val h
            omega) (hinj (Subtype.ext heq)))
    constructor
    · intro ha
      rcases (D.sector_adj_iff hx hi (f k).property.1 (f l).property.1 hbadj hl').mp ha with
        ⟨_, hk, hl⟩ | ⟨hne, j, hr, hj, hkj, hlj⟩
      · have ht' (v : A) (hv : v.val ∈ D.flower t) : (p.right ⟨v.val, hv⟩).val = v.val :=
          hpr _
        have isRoot (v : A) (hv : v.val ∈ D.flower t) : v = p.a :=
          ((p.identify v ⟨v.val, hv⟩).mp (Subtype.ext ((hpl v).trans (ht' v hv).symm))).1
        exact (ha.ne (congrArg Subtype.val ((isRoot (f k) hk).trans (isRoot (f l) hl).symm))).elim
      · obtain ⟨r, hr'⟩ := incidence j hj hr
        have near (k : Fin (m + 1)) (hk : (f k).val ∈ D.bag j) :=
          pathGraph_adj.mp ((hq (ix k) r).mp (by
            change (incidenceGraph D.bag).Adj (q (ix k)).val (q r).val
            rw [hf k, hr']
            exact hk))
        have hkl : k.val ≠ l.val := fun h => hne (congrArg Subtype.val (congrArg f (Fin.ext h)))
        apply pathGraph_adj.mpr
        have hk := near k hkj
        have hl := near l hlj
        change 2 * k.val + phase + 1 = r.val ∨ r.val + 1 = 2 * k.val + phase at hk
        change 2 * l.val + phase + 1 = r.val ∨ r.val + 1 = 2 * l.val + phase at hl
        omega
    · intro ha
      exact (pathGraph_adj.mp ha).elim (step k l) (fun h => (step l k h).symm)
  let fIso : pathGraph (m + 1) ≃g G.induce A :=
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
      map_rel_iff' := fun {k l} => hfadj k l }
  have entry : (q (ix 0)).val = .inl x := by
    rcases hends with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · have hz : phase = 0 := by change D.nodeParity b.val = 0; rw [hb]; rfl
      rw [show ix 0 = 0 from Fin.ext (by simpa [ix] using hz)]
      exact hb
    · have ho : phase = 1 := by change D.nodeParity b.val = 1; rw [hb]; rfl
      rw [show ix 0 = (0 : Fin (n + 1)).succ from Fin.ext (by simpa [ix] using ho)]
      exact (congrArg Subtype.val he).trans hc
  have lastIx : ix (Fin.last m) = Fin.last (n + 1) :=
    Fin.ext (by change 2 * ((n + 1) / 2) + phase = n + 1; omega)
  have lastVal : (f (Fin.last m)).val = t := Sum.inl.inj ((hf _).symm.trans (lastIx.symm ▸ hqend))
  have pa : p.a.val = t := by
    have hh := congrArg Subtype.val p.root_eq
    rw [hpl, hpt] at hh
    exact hh
  exact ⟨t, m, fIso, p, Sum.inl.inj ((hf 0).symm.trans entry),
    Subtype.ext (lastVal.trans pa.symm), hpt, congrArg Subtype.val hlast, htf, hpl, hpr, hp⟩

/-- The outward original-graph side of one incident block is on the
retained side of the cut from a different incident block. -/
theorem blockSide_subset_vertexSide {j : D.Index}
    (hxi : x ∈ D.bag i) (hxj : x ∈ D.bag j) (hij : i ≠ j) :
    D.blockSide x j ⊆ D.vertexSide x i := by
  let T := incidenceGraph D.bag
  have ei : T.Adj (.inl x) (.inr i) := hxi
  have ej : T.Adj (.inl x) (.inr j) := hxj
  have bi := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic ei
  have bj := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic ej
  have hs := BridgeSplit.ofBridge_compl_subset_side D.isTree.connected ei bi ej bj
    (fun h => hij (Sum.inr.inj h.symm))
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hr
  · exact Reachable.rfl
  · exact hs ((Set.ext_iff.mp (BridgeSplit.ofBridge_compl_eq D.isTree.connected ej bj) _).mpr hr)

/-- A branch at one vertex of a block lies on the block side of the edge
at any other vertex, excluding the other vertex itself. -/
theorem vertexSide_subset_blockSide_diff {y : V}
    (hxi : x ∈ D.bag i) (hyi : y ∈ D.bag i) (hxy : x ≠ y) :
    D.vertexSide y i ⊆ D.blockSide x i \ {x} := by
  let T := incidenceGraph D.bag
  have ex : T.Adj (.inr i) (.inl x) := hxi
  have ey : T.Adj (.inr i) (.inl y) := hyi
  have bx := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic ex
  have by' := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic ey
  have hs := BridgeSplit.ofBridge_compl_subset_side D.isTree.connected ex bx ey by'
    (fun h => hxy (Sum.inl.inj h.symm))
  intro v hv
  have hv' : Sum.inl v ∈ (BridgeSplit.ofBridge ey by').sideᶜ := by
    rw [BridgeSplit.ofBridge_compl_eq D.isTree.connected ey by']
    change (T.deleteEdges {s(Sum.inr i, Sum.inl y)}).Reachable (.inl y) (.inl v)
    rw [Sym2.eq_swap]
    exact hv
  have hv'' := hs hv'
  change (T.deleteEdges {s(Sum.inr i, Sum.inl x)}).Reachable (.inr i) (.inl v) at hv''
  refine ⟨Set.mem_insert_of_mem _ ?_, fun he => ?_⟩
  · rw [Sym2.eq_swap] at hv''
    exact hv''
  · obtain rfl := Set.mem_singleton_iff.mp he
    exact (BridgeSplit.ofBridge ex bx).target hv''

/-- The block side of an incidence edge is the central bag together with
the branches at its other cut vertices. -/
theorem blockSide_eq_bag_union_vertexSides [Finite V]
    (hG : G.Connected) (hx : InTwoBags D.bag x) (hxi : x ∈ D.bag i) :
    D.blockSide x i = D.bag i ∪
      {v | ∃ y ∈ D.bag i, InTwoBags D.bag y ∧ y ≠ x ∧ v ∈ D.vertexSide y i} := by
  let T := incidenceGraph D.bag
  let p := D.edgeSeparation hG hxi ((D.cut_iff x).mpr hx)
  have branches {z : V ⊕ D.Index} (hz : T.Reachable (.inr i) z) :
      z = .inr i ∨ ∃ y ∈ D.bag i, (D.deleteIncidenceEdge y i).Reachable (.inl y) z := by
    have hw := (reachable_iff_reflTransGen _ _).mp hz
    clear hz
    induction hw with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      rcases ih with rfl | ⟨y, hy, hr⟩
      · rcases b with v | j
        · exact Or.inr ⟨v, hab, Reachable.rfl⟩
        · exact hab.elim
      · by_cases he : s(a, b) = s(Sum.inl y, Sum.inr i)
        · rcases Sym2.eq_iff.mp he with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact Or.inl hb
          · have hiy : T.Adj (.inl y) (.inr i) := hy
            have hb := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic hiy
            rw [ha] at hr
            exact ((isBridge_iff.mp hb) hr).elim
        · exact Or.inr ⟨y, hy, hr.trans (deleteEdges_adj.mpr ⟨hab, he⟩).reachable⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro v hv
    by_cases hvi : v ∈ D.bag i
    · exact Or.inl hvi
    obtain ⟨y, hy, hr⟩ := (branches (D.isTree.connected (.inr i) (.inl v))).resolve_left
      Sum.inl_ne_inr
    have hyx : y ≠ x := by
      intro he
      subst y
      have he := p.overlap ▸ (show v ∈ D.vertexSide x i ∩ D.blockSide x i from ⟨hr, hv⟩)
      exact hvi (Set.mem_singleton_iff.mp he ▸ hxi)
    have hyv : y ≠ v := fun he => hvi (he ▸ hy)
    obtain ⟨z, hz⟩ := hr.nonempty_neighborSet_left (fun he => hyv (Sum.inl.inj he))
    have hd := deleteEdges_adj.mp hz
    rcases z with w | j
    · exact hd.1.elim
    · exact Or.inr ⟨y, hy, ⟨i, j, fun h => hd.2 (by simp [h]), hy, hd.1⟩, hyx, hr⟩
  · rintro v (hv | ⟨y, hy, _, hyx, hv⟩)
    · exact p.block_bag_subset Reachable.rfl hv
    · exact (D.vertexSide_subset_blockSide_diff hxi hy hyx.symm hv).1

/-- Two branches at the same cut can be removed in order. The retained
graph is induced on the intersection of the two retained sides, and
the two gluing roots have the same image at the specified cut. -/
theorem two_blockSides_onePoint [Finite V] {j : D.Index}
    (hG : G.Connected) (hx : InTwoBags D.bag x)
    (hxi : x ∈ D.bag i) (hxj : x ∈ D.bag j) (hij : i ≠ j) :
    ∃ (inner : OnePoint (↑(D.vertexSide x i ∩ D.vertexSide x j : Set V))
        (D.blockSide x i) (D.vertexSide x j))
      (outer : OnePoint (D.vertexSide x j) (D.blockSide x j) V),
      outer.a = inner.left inner.a ∧ inner.a.val = x ∧
      (∀ v, (inner.left v).val = v.val) ∧ (∀ v, (inner.right v).val = v.val) ∧
      (∀ v, outer.left v = v.val) ∧ (∀ v, outer.right v = v.val) ∧
      G = outer.graph
        (inner.graph (G.induce (D.vertexSide x i ∩ D.vertexSide x j)) (G.induce (D.blockSide x i)))
        (G.induce (D.blockSide x j)) := by
  let p := D.edgeSeparation hG hxi ((D.cut_iff x).mpr hx)
  let q := D.edgeSeparation hG hxj ((D.cut_iff x).mpr hx)
  let R := D.vertexSide x i ∩ D.vertexSide x j
  let A := D.blockSide x i
  let S := D.vertexSide x j
  have hR : R ⊆ S := fun _ hv => hv.2
  have hA : A ⊆ S := D.blockSide_subset_vertexSide hxj hxi hij.symm
  have hxR : x ∈ R := ⟨Reachable.rfl, Reachable.rfl⟩
  have hxA : x ∈ A := Set.mem_insert _ _
  have cover (v : V) (hv : v ∈ S) : v ∈ R ∨ v ∈ A := by
    have hv' : v ∈ D.vertexSide x i ∪ A := p.cover.symm ▸ Set.mem_univ v
    exact hv'.imp (fun h => ⟨h, hv⟩) id
  have overlap {v : V} (hv : v ∈ R) (hvA : v ∈ A) : v = x := by
    have he : v ∈ ({x} : Set V) := p.overlap ▸ (show v ∈ D.vertexSide x i ∩ A from ⟨hv.1, hvA⟩)
    exact Set.mem_singleton_iff.mp he
  have edges {v w : V} (hv : v ∈ S) (hw : w ∈ S) (ha : G.Adj v w) :
      (v ∈ R ∧ w ∈ R) ∨ (v ∈ A ∧ w ∈ A) := by
    by_cases hvR : v ∈ R
    · by_cases hwR : w ∈ R
      · exact Or.inl ⟨hvR, hwR⟩
      · have hwA := (cover w hw).resolve_left hwR
        have hvA : v ∈ A := by
          by_contra hn
          exact p.no_cross ⟨hvR.1, hn⟩ ⟨hwA, fun ht => hwR ⟨ht, hw⟩⟩ ha
        exact Or.inr ⟨hvA, hwA⟩
    · have hvA := (cover v hv).resolve_left hvR
      have hwA : w ∈ A := by
        by_contra hn
        exact p.no_cross ⟨((cover w hw).resolve_right hn).1, hn⟩
          ⟨hvA, fun ht => hvR ⟨ht, hv⟩⟩ ha.symm
      exact Or.inr ⟨hvA, hwA⟩
  let inner := inducedSectorOnePoint hR hA hxR hxA cover (fun {_} => overlap)
  have hinner := inducedSectorOnePoint_graph (G := G) hR hA hxR hxA cover
    (fun {_} => overlap) (fun {_ _} => edges)
  refine ⟨inner, q.onePoint, ?_, rfl, fun _ => rfl, fun _ => rfl, q.left_apply, q.right_apply, ?_⟩
  · exact Subtype.ext ((q.left_apply q.onePoint.a).symm.trans q.root)
  · rw [← hinner]
    exact q.graph_eq

end SectorProjection

end BlockIncidence

end D5.S3.Combinatorics.Graph
