/- GID: D5/S3/Combinatorics/Graph/Kneser/Matching
   generality: G
   mirror-B: none(waiver:covered-by-kneser-tameness-blueprint)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Layer matching and minimum cover predicates for Kneser tameness. -/

import D5.S3.Combinatorics.Graph.Kneser.Distance
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Logic.Equiv.Fintype

/-! The layer graphs of Mijailovic–Petrache, and matching criteria for Kneser classes. -/

open Finset

namespace D5.S3.Combinatorics.Graph.Kneser

section RelationMatching

variable {L R : Type*} (r : L → R → Prop)

/-- The two parts are tagged even when their underlying vertices coincide. -/
private def bipartiteGraph : SimpleGraph (L ⊕ R) where
  Adj
    | .inl a, .inr b | .inr b, .inl a => r a b
    | _, _ => False
  symm := ⟨by rintro (a | b) (c | d) h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

/-- An edge-respecting equivalence of the two parts is exactly a perfect matching. -/
private theorem perfectMatching_iff_equiv :
    (∃ M : (bipartiteGraph r).Subgraph, M.IsPerfectMatching) ↔
      ∃ e : L ≃ R, ∀ a, r a (e a) := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    have hUnique := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
    have hRight (a : L) : ∃! b : R, M.Adj (.inl a) (.inr b) := by
      obtain ⟨b, hb, hb'⟩ := hUnique (.inl a)
      cases b with
      | inl b => exact (M.adj_sub hb).elim
      | inr b => exact ⟨b, hb, fun c hc => Sum.inr.inj (hb' (.inr c) hc)⟩
    let f (a : L) : R := (hRight a).exists.choose
    have hf (a : L) : M.Adj (.inl a) (.inr (f a)) := (hRight a).exists.choose_spec
    have hfuniq (a : L) (b : R) (hb : M.Adj (.inl a) (.inr b)) : b = f a :=
      (hRight a).unique hb (hf a)
    have hinj : Function.Injective f := by
      intro a b hab
      exact Sum.inl.inj (hM.1.eq_of_adj_right (hf a) (hab.symm ▸ hf b))
    have hsurj : Function.Surjective f := by
      intro b
      obtain ⟨a, ha, _⟩ := hUnique (.inr b)
      cases a with
      | inl a => exact ⟨a, (hfuniq a b ha.symm).symm⟩
      | inr a => exact (M.adj_sub ha).elim
    exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun a => M.adj_sub (hf a)⟩
  · rintro ⟨e, he⟩
    let s := Set.range (Sum.inl : L → L ⊕ R)
    let t := Set.range (Sum.inr : R → L ⊕ R)
    let l : L ≃ s := Equiv.ofInjective _ Sum.inl_injective
    let q : R ≃ t := Equiv.ofInjective _ Sum.inr_injective
    have hd : Disjoint s t := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      cases hb
    have hu : s ∪ t = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      rintro (a | b)
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨b, rfl⟩
    obtain ⟨M, hverts, hM⟩ :=
      SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
        (G := bipartiteGraph r) hd (l.symm.trans (e.trans q)) (by
          intro a
          obtain ⟨a, rfl⟩ := l.surjective a
          change (bipartiteGraph r).Adj (Sum.inl a)
            ((q (e (l.symm (l a)))).val)
          rw [l.symm_apply_apply]
          exact he a)
    exact ⟨M, hM, SimpleGraph.Subgraph.isSpanning_iff.mpr (hverts.trans hu)⟩

/-- Equal-sized finite parts with constant positive left degree and no larger right degree
have an edge-respecting equivalence. -/
private theorem exists_equiv_of_degree [Fintype L] [Fintype R] (hcard : Fintype.card L = Fintype.card R)
    [DecidableRel r] {d : ℕ} (hd : 0 < d)
    (hl : ∀ a, d ≤ (univ.bipartiteAbove r a).card)
    (hr : ∀ b, (univ.bipartiteBelow r b).card ≤ d) :
    ∃ e : L ≃ R, ∀ a, r a (e a) := by
  classical
  obtain ⟨f, hinj, hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp (by
    intro S
    let T := univ.filter fun b => ∃ a ∈ S, r a b
    have hc : S.card * d ≤ T.card * d := card_mul_le_card_mul r (by
      intro a ha
      convert hl a using 2
      ext b
      simp only [mem_bipartiteAbove, mem_filter, mem_univ, true_and, T]
      exact ⟨And.right, fun hab => ⟨⟨a, ha, hab⟩, hab⟩⟩) (by
      intro b _
      exact (card_le_card (by
        intro a ha
        simp only [mem_bipartiteBelow, mem_univ, true_and] at ha ⊢
        exact ha.2)).trans (hr b))
    exact Nat.le_of_mul_le_mul_right hc hd)
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

/-- Hall deficit on parts selected by embeddings. -/
private theorem no_perfectMatching_of_card_lt {C D : Type*} [Finite C] [Finite D]
    (left : C ↪ L) (right : D ↪ R) (hcard : Nat.card D < Nat.card C)
    (honly : ∀ c b, r (left c) b → b ∈ Set.range right) :
    ¬ ∃ M : (bipartiteGraph r).Subgraph, M.IsPerfectMatching := by
  intro h
  obtain ⟨e, he⟩ := (perfectMatching_iff_equiv r).mp h
  let f (c : C) : D := (honly c _ (he (left c))).choose
  have hf (c : C) : right (f c) = e (left c) := (honly c _ (he (left c))).choose_spec
  have hinj : Function.Injective f := by
    intro a b hab
    exact left.injective (e.injective (by rw [← hf a, ← hf b, hab]))
  exact (Nat.not_le_of_lt hcard) (Nat.card_le_card_of_injective f hinj)

end RelationMatching

namespace MatchingLayers

variable {V : Type*} (G : SimpleGraph V) (x y : V)

/-- The left layer is at `x` with reference vertex `y`. Swap the centers for the right layer. -/
def gammaG : Set V := {u | G.Adj x u ∧ G.dist u y = G.dist x y - 1}

def gammaStar : Set V := {u | G.Adj x u ∧ G.dist u y = G.dist x y}

def gammaPlus : Set V := {u | G.Adj x u ∧ G.dist u y = G.dist x y + 1}

def gammaNeg : Set V :=
  {u | u ∈ gammaStar G x y ∧ ∃ w ∈ gammaStar G y x, G.dist u w = G.dist x y - 1}

def gammaZero : Set V :=
  {u | u ∈ gammaPlus G x y ∧ ∃ w ∈ gammaPlus G y x, G.dist u w = G.dist x y}

def gammaOne : Set V :=
  {u | u ∈ gammaPlus G x y \ gammaZero G x y ∧
    ∃ w ∈ gammaPlus G y x \ gammaZero G y x, G.dist u w = G.dist x y + 1}

def gammaR : Set V := gammaStar G x y \ gammaNeg G x y

def gammaH : Set V := gammaPlus G x y \ (gammaZero G x y ∪ gammaOne G x y)

inductive Layer where
  | neg | zero | one

def layerSet : Layer → Set V
  | .neg => gammaNeg G x y
  | .zero => gammaZero G x y
  | .one => gammaOne G x y

noncomputable def target : Layer → ℕ
  | .neg => G.dist x y - 1
  | .zero => G.dist x y
  | .one => G.dist x y + 1

theorem adj_of_mem_layer {i : Layer} {u : V} (hu : u ∈ layerSet G x y i) : G.Adj x u := by
  cases i with
  | neg => exact hu.1.1
  | zero => exact hu.1.1
  | one => exact hu.1.1.1

/-- The paper's graph `Bⁱ(x,y)`. -/
def layerGraph (i : Layer) : SimpleGraph (layerSet G x y i ⊕ layerSet G y x i) :=
  bipartiteGraph fun a b => G.dist a.val b.val = target G x y i

def LayerPerfectMatching (i : Layer) : Prop :=
  ∃ M : (layerGraph G x y i).Subgraph, M.IsPerfectMatching

/-- A layer has a perfect matching exactly when its tagged parts admit
an edge-respecting equivalence. -/
theorem layerPerfectMatching_iff_equiv (i : Layer) :
    LayerPerfectMatching G x y i ↔
      ∃ e : layerSet G x y i ≃ layerSet G y x i,
        ∀ a, (layerGraph G x y i).Adj (.inl a) (.inr (e a)) :=
  perfectMatching_iff_equiv _

def MixedPair (u w : V) : Prop :=
  ((u ∈ gammaStar G x y ∧ w ∈ gammaPlus G y x) ∨
   (u ∈ gammaPlus G x y ∧ w ∈ gammaStar G y x)) ∧ G.dist u w = G.dist x y

def EligibleMixedPair (u w : V) : Prop :=
  MixedPair G x y u w ∧ u ∉ gammaZero G x y ∧ w ∉ gammaZero G y x

private def coveredBy {i : Layer} (C : Set (layerSet G x y i ⊕ layerSet G y x i))
    (u w : V) : Prop :=
  (∃ hu, Sum.inl (⟨u, hu⟩ : layerSet G x y i) ∈ C) ∨
  (∃ hw, Sum.inr (⟨w, hw⟩ : layerSet G y x i) ∈ C)

/-- The minimum-cover condition of Definition 5.3. -/
def CoveringCondition : Prop :=
  ∃ (Cneg : Set (layerSet G x y .neg ⊕ layerSet G y x .neg))
    (Cone : Set (layerSet G x y .one ⊕ layerSet G y x .one)),
    (layerGraph G x y .neg).IsVertexCover Cneg ∧
    Cneg.encard = (layerGraph G x y .neg).vertexCoverNum ∧
    (layerGraph G x y .one).IsVertexCover Cone ∧
    Cone.encard = (layerGraph G x y .one).vertexCoverNum ∧
    ∀ u w, EligibleMixedPair G x y u w →
      coveredBy G x y Cneg u w ∨ coveredBy G x y Cone u w

private theorem coveringCondition_of_no_eligibleMixed
    (h : ∀ u w, ¬ EligibleMixedPair G x y u w) : CoveringCondition G x y := by
  obtain ⟨Cneg, hnCard, hnCover⟩ := (layerGraph G x y .neg).vertexCoverNum_exists
  obtain ⟨Cone, hoCard, hoCover⟩ := (layerGraph G x y .one).vertexCoverNum_exists
  exact ⟨Cneg, Cone, hnCover, hnCard, hoCover, hoCard, fun u w huw => (h u w huw).elim⟩

/-- Tameness in the equivalent form of Lemma 5.2. -/
def TameAt : Prop :=
  Nat.card (G.neighborSet x) = Nat.card (G.neighborSet y) ∧
    ∀ i, LayerPerfectMatching G x y i

def StronglyTameAt : Prop := TameAt G x y ∧ CoveringCondition G x y

theorem stronglyTameAt_of_no_eligibleMixed (ht : TameAt G x y)
    (h : ∀ u w, ¬ EligibleMixedPair G x y u w) : StronglyTameAt G x y :=
  ⟨ht, coveringCondition_of_no_eligibleMixed G x y h⟩

end MatchingLayers

section KneserClasses

variable {n k : ℕ}

private theorem map_eq_self_of_fixes {α : Type*} {S : Finset α} {p : Equiv.Perm α}
    (h : ∀ x ∈ S, p x = x) : S.map p.toEmbedding = S := by
  apply eq_of_subset_of_card_le _ (by simp)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  simpa only [Equiv.toEmbedding_apply, h x hx] using hx

/-- Move one subset to another of the same size, fixing the complement of the ambient set. -/
private theorem exists_perm_map_subset {α : Type*} {S P Q : Finset α}
    (hP : P ⊆ S) (hQ : Q ⊆ S) (hc : P.card = Q.card) :
    ∃ p : Equiv.Perm α, P.map p.toEmbedding = Q ∧ ∀ x ∉ S, p x = x := by
  classical
  let e : P ≃ Q := P.equivOfCardEq hc
  let f (x : P) : S := ⟨x.val, hP x.property⟩
  let g (x : P) : S := ⟨(e x).val, hQ (e x).property⟩
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair f g
    (fun _ _ h => Subtype.ext (congrArg (fun x : S => x.val) h))
    (fun _ _ h => e.injective (Subtype.ext (congrArg (fun x : S => x.val) h)))
  let p : Equiv.Perm α := q.subtypeCongr (Equiv.refl _)
  refine ⟨p, eq_of_subset_of_card_le ?_ (by simp [hc]), ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    change p x ∈ Q
    rw [Equiv.Perm.subtypeCongr.left_apply _ _ (hP hx)]
    exact hq ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).property
  · intro x hx
    exact Equiv.Perm.subtypeCongr.right_apply _ _ hx

private theorem map_eq_self_of_subset_of_fixes_outside {α : Type*} {S T : Finset α}
    {p : Equiv.Perm α} (hST : S ⊆ T) (hp : ∀ x ∉ S, p x = x) :
    T.map p.toEmbedding = T := by
  classical
  apply eq_of_subset_of_card_le _ (by simp)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  change p x ∈ T
  by_contra hy
  have he := hp (p x) (fun h => hy (hST h))
  have hxp : p x = x := p.injective he
  exact hy (by rwa [hxp])

private def permVertex (p : Equiv.Perm (Fin n)) : Equiv.Perm (Vertex n k) :=
  p.finsetCongr.subtypeEquiv (fun S => by simp [Equiv.finsetCongr_apply])

@[simp] private theorem permVertex_val (p : Equiv.Perm (Fin n)) (A : Vertex n k) :
    (permVertex p A).val = A.val.map p.toEmbedding := rfl

private theorem overlap_permVertex (p : Equiv.Perm (Fin n)) (A B : Vertex n k) :
    overlap (permVertex p A) (permVertex p B) = overlap A B := by
  simp only [overlap, permVertex_val, ← map_inter, card_map]

private def permGraph (hk : 0 < k) (p : Equiv.Perm (Fin n)) : graph (n := n) hk ≃g graph (n := n) hk where
  toEquiv := permVertex p
  map_rel_iff' := by
    intro U W
    change Disjoint (U.val.map p.toEmbedding) (W.val.map p.toEmbedding) ↔
      Disjoint U.val W.val
    simp [disjoint_iff_inter_eq_empty, ← map_inter]

private theorem dist_permVertex (hk : 0 < k) (hn : 2 * k < n)
    (p : Equiv.Perm (Fin n)) (U W : Vertex n k) :
    (graph hk).dist (permVertex p U) (permVertex p W) = (graph hk).dist U W := by
  rw [dist_eq hk hn, dist_eq hk hn, overlap_permVertex]

private theorem inClass_permVertex (hk : 0 < k) (p : Equiv.Perm (Fin n))
    (A B U : Vertex n k) (i : ℕ) :
    InClass hk (permVertex p A) (permVertex p B) i (permVertex p U) ↔ InClass hk A B i U := by
  unfold InClass
  rw [overlap_permVertex, overlap_permVertex]
  exact and_congr ((permGraph hk p).map_rel_iff) Iff.rfl

/-- The permutations fixing the two centers act transitively on each neighbor class. -/
private theorem exists_permVertex_of_inClass (hk : 0 < k)
    {A B U W : Vertex n k} {i : ℕ} (hU : InClass hk A B i U) (hW : InClass hk A B i W) :
    ∃ p : Equiv.Perm (Fin n), permVertex p A = A ∧ permVertex p B = B ∧ permVertex p U = W := by
  let P := U.val ∩ B.val
  let P' := W.val ∩ B.val
  let Q := U.val \ B.val
  let Q' := W.val \ B.val
  have hSide {X : Vertex n k} (hX : InClass hk A B i X) : X.val ∩ B.val ⊆ B.val \ A.val :=
    fun _ hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      fun ha => (Finset.disjoint_left.mp hX.1) ha (mem_inter.mp hx).1⟩
  have hOut {X : Vertex n k} (hX : InClass hk A B i X) : X.val \ B.val ⊆ outside A B :=
    fun _ hx => mem_sdiff.mpr ⟨mem_univ _, fun hab => (mem_union.mp hab).elim
      (fun ha => (Finset.disjoint_left.mp hX.1) ha (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2⟩
  have hPc : P.card = P'.card := Nat.add_right_cancel (hU.2.trans hW.2.symm)
  have hQc : Q.card = Q'.card := (outsidePart_card hk hU).trans (outsidePart_card hk hW).symm
  obtain ⟨p, hp, hpf⟩ := exists_perm_map_subset (hSide hU) (hSide hW) hPc
  obtain ⟨q, hq, hqf⟩ := exists_perm_map_subset (hOut hU) (hOut hW) hQc
  have hpA : A.val.map p.toEmbedding = A.val :=
    map_eq_self_of_fixes fun x hx => hpf x (fun hs => (mem_sdiff.mp hs).2 hx)
  have hpB : B.val.map p.toEmbedding = B.val :=
    map_eq_self_of_subset_of_fixes_outside sdiff_subset hpf
  have hqA : A.val.map q.toEmbedding = A.val :=
    map_eq_self_of_fixes fun x hx => hqf x
      (fun hs => (mem_sdiff.mp hs).2 (mem_union_left _ hx))
  have hqB : B.val.map q.toEmbedding = B.val :=
    map_eq_self_of_fixes fun x hx => hqf x
      (fun hs => (mem_sdiff.mp hs).2 (mem_union_right _ hx))
  have hpQ : Q.map p.toEmbedding = Q :=
    map_eq_self_of_fixes fun x hx => hpf x (fun hs => (mem_sdiff.mp hx).2 (mem_sdiff.mp hs).1)
  have hqP : P'.map q.toEmbedding = P' :=
    map_eq_self_of_fixes fun x hx => hqf x
      (fun hs => (mem_sdiff.mp hs).2 (mem_union_right _ (mem_inter.mp hx).2))
  refine ⟨p.trans q, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [permVertex_val, Equiv.trans_toEmbedding, ← map_map, hpA, hqA]
  · rw [permVertex_val, Equiv.trans_toEmbedding, ← map_map, hpB, hqB]
  · have hUeq : Q ∪ P = U.val := sdiff_union_inter _ _
    have hWeq : Q' ∪ P' = W.val := sdiff_union_inter _ _
    rw [permVertex_val, Equiv.trans_toEmbedding, ← map_map, ← hUeq, map_union, hpQ, hp, map_union, hq, hqP, hWeq]

private def permClass (hk : 0 < k) {A B : Vertex n k} (p : Equiv.Perm (Fin n))
    (hpA : permVertex p A = A) (hpB : permVertex p B = B) (i : ℕ) :
    Equiv.Perm (NeighborClass hk A B i) :=
  (permVertex p).subtypeEquiv (fun U => by
    have h := inClass_permVertex hk p A B U i
    rw [hpA, hpB] at h
    exact h.symm)

/-- Kneser graphs have equal degree at the two centers. -/
theorem card_neighborSet_eq (hk : 0 < k) (A B : Vertex n k) :
    Nat.card ((graph hk).neighborSet A) = Nat.card ((graph hk).neighborSet B) := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq A.val B.val (A.property.trans B.property.symm)
  have hAB : permVertex p A = B := Subtype.ext hp
  apply Nat.card_congr
  apply (permVertex p).subtypeEquiv
  intro U
  change (graph hk).Adj A U ↔ (graph hk).Adj B (permVertex p U)
  rw [← hAB]
  exact ((permGraph hk p).map_rel_iff).symm

private theorem card_filter_congr {α : Type*} [Fintype α]
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (e : Equiv.Perm α) (h : ∀ a, P a ↔ Q (e a)) :
    (univ.filter P).card = (univ.filter Q).card :=
  Finset.card_equiv e (by simp [h])

/-- An edge at a prescribed distance in a same-index class block extends to an
edge-respecting bijection of the whole block. -/
private theorem exists_oppositeClassEquiv_of_witness (hk : 0 < k) (hn : 2 * k < n)
    {A B : Vertex n k} {i d : ℕ}
    {U : NeighborClass hk A B i} {W : NeighborClass hk B A i}
    (hUW : (graph hk).dist U.val W.val = d) :
    ∃ e : NeighborClass hk A B i ≃ NeighborClass hk B A i,
      ∀ a, (graph hk).dist a.val (e a).val = d := by
  classical
  let r (a : NeighborClass hk A B i) (b : NeighborClass hk B A i) :=
    (graph hk).dist a.val b.val = d
  let leftDegree := (univ.bipartiteAbove r U).card
  let rightDegree := (univ.bipartiteBelow r W).card
  have hl (a : NeighborClass hk A B i) : (univ.bipartiteAbove r a).card = leftDegree := by
    obtain ⟨p, hpA, hpB, hp⟩ := exists_permVertex_of_inClass hk a.property U.property
    apply card_filter_congr (permClass hk p hpB hpA i)
    intro b
    change (graph hk).dist a.val b.val = d ↔
      (graph hk).dist U.val (permVertex p b.val) = d
    rw [← hp, dist_permVertex hk hn]
  have hr (b : NeighborClass hk B A i) : (univ.bipartiteBelow r b).card = rightDegree := by
    obtain ⟨p, hpB, hpA, hp⟩ := exists_permVertex_of_inClass hk b.property W.property
    apply card_filter_congr (permClass hk p hpA hpB i)
    intro a
    change (graph hk).dist a.val b.val = d ↔
      (graph hk).dist (permVertex p a.val) W.val = d
    rw [← hp, dist_permVertex hk hn]
  have hc := card_opposite_neighborClass hk hn.le A B i
  have hd : 0 < leftDegree := card_pos.mpr ⟨W, (mem_bipartiteAbove (r := r)).mpr ⟨mem_univ _, hUW⟩⟩
  have hcounts := card_mul_eq_card_mul r (fun a _ => hl a) (fun b _ => hr b)
  rw [card_univ, card_univ, ← hc] at hcounts
  have he : leftDegree = rightDegree :=
    Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨U⟩) hcounts
  exact exists_equiv_of_degree r hc hd (fun a => (hl a).ge) (fun b => (hr b).trans he.symm |>.le)

end KneserClasses


section KneserLayerMatching

open MatchingLayers

variable {n k : ℕ}

private theorem mem_layer_permVertex (hk : 0 < k) (hn : 2 * k < n) (p : Equiv.Perm (Fin n))
    (A B U : Vertex n k) (i : Layer) :
    permVertex p U ∈ layerSet (graph hk) (permVertex p A) (permVertex p B) i ↔
      U ∈ layerSet (graph hk) A B i := by
  let e := permVertex (k := k) p
  have ha (X Y : Vertex n k) : (graph hk).Adj (e X) (e Y) ↔ (graph hk).Adj X Y :=
    (permGraph hk p).map_rel_iff
  have hd (X Y : Vertex n k) : (graph hk).dist (e X) (e Y) = (graph hk).dist X Y :=
    dist_permVertex hk hn p X Y
  have hStar (X Y Z : Vertex n k) :
      e Z ∈ gammaStar (graph hk) (e X) (e Y) ↔ Z ∈ gammaStar (graph hk) X Y := by
    simp only [gammaStar, Set.mem_ofPred_eq, ha, hd]
  have hPlus (X Y Z : Vertex n k) :
      e Z ∈ gammaPlus (graph hk) (e X) (e Y) ↔ Z ∈ gammaPlus (graph hk) X Y := by
    simp only [gammaPlus, Set.mem_ofPred_eq, ha, hd]
  have hZero (X Y Z : Vertex n k) :
      e Z ∈ gammaZero (graph hk) (e X) (e Y) ↔ Z ∈ gammaZero (graph hk) X Y := by
    unfold gammaZero
    simp only [Set.mem_ofPred_eq, hPlus, hd X Y]
    apply and_congr_right'
    apply Iff.symm
    apply e.exists_congr
    intro w
    rw [hPlus, hd]
  change e U ∈ layerSet (graph hk) (e A) (e B) i ↔ _
  cases i with
  | neg =>
    simp only [layerSet, gammaNeg, Set.mem_ofPred_eq, hStar, hd A B]
    apply and_congr_right'
    apply Iff.symm
    apply e.exists_congr
    intro w
    rw [hStar, hd]
  | zero => exact hZero A B U
  | one =>
    simp only [layerSet, gammaOne, Set.mem_ofPred_eq, Set.mem_sdiff, hPlus, hZero, hd A B]
    apply and_congr_right'
    apply Iff.symm
    apply e.exists_congr
    intro w
    rw [hPlus, hZero, hd]

/-- A class either lies entirely in a matching layer or misses that layer. -/
private theorem mem_layer_iff_of_inClass (hk : 0 < k) (hn : 2 * k < n) {A B U W : Vertex n k} {i : ℕ}
    (hU : InClass hk A B i U) (hW : InClass hk A B i W) (l : Layer) :
    U ∈ layerSet (graph hk) A B l ↔ W ∈ layerSet (graph hk) A B l := by
  obtain ⟨p, hpA, hpB, hp⟩ := exists_permVertex_of_inClass hk hU hW
  have h := mem_layer_permVertex hk hn p A B U l
  rw [hpA, hpB, hp] at h
  exact h.symm

private def layerClassEquiv (hk : 0 < k) (A B : Vertex n k)
    (L : Set (Vertex n k)) (hL : ∀ u ∈ L, (graph hk).Adj A u) :
    L ≃ (Σ i, {u : NeighborClass hk A B i // u.val ∈ L}) :=
  let index (u : L) := ((B.val \ A.val) \ u.val.val).card
  (Equiv.sigmaFiberEquiv index).symm.trans (Equiv.sigmaCongrRight fun i => {
    toFun := fun u =>
      ⟨⟨u.val.val, (inClass_iff_omitted hk A B u.val.val i).mpr
        ⟨hL _ u.val.property, u.property⟩⟩, u.val.property⟩
    invFun := fun u =>
      ⟨⟨u.val.val, u.property⟩, ((inClass_iff_omitted hk A B u.val.val i).mp u.val.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl })

/-- A same-index witness in every class meeting either side of the layer yields
a perfect matching of the whole layer graph. -/
theorem layerPerfectMatching_of_classWitnesses (hk : 0 < k) (hn : 2 * k < n)
    (A B : Vertex n k) (l : Layer)
    (hw : ∀ i : ℕ,
      ((∃ u : NeighborClass hk A B i, u.val ∈ layerSet (graph hk) A B l) ∨
       (∃ w : NeighborClass hk B A i, w.val ∈ layerSet (graph hk) B A l)) →
      ∃ (u : NeighborClass hk A B i) (w : NeighborClass hk B A i),
        u.val ∈ layerSet (graph hk) A B l ∧ w.val ∈ layerSet (graph hk) B A l ∧
        (graph hk).dist u.val w.val = target (graph hk) A B l) :
    LayerPerfectMatching (graph hk) A B l := by
  classical
  let L := layerSet (graph hk) A B l
  let R := layerSet (graph hk) B A l
  let LC i := {u : NeighborClass hk A B i // u.val ∈ L}
  let RC i := {w : NeighborClass hk B A i // w.val ∈ R}
  have hblock (i : ℕ) : ∃ e : LC i ≃ RC i,
      ∀ a, (graph hk).dist a.val.val (e a).val.val = target (graph hk) A B l := by
    by_cases hi : Nonempty (LC i) ∨ Nonempty (RC i)
    · have hactive : (∃ u : NeighborClass hk A B i, u.val ∈ L) ∨
          (∃ w : NeighborClass hk B A i, w.val ∈ R) := by
        rcases hi with ⟨⟨u, hu⟩⟩ | ⟨⟨w, hw⟩⟩
        · exact Or.inl ⟨u, hu⟩
        · exact Or.inr ⟨w, hw⟩
      obtain ⟨u, w, hu, hw, hdist⟩ := hw i hactive
      obtain ⟨e, he⟩ := exists_oppositeClassEquiv_of_witness hk hn hdist
      refine ⟨e.subtypeEquiv (fun a => ?_), fun a => he a.val⟩
      exact (mem_layer_iff_of_inClass hk hn a.property u.property l).trans
        (iff_of_true hu ((mem_layer_iff_of_inClass hk hn w.property (e a).property l).mp hw))
    · let : IsEmpty (LC i) := ⟨fun a => hi (Or.inl ⟨a⟩)⟩
      let : IsEmpty (RC i) := ⟨fun b => hi (Or.inr ⟨b⟩)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _, isEmptyElim⟩
  let eL := layerClassEquiv hk A B L (fun _ hu => adj_of_mem_layer _ _ _ hu)
  let eR := layerClassEquiv hk B A R (fun _ hw => adj_of_mem_layer _ _ _ hw)
  let f (i : ℕ) := (hblock i).choose
  let e := eL.trans ((Equiv.sigmaCongrRight f).trans eR.symm)
  apply (perfectMatching_iff_equiv _).mpr
  refine ⟨e, fun u => ?_⟩
  exact (hblock (eL u).fst).choose_spec (eL u).snd

/-- A larger left class contained in a layer cannot be matched if every layer
edge from that class reaches a single strictly smaller right class. -/
theorem no_layerPerfectMatching_of_class_card_lt (hk : 0 < k)
    {A B : Vertex n k} {l : Layer} {i j : ℕ}
    (hleft : ∀ a : NeighborClass hk A B i, a.val ∈ layerSet (graph hk) A B l)
    (hright : ∀ b : NeighborClass hk B A j, b.val ∈ layerSet (graph hk) B A l)
    (hcard : Fintype.card (NeighborClass hk B A j) < Fintype.card (NeighborClass hk A B i))
    (honly : ∀ (a : NeighborClass hk A B i) (b : layerSet (graph hk) B A l),
      (graph hk).dist a.val b.val = target (graph hk) A B l → InClass hk B A j b.val) :
    ¬ LayerPerfectMatching (graph hk) A B l := by
  let left : NeighborClass hk A B i ↪ layerSet (graph hk) A B l :=
    ⟨fun a => ⟨a.val, hleft a⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : layerSet (graph hk) A B l => a.val) h)⟩
  let right : NeighborClass hk B A j ↪ layerSet (graph hk) B A l :=
    ⟨fun b => ⟨b.val, hright b⟩,
      fun _ _ h => Subtype.ext (congrArg (fun b : layerSet (graph hk) B A l => b.val) h)⟩
  refine no_perfectMatching_of_card_lt _ left right ?_ ?_
  · simpa only [Nat.card_eq_fintype_card] using hcard
  · intro a b hab
    exact ⟨⟨b.val, honly a b hab⟩, Subtype.ext rfl⟩

end KneserLayerMatching

end D5.S3.Combinatorics.Graph.Kneser
