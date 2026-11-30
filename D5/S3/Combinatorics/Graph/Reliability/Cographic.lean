/- GID: D5/S3/Combinatorics/Graph/Reliability/Cographic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Reliability/Cographic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Matroids/LinearRado]
   utility: none
   digest: Cographic face independence and squarefree spanning for labelled multigraphs. -/

import Mathlib.Combinatorics.Graph.Connected.EdgeCut
import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finsupp.Order
import D5.S3.Combinatorics.Matroids.LinearRado

/-! Labelled edge deletion, binary cycle columns, and the cographic quotient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Reliability

section Quotient

open Finset Submodule Module
open scoped Pointwise

variable {Vertex Edge : Type*} (G : Graph Vertex Edge)

abbrev Vertices := G.vertexSet
abbrev Edges := G.edgeSet

/-- A spanning deletion is disconnected when a nontrivial vertex cut has no surviving edge. -/
def DisconnectedAfter (S : Finset (Edges G)) : Prop :=
  ∃ U : Set (Vertices G), U.Nonempty ∧ Uᶜ.Nonempty ∧
    ∀ x ∈ U, ∀ y ∉ U, ∀ e : Edges G,
      G.IsLink e.1 x.1 y.1 → e ∈ S

/-- Edge support of a nonempty closed walk with distinct cyclic vertices and edge labels. -/
def IsSimpleCycle (S : Finset (Edges G)) : Prop :=
  ∃ n : ℕ, ∃ v : Fin (n + 1) ↪ Vertices G, ∃ e : Fin (n + 1) ↪ Edges G,
    (∀ i, G.IsLink (e i).1 (v i).1 (v (finRotate (n + 1) i)).1) ∧
      S = univ.map e

abbrev EdgePolynomials := MvPolynomial (Edges G) (ZMod 2)

noncomputable def cutIdeal : Ideal (EdgePolynomials G) :=
  Ideal.span {p | ∃ S : Finset (Edges G), DisconnectedAfter G S ∧
    p = ∏ e ∈ S, MvPolynomial.X e}

noncomputable def cycleIdeal : Ideal (EdgePolynomials G) :=
  Ideal.span {p | ∃ S : Finset (Edges G), IsSimpleCycle G S ∧
    p = ∑ e ∈ S, MvPolynomial.X e}

abbrev CographicAlgebra := EdgePolynomials G ⧸ (cutIdeal G ⊔ cycleIdeal G)

noncomputable def edgeVariable (e : Edges G) : CographicAlgebra G :=
  Ideal.Quotient.mkₐ (ZMod 2) (cutIdeal G ⊔ cycleIdeal G) (MvPolynomial.X e)

noncomputable def degreePiece (i : ℕ) : Submodule (ZMod 2) (CographicAlgebra G) :=
  (MvPolynomial.homogeneousSubmodule (Edges G) (ZMod 2) i).map
    (Ideal.Quotient.mkₐ (ZMod 2) (cutIdeal G ⊔ cycleIdeal G)).toLinearMap

theorem sum_edgeVariable_eq_zero {S : Finset (Edges G)} (hS : IsSimpleCycle G S) :
    ∑ e ∈ S, edgeVariable G e = 0 := by
  unfold edgeVariable
  rw [← map_sum]
  change Ideal.Quotient.mk _ (∑ e ∈ S, MvPolynomial.X e) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (show cycleIdeal G ≤ cutIdeal G ⊔ cycleIdeal G from le_sup_right)
    (Ideal.subset_span ⟨S, hS, rfl⟩)

private theorem prod_edgeVariable_eq_zero {S : Finset (Edges G)} (hS : DisconnectedAfter G S) :
    ∏ e ∈ S, edgeVariable G e = 0 := by
  unfold edgeVariable
  rw [← map_prod]
  change Ideal.Quotient.mk _ (∏ e ∈ S, MvPolynomial.X e) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (show cutIdeal G ≤ cutIdeal G ⊔ cycleIdeal G from le_sup_left)
    (Ideal.subset_span ⟨S, hS, rfl⟩)

theorem prod_edgeVariable_mem_degreePiece (S : Finset (Edges G)) :
    (∏ e ∈ S, edgeVariable G e) ∈ degreePiece G S.card := by
  unfold edgeVariable
  rw [← map_prod]
  refine mem_map.mpr ⟨∏ e ∈ S, MvPolynomial.X e, ?_, rfl⟩
  rw [MvPolynomial.mem_homogeneousSubmodule]
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (MvPolynomial.isHomogeneous_one (Edges G) (ZMod 2) :
      (1 : EdgePolynomials G).IsHomogeneous 0)
  | insert e S he ih =>
      rw [Finset.prod_insert he, Finset.card_insert_of_notMem he, Nat.add_comm S.card 1]
      exact (MvPolynomial.isHomogeneous_X (ZMod 2) e).mul ih

end Quotient

section Deletion

open scoped Sym2

variable {Vertex Edge : Type*} {G : Graph Vertex Edge}

/-- Delete precisely the given edge labels, retaining the whole vertex set. -/
def spanningDeletion (G : Graph Vertex Edge) (S : Finset (Edges G)) : Graph Vertex Edge :=
  G.deleteEdges (Subtype.val '' (S : Set (Edges G)))

@[simp] private theorem spanningDeletion_isLink (S : Finset (Edges G)) {e : Edges G} {x y : Vertex} :
    (spanningDeletion G S).IsLink e.1 x y ↔ G.IsLink e.1 x y ∧ e ∉ S := by
  simp [spanningDeletion]

private theorem disconnectedAfter_iff_not_preconnected (S : Finset (Edges G)) :
    DisconnectedAfter G S ↔ ¬ (spanningDeletion G S).toSimpleGraph.Preconnected := by
  let H := (spanningDeletion G S).toSimpleGraph
  change DisconnectedAfter G S ↔ ¬ H.Preconnected
  constructor
  · rintro ⟨U, ⟨x, hx⟩, ⟨y, hy⟩, hcut⟩ hcon
    have stay {a b : Vertices G} (h : H.Adj a b) (ha : a ∈ U) : b ∈ U := by
      obtain ⟨_, e, he⟩ := h
      have hl : G.IsLink e a.1 b.1 := (Graph.deleteEdges_isLink ..).mp he |>.1
      by_contra hb
      exact (spanningDeletion_isLink S (e := ⟨e, hl.edge_mem⟩)).mp he |>.2
        (hcut a ha b hb ⟨e, hl.edge_mem⟩ hl)
    have propagate {a b : Vertices G} (p : H.Walk a b) : a ∈ U → b ∈ U := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (stay h ha)
    obtain ⟨p⟩ := hcon x y
    exact hy (propagate p hx)
  · intro hcon
    obtain ⟨x, y, hxy⟩ := not_forall.mp hcon |>.imp fun _ hx => not_forall.mp hx
    refine ⟨{z | H.Reachable x z}, ⟨x, SimpleGraph.Reachable.rfl⟩, ⟨y, hxy⟩, ?_⟩
    intro a ha b hb e he
    by_contra heS
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    exact hb (ha.trans (show H.Adj a b from
      ⟨hab, e.1, (spanningDeletion_isLink S).mpr ⟨he, heS⟩⟩).reachable)

private theorem deletable_iff_connected [Nonempty (Vertices G)] (S : Finset (Edges G)) :
    (¬ DisconnectedAfter G S) ↔ (spanningDeletion G S).toSimpleGraph.Connected := by
  rw [disconnectedAfter_iff_not_preconnected, not_not]
  let hV : Nonempty (spanningDeletion G S).vertexSet := ‹Nonempty (Vertices G)›
  exact ⟨fun h => ({ preconnected := h, nonempty := hV } : (spanningDeletion G S).toSimpleGraph.Connected), fun h => h.preconnected⟩

/-- The unordered endpoints of a labelled edge. -/
noncomputable def edgeEnds (e : Edges G) : Sym2 (Vertices G) :=
  let h := G.exists_isLink_of_mem_edgeSet e.property
  s(⟨h.choose, h.choose_spec.choose_spec.left_mem⟩,
    ⟨h.choose_spec.choose, h.choose_spec.choose_spec.right_mem⟩)

private theorem edgeEnds_eq_of_isLink {e : Edges G} {x y : Vertices G}
    (h : G.IsLink e.1 x.1 y.1) : edgeEnds e = s(x, y) := by
  unfold edgeEnds
  let h' := G.exists_isLink_of_mem_edgeSet e.property
  rcases h'.choose_spec.choose_spec.eq_and_eq_or_eq_and_eq h with hh | hh
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hh.1, Subtype.ext hh.2⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hh.1, Subtype.ext hh.2⟩)

private theorem isLink_of_edgeEnds_eq {e : Edges G} {x y : Vertices G}
    (h : edgeEnds e = s(x, y)) : G.IsLink e.1 x.1 y.1 := by
  obtain ⟨u, v, hu⟩ := G.exists_isLink_of_mem_edgeSet e.property
  have hu' : edgeEnds e = s((⟨u, hu.left_mem⟩ : Vertices G), ⟨v, hu.right_mem⟩) :=
    edgeEnds_eq_of_isLink hu
  rcases Sym2.eq_iff.mp (hu'.symm.trans h) with hh | hh
  · simpa only [← congrArg Subtype.val hh.1, ← congrArg Subtype.val hh.2] using hu
  · simpa only [← congrArg Subtype.val hh.1, ← congrArg Subtype.val hh.2] using hu.symm

private theorem exists_edgeEnds_of_mem_simpleGraph {H : SimpleGraph (Vertices G)}
    (h : H ≤ G.toSimpleGraph) (a : H.edgeSet) : ∃ e : Edges G, edgeEnds e = a.1 := by
  obtain ⟨z, hz⟩ := a
  induction z using Sym2.inductionOn with
  | hf x y =>
    obtain ⟨_, e, he⟩ := h ((SimpleGraph.mem_edgeSet ..).mp hz)
    exact ⟨⟨e, he.edge_mem⟩, edgeEnds_eq_of_isLink he⟩

private theorem card_simple_edgeSet_le (H : Graph Vertex Edge) [Finite (Edges H)] :
    Nat.card H.toSimpleGraph.edgeSet ≤ Nat.card (Edges H) := by
  classical
  let f (a : H.toSimpleGraph.edgeSet) :=
    (exists_edgeEnds_of_mem_simpleGraph le_rfl a).choose
  have hf (a : H.toSimpleGraph.edgeSet) : edgeEnds (f a) = a.1 :=
    (exists_edgeEnds_of_mem_simpleGraph le_rfl a).choose_spec
  exact Nat.card_le_card_of_injective f (fun a b hab => Subtype.ext
    ((hf a).symm.trans ((congrArg edgeEnds hab).trans (hf b))))

theorem deletable_size_bound [Fintype (Edges G)] [Fintype (Vertices G)]
    (S : Finset (Edges G)) (hS : ¬ DisconnectedAfter G S) :
    S.card + Fintype.card (Vertices G) - 1 ≤ Fintype.card (Edges G) := by
  classical
  by_cases hV : Nonempty (Vertices G)
  · let H := spanningDeletion G S
    let surviving : Edges H ≃ {e : Edges G // e ∉ S} :=
      { toFun := fun e => ⟨⟨e.1, e.2.1⟩, fun he => e.2.2 ⟨⟨e.1, e.2.1⟩, he, rfl⟩⟩
        invFun := fun e => ⟨e.1.1, e.1.2, by simpa [spanningDeletion] using e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let : Finite (Edges H) := Finite.of_equiv _ surviving.symm
    have hcount : Nat.card (Edges H) = Fintype.card (Edges G) - S.card := by
      rw [Nat.card_congr surviving, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_coe]
    have hc := (deletable_iff_connected S).mp hS |>.card_vert_le_card_edgeSet_add_one
    have he := card_simple_edgeSet_le H
    change Nat.card (Vertices G) ≤ Nat.card H.toSimpleGraph.edgeSet + 1 at hc
    rw [Nat.card_eq_fintype_card] at hc
    have hs := Finset.card_le_univ S
    omega
  · have : IsEmpty (Vertices G) := not_nonempty_iff.mp hV
    simpa using (Nat.sub_le S.card 1).trans (Finset.card_le_univ S)

end Deletion

section SpanningTree

open Finset
open scoped Sym2

variable {V E : Type*} {G : Graph V E}
variable [Fintype (Edges G)] [Fintype (Vertices G)]

theorem exists_deletable_of_rank_size (hG : G.toSimpleGraph.Connected) :
    ∃ S : Finset (Edges G), ¬ DisconnectedAfter G S ∧
      S.card = Fintype.card (Edges G) + 1 - Fintype.card (Vertices G) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  let lift (a : T.edgeSet) : Edges G := (exists_edgeEnds_of_mem_simpleGraph hTG a).choose
  have hlift (a : T.edgeSet) : edgeEnds (lift a) = a.1 :=
    (exists_edgeEnds_of_mem_simpleGraph hTG a).choose_spec
  let embed : T.edgeSet ↪ Edges G :=
    ⟨lift, fun a b he => Subtype.ext ((hlift a).symm.trans ((congrArg edgeEnds he).trans (hlift b)))⟩
  let : Finite T.edgeSet := Finite.of_injective embed embed.injective
  let : Fintype T.edgeSet := Fintype.ofFinite _
  let keep : Finset (Edges G) := univ.map embed
  let S := univ \ keep
  have hcT := hT.card_edgeFinset
  simp only [SimpleGraph.edgeFinset, Set.toFinset_card] at hcT
  change Fintype.card T.edgeSet + 1 = Fintype.card (Vertices G) at hcT
  have hcKeep : keep.card = Fintype.card T.edgeSet := by simp [keep]
  refine ⟨S, ?_, ?_⟩
  · let : Nonempty (Vertices G) := hG.nonempty
    apply (deletable_iff_connected S).mpr
    apply hT.connected.mono
    intro x y hxy
    let a : T.edgeSet := ⟨s(x, y), (SimpleGraph.mem_edgeSet ..).mpr hxy⟩
    have ha : lift a ∈ keep := mem_map.mpr ⟨a, mem_univ _, rfl⟩
    refine ⟨hxy.ne, (lift a).1, (spanningDeletion_isLink S).mpr ⟨?_, ?_⟩⟩
    · exact isLink_of_edgeEnds_eq (hlift a)
    · exact fun hm => (mem_sdiff.mp hm).2 ha
  · have hk := card_le_univ keep
    rw [show S.card = Fintype.card (Edges G) - keep.card from card_compl _]
    omega

end SpanningTree

section Cycles

open Finset
open scoped Sym2

variable {Vertex Edge : Type*} {G : Graph Vertex Edge}

/-- A simple path lifted to labelled edges closes with one additional edge. -/
private theorem exists_simpleCycle_of_path {H : SimpleGraph (Vertices G)} {x y : Vertices G}
    (p : H.Walk x y) (hp : p.IsPath)
    (A : Set (Edges G))
    (lift : ∀ u v, H.Adj u v → ∃ e ∈ A, G.IsLink e.1 u.1 v.1)
    (e : Edges G) (he : e ∉ A) (hclose : G.IsLink e.1 y.1 x.1) :
    ∃ C : Finset (Edges G), IsSimpleCycle G C ∧ e ∈ C ∧
      ∀ f ∈ C, f = e ∨ f ∈ A := by
  classical
  let v : Fin (p.length + 1) ↪ Vertices G :=
    ⟨fun i => p.getVert i, fun i j hij =>
      Fin.ext (hp.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij)⟩
  choose f hfA hfLink using fun i : Fin p.length =>
    lift (p.getVert i) (p.getVert (i + 1)) (p.adj_getVert_succ i.isLt)
  have hfInj : Function.Injective f := by
    intro i j hij
    have hEnds := (edgeEnds_eq_of_isLink (hfLink i)).symm.trans
      ((congrArg edgeEnds hij).trans (edgeEnds_eq_of_isLink (hfLink j)))
    have step (k : Fin p.length) :
        p.edges.get ⟨k.1, by simp [k.isLt]⟩ = s(p.getVert k, p.getVert (k + 1)) :=
      SimpleGraph.Walk.getElem_edges _
    apply Fin.ext
    exact congrArg (fun t : Fin p.edges.length => t.val) (hp.isTrail.edges_nodup.injective_get
      ((step i).trans (hEnds.trans (step j).symm)))
  let a (i : Fin (p.length + 1)) : Edges G :=
    if hi : i.1 < p.length then f ⟨i.1, hi⟩ else e
  have haInj : Function.Injective a := by
    intro i j hij
    by_cases hi : i.1 < p.length <;> by_cases hj : j.1 < p.length
    · exact Fin.ext (congrArg (fun t : Fin p.length => t.val) (hfInj (by simpa [a, hi, hj] using hij)))
    · exact (he ((show f ⟨i.1, hi⟩ = e by simpa [a, hi, hj] using hij) ▸ hfA _)).elim
    · exact (he ((show f ⟨j.1, hj⟩ = e by simpa [a, hi, hj] using hij.symm) ▸ hfA _)).elim
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  let ae : Fin (p.length + 1) ↪ Edges G := ⟨a, haInj⟩
  refine ⟨univ.map ae, ⟨p.length, v, ae, ?_, rfl⟩, ?_, ?_⟩
  · intro i
    change G.IsLink (a i).1 (p.getVert i).1 (p.getVert (finRotate _ i)).1
    by_cases hi : i.1 < p.length
    · have hrot : (finRotate (p.length + 1) i).1 = i.1 + 1 :=
        congrArg Fin.val (finRotate_of_lt hi)
      simpa only [a, dite_eq_left hi, hrot] using hfLink ⟨i.1, hi⟩
    · have hilast : i = Fin.last p.length := Fin.ext (by have := i.isLt; simp; omega)
      subst i
      simpa [a, finRotate_last] using hclose
  · exact mem_map.mpr ⟨Fin.last p.length, mem_univ _, by simp [ae, a]⟩
  · intro g hg
    obtain ⟨i, _, rfl⟩ := mem_map.mp hg
    by_cases hi : i.1 < p.length
    · exact Or.inr (by simpa [ae, a, hi] using hfA ⟨i.1, hi⟩)
    · exact Or.inl (by simp [ae, a, hi])

/-- Each deleted edge has a simple cycle whose other edges all survive a connected deletion. -/
private theorem exists_simpleCycle_meeting_deletion_once {S : Finset (Edges G)}
    (hS : (spanningDeletion G S).toSimpleGraph.Connected) (e : S) :
    ∃ C : Finset (Edges G), IsSimpleCycle G C ∧
      ∀ f : S, f.1 ∈ C ↔ f = e := by
  obtain ⟨y, x, hclose⟩ := G.exists_isLink_of_mem_edgeSet e.1.2
  let u : Vertices G := ⟨x, hclose.right_mem⟩
  let v : Vertices G := ⟨y, hclose.left_mem⟩
  obtain ⟨p, hp⟩ := (hS u v).exists_isPath
  have lift (a b : Vertices G) (hab : (spanningDeletion G S).toSimpleGraph.Adj a b) :
      ∃ f : Edges G, f ∉ S ∧ G.IsLink f.1 a.1 b.1 := by
    obtain ⟨_, f, hf⟩ := hab
    have hfG := (Graph.deleteEdges_isLink ..).mp hf |>.1
    exact ⟨⟨f, hfG.edge_mem⟩, (spanningDeletion_isLink S).mp hf |>.2, hfG⟩
  obtain ⟨C, hC, heC, hrest⟩ :=
    exists_simpleCycle_of_path (G := G) p hp {f | f ∉ S} lift e.1 (fun h => h e.2) hclose
  refine ⟨C, hC, ?_⟩
  intro f
  exact ⟨fun hf => Subtype.ext ((hrest _ hf).resolve_right (fun hn => hn f.2)), fun hf => hf.symm ▸ heC⟩

abbrev BinaryEdges (G : Graph Vertex Edge) := Edges G → ZMod 2

noncomputable def cycleIndicator (C : Finset (Edges G)) : BinaryEdges G := by
  classical
  exact fun e => if e ∈ C then 1 else 0

/-- The value of a vertex potential on the two endpoints of an edge, in characteristic two. -/
noncomputable def edgeBoundary (q : Vertices G → ZMod 2) (e : Edges G) : ZMod 2 :=
  Sym2.lift ⟨fun x y => q x + q y, fun _ _ => add_comm ..⟩ (edgeEnds e)

private theorem edgeBoundary_of_isLink (q : Vertices G → ZMod 2)
    {e : Edges G} {x y : Vertices G} (h : G.IsLink e.1 x.1 y.1) :
    edgeBoundary q e = q x + q y := by
  rw [edgeBoundary, edgeEnds_eq_of_isLink h]
  rfl

/-- Pair an edge vector with the endpoint sums of a vertex potential. -/
noncomputable def boundaryPairing [Fintype (Edges G)] (q : Vertices G → ZMod 2) :
    BinaryEdges G →ₗ[ZMod 2] ZMod 2 where
  toFun z := ∑ e, edgeBoundary q e * z e
  map_add' x y := by simp [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r x := by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

@[simp] private theorem boundaryPairing_apply [Fintype (Edges G)] (q : Vertices G → ZMod 2)
    (z : BinaryEdges G) : boundaryPairing q z = ∑ e, edgeBoundary q e * z e := rfl

private theorem boundaryPairing_cycleIndicator [Fintype (Edges G)] (q : Vertices G → ZMod 2)
    {C : Finset (Edges G)} (hC : IsSimpleCycle G C) :
    boundaryPairing q (cycleIndicator C) = 0 := by
  classical
  obtain ⟨n, v, a, ha, rfl⟩ := hC
  rw [boundaryPairing_apply]
  simp only [cycleIndicator, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [show (univ.filter fun e => e ∈ univ.map a) = univ.map a by ext; simp, sum_map]
  have hboundary (i : Fin (n + 1)) : edgeBoundary q (a i) = q (v i) + q (v (finRotate _ i)) :=
    edgeBoundary_of_isLink q (ha i)
  simp_rw [hboundary, sum_add_distrib]
  have hsum : (∑ i, q (v (finRotate (n + 1) i))) = ∑ i, q (v i) :=
    Equiv.sum_comp (finRotate (n + 1)) (q ∘ v)
  rw [hsum]
  exact CharTwo.add_self_eq_zero _

/-- The cut potential takes value one precisely at crossing edges. -/
noncomputable def cutPotential (U : Set (Vertices G)) (x : Vertices G) : ZMod 2 := by
  classical
  exact if x ∈ U then 1 else 0

private theorem edgeBoundary_cutPotential (U : Set (Vertices G))
    {e : Edges G} {x y : Vertices G} (h : G.IsLink e.1 x.1 y.1) :
    edgeBoundary (cutPotential U) e =
      @ite (ZMod 2) (e.1 ∈ G.edgeCut (Subtype.val '' U)) (Classical.propDecidable _) 1 0 := by
  classical
  rw [edgeBoundary_of_isLink _ h, h.mem_edgeCut_iff]
  have mem (a : Vertices G) : a.1 ∈ Subtype.val '' U ↔ a ∈ U := by simp
  simp only [mem x, mem y, cutPotential]
  split_ifs <;> simp_all [CharTwo.add_self_eq_zero]

end Cycles

section Columns

open Finset Submodule

variable {Vertex Edge I : Type*} {G : Graph Vertex Edge}

/-- Cycle space presented as the span of the actual simple-cycle indicators. -/
noncomputable def binaryCycleSpace (G : Graph Vertex Edge) : Submodule (ZMod 2) (BinaryEdges G) :=
  span _ {z | ∃ C : Finset (Edges G), IsSimpleCycle G C ∧ z = cycleIndicator C}

/-- The binary incidence equations, tested against all vertex potentials. -/
noncomputable def binaryEvenSpace (G : Graph Vertex Edge) [Fintype (Edges G)] :
    Submodule (ZMod 2) (BinaryEdges G) :=
  ⨅ q : Vertices G → ZMod 2, LinearMap.ker (boundaryPairing q)

private theorem mem_binaryEvenSpace [Fintype (Edges G)] (z : BinaryEdges G) :
    z ∈ binaryEvenSpace G ↔ ∀ q : Vertices G → ZMod 2, boundaryPairing q z = 0 := by
  simp [binaryEvenSpace]

private theorem binaryCycleSpace_le_even [Fintype (Edges G)] :
    binaryCycleSpace G ≤ binaryEvenSpace G := by
  apply span_le.mpr
  rintro _ ⟨C, hC, rfl⟩
  exact (mem_binaryEvenSpace _).mpr fun q => boundaryPairing_cycleIndicator q hC

noncomputable def cycleColumn (C : I → Finset (Edges G)) (e : Edges G) : I → ZMod 2 :=
  fun j => cycleIndicator (C j) e

private noncomputable def sparsePairing {S : Finset (Edges G)} (a : S → ZMod 2) :
    BinaryEdges G →ₗ[ZMod 2] ZMod 2 where
  toFun z := ∑ e : S, a e * z e.1
  map_add' x y := by simp [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r x := by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem cycleColumns_independent_iff [Fintype (Edges G)]
    (hG : G.toSimpleGraph.Connected) (C : I → Finset (Edges G))
    (hspan : span (ZMod 2) (Set.range (fun j => cycleIndicator (C j))) = binaryCycleSpace G)
    (S : Finset (Edges G)) :
    LinearIndependent (ZMod 2) (fun e : S => cycleColumn C e.1) ↔ ¬ DisconnectedAfter G S := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli hcut
    obtain ⟨U, hU, hUc, hcut⟩ := hcut
    let q := cutPotential U
    have hcross : ∀ e : Edges G, e.1 ∈ G.edgeCut (Subtype.val '' U) → e ∈ S := by
      rintro e ⟨x, y, hxy, hx, hy⟩
      obtain ⟨x', hx', rfl⟩ := hx
      exact hcut x' hx' ⟨y, hxy.right_mem⟩ (fun h => hy ⟨_, h, rfl⟩) e hxy
    have hwitness : ∃ e : Edges G, e.1 ∈ G.edgeCut (Subtype.val '' U) := by
      by_contra! hempty
      have hc : ¬ DisconnectedAfter G (∅ : Finset (Edges G)) := by
        let : Nonempty (Vertices G) := hG.nonempty
        apply (deletable_iff_connected _).mpr
        have hdel : spanningDeletion G ∅ = G := by
          unfold spanningDeletion
          rw [show Subtype.val '' ((∅ : Finset (Edges G)) : Set (Edges G)) = ∅ by ext; simp,
            Graph.deleteEdges_empty]
        rw [hdel]
        exact hG
      apply hc
      refine ⟨U, hU, hUc, fun x hx y hy e hxy => (hempty e ?_).elim⟩
      exact ⟨x.1, y.1, hxy, ⟨x, hx, rfl⟩, by simpa using hy⟩
    obtain ⟨e₀, he₀⟩ := hwitness
    have hindicator (e : Edges G) :
        edgeBoundary q e = if e.1 ∈ G.edgeCut (Subtype.val '' U) then 1 else 0 := by
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
      exact edgeBoundary_cutPotential U (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
    have hzero (j : I) : boundaryPairing q (cycleIndicator (C j)) = 0 := by
      have hmem : cycleIndicator (C j) ∈ binaryCycleSpace G := hspan ▸ subset_span ⟨j, rfl⟩
      exact (mem_binaryEvenSpace _).mp (binaryCycleSpace_le_even hmem) q
    let a (e : S) := edgeBoundary q e.1
    have hrel : ∑ e : S, a e • cycleColumn C e.1 = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, cycleColumn, a]
      change (∑ e ∈ S.attach, edgeBoundary q e.1 * cycleIndicator (C j) e.1) = 0
      rw [Finset.sum_attach S (fun e => edgeBoundary q e * cycleIndicator (C j) e)]
      have hsub : (∑ e ∈ S, edgeBoundary q e * cycleIndicator (C j) e) =
          ∑ e, edgeBoundary q e * cycleIndicator (C j) e :=
        sum_subset (subset_univ _) (by
          intro e _ he
          simp [hindicator, mt (hcross e) he])
      exact hsub.trans (hzero j)
    have hz := hli a hrel ⟨e₀, hcross e₀ he₀⟩
    exact one_ne_zero ((ite_eq_left he₀).symm.trans
      ((hindicator e₀).symm.trans hz) : (1 : ZMod 2) = 0)
  · intro hS a ha e
    let : Nonempty (Vertices G) := hG.nonempty
    obtain ⟨D, hD, hmem⟩ := exists_simpleCycle_meeting_deletion_once
      ((deletable_iff_connected S).mp hS) e
    let φ := sparsePairing a
    have hrow (j : I) : φ (cycleIndicator (C j)) = 0 := by
      change (∑ f : S, a f * cycleIndicator (C j) f.1) = 0
      simpa only [Finset.sum_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, cycleColumn] using congrFun ha j
    have hsp : binaryCycleSpace G ≤ LinearMap.ker φ := by
      rw [← hspan, span_le]
      rintro _ ⟨j, rfl⟩
      exact hrow j
    have hDzero : φ (cycleIndicator D) = 0 := hsp (subset_span ⟨D, hD, rfl⟩)
    change ∑ f : S, a f * cycleIndicator D f.1 = 0 at hDzero
    simpa only [cycleIndicator, hmem, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true] using hDzero

private theorem cycleColumns_independent_iff_connected [Fintype (Edges G)]
    (hG : G.toSimpleGraph.Connected) (C : I → Finset (Edges G))
    (hspan : span (ZMod 2) (Set.range (fun j => cycleIndicator (C j))) = binaryCycleSpace G)
    (S : Finset (Edges G)) :
    LinearIndependent (ZMod 2) (fun e : S => cycleColumn C e.1) ↔
      (spanningDeletion G S).toSimpleGraph.Connected := by
  let : Nonempty (Vertices G) := hG.nonempty
  exact (cycleColumns_independent_iff hG C hspan S).trans (deletable_iff_connected S)

end Columns

section Basis

open Finset Submodule

variable {Vertex Edge I : Type*} {G : Graph Vertex Edge}

structure IsBinaryCycleBasis (C : I → Finset (Edges G)) : Prop where
  simple : ∀ j, IsSimpleCycle G (C j)
  independent : LinearIndependent (ZMod 2) (fun j => cycleIndicator (C j))
  spans : span (ZMod 2) (Set.range (fun j => cycleIndicator (C j))) = binaryCycleSpace G

theorem IsBinaryCycleBasis.matching [Fintype (Edges G)] [Fintype I]
    {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    (S : Finset (Edges G)) (hS : ¬ DisconnectedAfter G S) :
    ∃ f : S ↪ I, ∀ e : S, e.1 ∈ C (f e) := by
  classical
  obtain ⟨f, hf, hsupport⟩ :=
    D5.S3.Combinatorics.Matroids.LinearRado.independent_support_matching
      (fun e : S => cycleColumn C e.1) ((cycleColumns_independent_iff hG C hC.spans S).mpr hS)
  refine ⟨⟨f, hf⟩, fun e => ?_⟩
  change e.1 ∈ C (f e)
  by_contra he
  exact hsupport e (by simp [cycleColumn, cycleIndicator, he])

end Basis

section ReliabilityPolynomials

open Finset Submodule Module Polynomial
open scoped Pointwise

variable {Vertex Edge I : Type*} {G : Graph Vertex Edge}

noncomputable def deletableSquarefreePiece (G : Graph Vertex Edge) (n : ℕ) :
    Submodule (ZMod 2) (CographicAlgebra G) :=
  span (ZMod 2) {v | ∃ S : Finset (Edges G), S.card = n ∧ ¬ DisconnectedAfter G S ∧
    v = ∏ e ∈ S, edgeVariable G e}

private theorem deletableSquarefreePiece_le_degreePiece (G : Graph Vertex Edge) (n : ℕ) :
    deletableSquarefreePiece G n ≤ degreePiece G n := by
  apply span_le.mpr
  rintro _ ⟨S, rfl, _, rfl⟩
  exact prod_edgeVariable_mem_degreePiece G S

/-- The integer normalized reliability polynomial as the deletion-size transform in (1) and (3). -/
noncomputable def reliabilityH (G : Graph Vertex Edge) [Fintype (Edges G)] [Fintype (Vertices G)] :
    Polynomial ℤ := by
  classical
  let d := Fintype.card (Edges G) + 1 - Fintype.card (Vertices G)
  exact ∑ S ∈ (univ : Finset (Edges G)).powerset.filter (fun S => ¬ DisconnectedAfter G S),
    X ^ S.card * (1 - X) ^ (d - S.card)

/-- The ordinary all-terminal polynomial as a sum of the operational-event weights. -/
noncomputable def reliabilityR (G : Graph Vertex Edge) [Fintype (Edges G)] : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (univ : Finset (Edges G)).powerset.filter (fun S => ¬ DisconnectedAfter G S),
    X ^ S.card * (1 - X) ^ (Fintype.card (Edges G) - S.card)

theorem reliabilityR_factorization [Fintype (Edges G)] [Fintype (Vertices G)]
    (hV : 0 < Fintype.card (Vertices G))
    (hSize : ∀ S : Finset (Edges G), ¬ DisconnectedAfter G S →
      S.card + Fintype.card (Vertices G) - 1 ≤ Fintype.card (Edges G)) :
    reliabilityR G = (1 - X) ^ (Fintype.card (Vertices G) - 1) * reliabilityH G := by
  classical
  unfold reliabilityR reliabilityH
  rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  have h := hSize S (mem_filter.mp hS).2
  have hExp : Fintype.card (Edges G) - S.card =
      (Fintype.card (Vertices G) - 1) +
        (Fintype.card (Edges G) + 1 - Fintype.card (Vertices G) - S.card) := by omega
  rw [hExp, pow_add]
  ac_rfl

end ReliabilityPolynomials

section Squarefree

open Finset Submodule
open MvPolynomial (monomial)

variable {Vertex Edge I : Type*} {G : Graph Vertex Edge}

/-- Restrict the binary cycle incidence matrix to a finite set of edge columns. -/
noncomputable def restrictedCycleMatrix (C : I → Finset (Edges G))
    (S : Finset (Edges G)) : Matrix I S (ZMod 2) := by
  classical
  exact fun j e => if e.1 ∈ C j then 1 else 0

/-- Deletable edge sets have independent columns in the binary cycle incidence matrix. -/
def IndependentDeletableColumns (C : I → Finset (Edges G)) : Prop :=
  ∀ S : Finset (Edges G), ¬ DisconnectedAfter G S →
    LinearIndependent (ZMod 2) (restrictedCycleMatrix C S).col

private noncomputable abbrev quotientMap (G : Graph Vertex Edge) :=
  Ideal.Quotient.mkₐ (ZMod 2) (cutIdeal G ⊔ cycleIdeal G)

private theorem quotient_monomial_one (d : Edges G →₀ ℕ) :
    quotientMap G (monomial d 1) = ∏ e ∈ d.support, edgeVariable G e ^ d e := by
  rw [← MvPolynomial.prod_X_pow_eq_monomial, map_prod]
  simp only [map_pow, edgeVariable, quotientMap]

private theorem quotient_monomial_one_eq_zero {d : Edges G →₀ ℕ}
    (hcut : DisconnectedAfter G d.support) :
    quotientMap G (monomial d 1) = 0 := by
  rw [quotient_monomial_one]
  have hpow (e : Edges G) (he : e ∈ d.support) :
      edgeVariable G e ^ d e = edgeVariable G e * edgeVariable G e ^ (d e - 1) := by
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
    conv_lhs => rw [show d e = 1 + (d e - 1) by omega, pow_add, pow_one]
  rw [Finset.prod_congr rfl hpow, Finset.prod_mul_distrib,
    prod_edgeVariable_eq_zero G hcut, zero_mul]

private theorem support_card_le_degree (d : Edges G →₀ ℕ) :
    d.support.card ≤ d.degree := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones d.support]
  exact Finset.sum_le_sum fun _ he => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)

private theorem support_sub_single {d : Edges G →₀ ℕ} {e : Edges G} (hrepeat : 1 < d e) :
    (d - Finsupp.single e 1).support = d.support := by
  classical
  ext f
  simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply]
  by_cases h : f = e
  · subst f
    simp only [Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne h]

private theorem sum_indicator_smul [Fintype (Edges G)] [DecidableEq (Edges G)] (S : Finset (Edges G)) :
    (∑ e : Edges G, (if e ∈ S then (1 : ZMod 2) else 0) • edgeVariable G e) =
      ∑ e ∈ S, edgeVariable G e := by
  classical
  simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- A row combination isolates the chosen edge on the restricted set of columns. -/
private theorem edgeVariable_eq_neg_sum_outside [Fintype I] [Fintype (Edges G)]
    [DecidableEq (Edges G)]
    (C : I → Finset (Edges G)) (hC : ∀ j, IsSimpleCycle G (C j))
    {S : Finset (Edges G)} (hind : LinearIndependent (ZMod 2) (restrictedCycleMatrix C S).col)
    (e : S) :
    ∃ a : Edges G → ZMod 2,
      edgeVariable G e.1 = -(∑ f ∈ univ \ S, a f • edgeVariable G f) := by
  classical
  obtain ⟨b, hb⟩ := hind.vecMul_surjective (fun f => if f = e then 1 else 0)
  let a (f : Edges G) : ZMod 2 := ∑ j, b j * (if f ∈ C j then 1 else 0)
  refine ⟨a, ?_⟩
  have ha (f : Edges G) (hf : f ∈ S) : a f = if f = e.1 then 1 else 0 := by
    simpa [a, Matrix.vecMul, dotProduct, restrictedCycleMatrix, Subtype.ext_iff] using
      congrFun hb ⟨f, hf⟩
  have hsum : ∑ f : Edges G, a f • edgeVariable G f = 0 := by
    simp only [a, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, sum_indicator_smul,
      sum_edgeVariable_eq_zero G (hC _), smul_zero, Finset.sum_const_zero]
  have hin : (∑ f ∈ S, a f • edgeVariable G f) = edgeVariable G e.1 := by
    calc
      _ = ∑ f ∈ S, (if f = e.1 then (1 : ZMod 2) else 0) • edgeVariable G f :=
        Finset.sum_congr rfl (fun f hf => by rw [ha f hf])
      _ = _ := by simp [ite_smul, e.2]
  have hsplit := Finset.sum_sdiff (Finset.subset_univ S) (f := fun f => a f • edgeVariable G f)
  rw [hin, hsum] at hsplit
  exact eq_neg_of_add_eq_zero_right hsplit

private theorem quotient_monomial_one_mem [Fintype I] [Fintype (Edges G)]
    (C : I → Finset (Edges G)) (hC : ∀ j, IsSimpleCycle G (C j))
    (hind : IndependentDeletableColumns C) (d : Edges G →₀ ℕ) :
    quotientMap G (monomial d 1) ∈ deletableSquarefreePiece G d.degree := by
  classical
  induction d using (measure fun d : Edges G →₀ ℕ => d.degree - d.support.card).wf.induction with
  | h d ih =>
    by_cases hcut : DisconnectedAfter G d.support
    · rw [quotient_monomial_one_eq_zero hcut]
      exact zero_mem _
    by_cases hrep : ∃ e, 1 < d e
    · obtain ⟨e, he⟩ := hrep
      let d' := d - Finsupp.single e 1
      have he_mem : e ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
      have hsupport : d'.support = d.support := support_sub_single he
      have hrestore : d' + Finsupp.single e 1 = d := by
        apply tsub_add_cancel_of_le
        intro f
        by_cases h : f = e
        · subst f
          simpa using he.le
        · simp [Finsupp.single_eq_of_ne h]
      have hdegree (f : Edges G) : (d' + Finsupp.single f 1).degree = d.degree := by
        rw [← hrestore, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
      have hmultiply (f : Edges G) :
          quotientMap G (monomial (d' + Finsupp.single f 1) 1) =
            quotientMap G (monomial d' 1) * edgeVariable G f := by
        rw [MvPolynomial.monomial_add_single, pow_one, map_mul]
        rfl
      obtain ⟨a, heq⟩ := edgeVariable_eq_neg_sum_outside C hC (hind d.support hcut) ⟨e, he_mem⟩
      have hsubstitution : quotientMap G (monomial d 1) =
          -(∑ f ∈ univ \ d.support, a f •
            quotientMap G (monomial (d' + Finsupp.single f 1) 1)) := by
        calc
          _ = quotientMap G (monomial d' 1) * edgeVariable G e :=
            (congrArg (fun m => quotientMap G (monomial m 1)) hrestore.symm).trans (hmultiply e)
          _ = _ := by
            rw [heq, mul_neg, Finset.mul_sum]
            simp only [Algebra.mul_smul_comm, hmultiply]
      rw [hsubstitution]
      apply neg_mem
      apply sum_mem
      intro f hf
      apply smul_mem
      have hnewSupport : (d' + Finsupp.single f 1).support = insert f d.support := by
        rw [Finsupp.support_add_eq_union, hsupport, Finsupp.support_single _ one_ne_zero,
          Finset.union_singleton]
      have hlarger : d.support.card < (d' + Finsupp.single f 1).support.card := by
        rw [hnewSupport, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hf).2]
        omega
      have hsmaller : (d' + Finsupp.single f 1).degree -
          (d' + Finsupp.single f 1).support.card < d.degree - d.support.card := by
        rw [hdegree]
        have hd := support_card_le_degree (d' + Finsupp.single f 1)
        rw [hdegree] at hd
        omega
      simpa only [hdegree] using ih (d' + Finsupp.single f 1) hsmaller
    · have hone (e : Edges G) (he : e ∈ d.support) : d e = 1 := by
        have hpos := Finsupp.mem_support_iff.mp he
        have hle := not_exists.mp hrep e
        omega
      have hcard : d.support.card = d.degree := by
        rw [Finsupp.degree_apply, Finset.card_eq_sum_ones d.support]
        exact Finset.sum_congr rfl fun e he => (hone e he).symm
      rw [quotient_monomial_one, Finset.prod_congr rfl (fun e he => by rw [hone e he, pow_one])]
      exact subset_span ⟨d.support, hcard, hcut, rfl⟩

/-- The squarefree spanning inclusion in the graph quotient, from independent restricted columns. -/
private theorem degreePiece_le_deletableSquarefreePiece [Fintype I] [Fintype (Edges G)]
    (C : I → Finset (Edges G)) (hC : ∀ j, IsSimpleCycle G (C j))
    (hind : IndependentDeletableColumns C) (n : ℕ) :
    degreePiece G n ≤ deletableSquarefreePiece G n := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
  have hhom := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hp
  change quotientMap G p ∈ deletableSquarefreePiece G n
  rw [p.as_sum, map_sum]
  apply sum_mem
  intro d hd
  have hdegree := hhom.degree_eq_sum_deg_support hd
  rw [← Finsupp.degree_apply] at hdegree
  rw [show monomial d (p.coeff d) = p.coeff d • monomial d (1 : ZMod 2) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
  exact smul_mem _ _ (hdegree ▸ quotient_monomial_one_mem C hC hind d)

/-- The two degree pieces coincide under the same independent-column property. -/
theorem degreePiece_eq_deletableSquarefreePiece [Fintype I] [Fintype (Edges G)]
    (C : I → Finset (Edges G)) (hC : ∀ j, IsSimpleCycle G (C j))
    (hind : IndependentDeletableColumns C) (n : ℕ) :
    degreePiece G n = deletableSquarefreePiece G n :=
  le_antisymm (degreePiece_le_deletableSquarefreePiece C hC hind n)
    (deletableSquarefreePiece_le_degreePiece G n)

variable [Fintype (Edges G)]

theorem independentDeletableColumns {C : I → Finset (Edges G)}
    (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected) :
    IndependentDeletableColumns C := by
  classical
  intro S hS
  have hi := (cycleColumns_independent_iff hG C hC.spans S).mpr hS
  convert hi using 1
  funext e i
  by_cases he : e.1 ∈ C i <;>
    simp [restrictedCycleMatrix, Matrix.col, cycleColumn, cycleIndicator, he]

end Squarefree

end D5.S3.Combinatorics.Graph.Reliability
