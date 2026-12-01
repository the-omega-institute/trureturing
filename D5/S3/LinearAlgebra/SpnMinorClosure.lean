/- GID: D5/S3/LinearAlgebra/SpnMinorClosure
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/SpnMinorClosure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Establish SPN graph minor closure through finite connected branch sets and elementary graph operations. -/

module

public import D5.S3.LinearAlgebra.SpnReductions
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Set

/-!
# Minor closure of SPN graphs

Hogben–Shaked-Monderer, *SPN Graphs*,
Electronic Journal of Linear Algebra 35 (2019), 376–386,
DOI 10.13001/1081-3810.3747, Conjecture 5.4, p. 385.
The all-subgraphs step uses zero extension, as in Shaked-Monderer,
*SPN graphs: when copositive = SPN*, arXiv:1604.02172v1, Lemma 4.2.
The single-edge contraction is supplied by SpnReductions.

The graph minor is represented by nonempty, pairwise disjoint connected
branch sets, with an original edge witnessing every target adjacency.
The finite operation characterization below uses native simple graph
maps, induced subgraphs and reindexings.
-/

@[expose] public section

open Matrix
open Function Relation

namespace D5.S3.LinearAlgebra.Copositive

noncomputable section

universe u v w

/-- A branch-set model of H in G. Each original vertex belongs to at most
one branch set, and `none` labels a discarded vertex. Connectivity requires a
finite walk whose every edge stays inside the indicated branch set. -/
structure GraphMinorModel {V : Type u} {W : Type v}
    (H : SimpleGraph W) (G : SimpleGraph V) where
  label : V → Option W
  cover : ∀ j : W, ∃ i : V, label i = some j
  connected : ∀ {j : W} {a b : V}, label a = some j → label b = some j →
    ReflTransGen (fun x y => G.Adj x y ∧ label x = some j ∧ label y = some j) a b
  edge : ∀ {j k : W}, H.Adj j k →
    ∃ a b : V, G.Adj a b ∧ label a = some j ∧ label b = some k

/-- The ordinary graph minor relation, via connected branch sets. -/
def IsGraphMinor {V : Type u} {W : Type v}
    (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  Nonempty (GraphMinorModel H G)

/-- A finite sequence of vertex deletions, edge deletions, edge contractions
and vertex relabelings. The final graph may have a different type universe.
Taking an induced subgraph deletes the complement of its vertex set.
Taking a subgraph on the same vertices deletes any set of edges. -/
inductive MinorByOperations {W : Type v} (H : SimpleGraph W) :
    {V : Type u} → SimpleGraph V → Prop where
  | finish {V : Type u} {G : SimpleGraph V}
      (e : W ≃ V) (h : H = G.comap e) : MinorByOperations H G
  | deleteEdges {V : Type u} {G K : SimpleGraph V}
      (h : K ≤ G) (rest : MinorByOperations H K) : MinorByOperations H G
  | deleteVertices {V : Type u} {G : SimpleGraph V}
      (s : Set V) (rest : MinorByOperations H (G.induce s)) : MinorByOperations H G
  | contract {V : Type u} [DecidableEq V] {G : SimpleGraph V} {a b : V}
      (hab : G.Adj a b)
      (rest : MinorByOperations H (G.map (edgeCollapse a b hab.ne))) :
      MinorByOperations H G
  | relabel {V X : Type u} {G : SimpleGraph V}
      (e : X ≃ V) (rest : MinorByOperations H (G.comap e)) : MinorByOperations H G

section Models

variable {V : Type u} {W : Type v} {X : Type w}
variable {G : SimpleGraph V} {K : SimpleGraph W} {H : SimpleGraph X}

/-- Singleton branch sets for any subgraph specified by a vertex embedding. -/
private def subgraphModel (e : W ↪ V) (h : K ≤ G.comap e) : GraphMinorModel K G := by
  let label : V → Option W := Function.extend e some (fun _ => none)
  have he (j : W) : label (e j) = some j := e.injective.extend_apply some _ j
  have hlabel (a : V) (j : W) (ha : label a = some j) : a = e j := by
    by_cases hr : ∃ k, e k = a
    · obtain ⟨k, rfl⟩ := hr
      exact congrArg e (Option.some.inj ((he k).symm.trans ha))
    · have hf : label a = none := Function.extend_apply' some _ a hr
      rw [hf] at ha
      cases ha
  refine ⟨label, fun j => ⟨e j, he j⟩, ?_, ?_⟩
  · intro j a b ha hb
    have hab : a = b := (hlabel a j ha).trans (hlabel b j hb).symm
    subst b
    exact ReflTransGen.refl
  · intro j k hjk
    exact ⟨e j, e k, h hjk, he j, he k⟩

/-- Composing branch models replaces each intermediate vertex by its entire
connected branch set. Each edge of an intermediate branch path has an
original incidence joining the two corresponding branch sets. -/
private def GraphMinorModel.comp (M : GraphMinorModel K G) (N : GraphMinorModel H K) :
    GraphMinorModel H G := by
  classical
  let label : V → Option X := fun a => (M.label a).bind N.label
  let rep : W → V := fun j => (M.cover j).choose
  have hrep (j : W) : M.label (rep j) = some j := (M.cover j).choose_spec
  have hlabel {a : V} {j : W} (ha : M.label a = some j) :
      label a = N.label j := by simp [label, ha]
  have hpre {a : V} {k : X} (ha : label a = some k) :
      ∃ j : W, M.label a = some j ∧ N.label j = some k := by
    cases hj : M.label a with
    | none => simp [label, hj] at ha
    | some j => exact ⟨j, rfl, (hlabel hj).symm.trans ha⟩
  have within (j : W) (k : X) (hj : N.label j = some k) {a b : V}
      (ha : M.label a = some j) (hb : M.label b = some j) :
      ReflTransGen (fun x y => G.Adj x y ∧ label x = some k ∧ label y = some k) a b := by
    refine ReflTransGen.mono ?_ a b (M.connected ha hb)
    intro x y hxy
    exact ⟨hxy.1, (hlabel hxy.2.1).trans hj, (hlabel hxy.2.2).trans hj⟩
  refine ⟨label, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨j, hj⟩ := N.cover k
    exact ⟨rep j, (hlabel (hrep j)).trans hj⟩
  · intro k a b ha hb
    obtain ⟨j, haj, hj⟩ := hpre ha
    obtain ⟨l, hbl, hl⟩ := hpre hb
    have hlift : ReflTransGen
        (fun x y => G.Adj x y ∧ label x = some k ∧ label y = some k) (rep j) (rep l) := by
      refine ReflTransGen.lift' rep ?_ j l (N.connected hj hl)
      intro p q hpq
      obtain ⟨x, y, hxy, hx, hy⟩ := M.edge hpq.1
      exact (within p k hpq.2.1 (hrep p) hx).trans
        ((ReflTransGen.single
          ⟨hxy, (hlabel hx).trans hpq.2.1, (hlabel hy).trans hpq.2.2⟩).trans
          (within q k hpq.2.2 hy (hrep q)))
    exact (within j k hj haj (hrep j)).trans
      (hlift.trans (within l k hl (hrep l) hbl))
  · intro j k hjk
    obtain ⟨p, q, hpq, hp, hq⟩ := N.edge hjk
    obtain ⟨a, b, hab, ha, hb⟩ := M.edge hpq
    exact ⟨a, b, hab, (hlabel ha).trans hp, (hlabel hb).trans hq⟩

end Models

section ContractionModel

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- The quotient is onto, including when the residual vertex set is empty. -/
private theorem edgeCollapse_surjective {a b : V} (hab : a ≠ b) :
    Surjective (edgeCollapse a b hab) := by
  intro q
  exact ⟨edgeSplitEquiv a b hab (some q),
    by simp [edgeCollapse, splitCollapse]⟩

/-- The only nonsingleton fiber of the elementary quotient is the contracted
pair. -/
private theorem edgeCollapse_eq_cases {a b x y : V} (hab : a ≠ b)
    (h : edgeCollapse a b hab x = edgeCollapse a b hab y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  let e := edgeSplitEquiv a b hab
  have split_cases {ι : Type u} {p q : Option (Option ι)}
      (hpq : splitCollapse p = splitCollapse q) :
      p = q ∨ (p = none ∧ q = some none) ∨ (p = some none ∧ q = none) := by
    rcases p with (_ | (_ | p)) <;> rcases q with (_ | (_ | q)) <;>
      simp_all [splitCollapse]
  rcases split_cases (p := e.symm x) (q := e.symm y) h with he | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl (e.symm.injective he)
  · exact Or.inr (Or.inl ⟨
      (e.apply_symm_apply x).symm.trans (congrArg e hx),
      (e.apply_symm_apply y).symm.trans (congrArg e hy)⟩)
  · exact Or.inr (Or.inr ⟨
      (e.apply_symm_apply x).symm.trans (congrArg e hx),
      (e.apply_symm_apply y).symm.trans (congrArg e hy)⟩)

/-- The elementary contraction itself has a branch-set model. -/
private def contractionModel {a b : V} (hab : G.Adj a b) :
    GraphMinorModel (G.map (edgeCollapse a b hab.ne)) G := by
  let q := edgeCollapse a b hab.ne
  refine ⟨fun x => some (q x), ?_, ?_, ?_⟩
  · intro j
    obtain ⟨x, hx⟩ := edgeCollapse_surjective hab.ne j
    exact ⟨x, congrArg some hx⟩
  · intro j x y hx hy
    have hq : q x = q y := Option.some.inj (hx.trans hy.symm)
    rcases edgeCollapse_eq_cases hab.ne hq with h | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · subst y
      exact ReflTransGen.refl
    · subst x
      subst y
      exact ReflTransGen.single ⟨hab, hx, hy⟩
    · subst x
      subst y
      exact ReflTransGen.single ⟨hab.symm, hx, hy⟩
  · intro j k hjk
    obtain ⟨_, x, y, hxy, hx, hy⟩ := (SimpleGraph.map_adj' q G j k).mp hjk
    exact ⟨x, y, hxy, congrArg some hx, congrArg some hy⟩

/-- A contraction within one branch set leaves a branch-set model in the
quotient. Edge images that become loops are replaced by a reflexive step. -/
private def GraphMinorModel.contractWithin {W : Type v} {H : SimpleGraph W}
    (M : GraphMinorModel H G) {a b : V} (hab : G.Adj a b)
    (hsame : M.label a = M.label b) :
    GraphMinorModel H (G.map (edgeCollapse a b hab.ne)) := by
  classical
  let q := edgeCollapse a b hab.ne
  let label : Option {i : V // i ≠ a ∧ i ≠ b} → Option W :=
    Function.extend q M.label (fun _ => none)
  have hfactor : M.label.FactorsThrough q := by
    intro x y hxy
    rcases edgeCollapse_eq_cases hab.ne hxy with he | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact congrArg M.label he
    · simpa only [hx, hy] using hsame
    · simpa only [hx, hy] using hsame.symm
  have hlabel (x : V) : label (q x) = M.label x := hfactor.extend_apply _ x
  refine ⟨label, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨x, hx⟩ := M.cover j
    exact ⟨q x, (hlabel x).trans hx⟩
  · intro j x y hx hy
    obtain ⟨p, rfl⟩ := edgeCollapse_surjective hab.ne x
    obtain ⟨r, rfl⟩ := edgeCollapse_surjective hab.ne y
    have hp : M.label p = some j := (hlabel p).symm.trans hx
    have hr : M.label r = some j := (hlabel r).symm.trans hy
    refine ReflTransGen.lift' q ?_ p r (M.connected hp hr)
    intro c d hcd
    change ReflTransGen (fun x y => (G.map q).Adj x y ∧
      label x = some j ∧ label y = some j) (q c) (q d)
    by_cases he : q c = q d
    · rw [he] <;> exact ReflTransGen.refl
    · exact ReflTransGen.single ⟨
        SimpleGraph.map_adj_apply' hcd.1 he,
        (hlabel c).trans hcd.2.1, (hlabel d).trans hcd.2.2⟩
  · intro j k hjk
    obtain ⟨x, y, hxy, hx, hy⟩ := M.edge hjk
    have hqx : label (q x) = some j := (hlabel x).trans hx
    have hqy : label (q y) = some k := (hlabel y).trans hy
    have hne : q x ≠ q y := by
      intro he
      exact hjk.ne (Option.some.inj (hqx.symm.trans ((congrArg label he).trans hqy)))
    exact ⟨q x, q y, SimpleGraph.map_adj_apply' hxy hne, hqx, hqy⟩

end ContractionModel

section Operations

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex embedding and deletion of excess edges are realized by
ordinary vertex deletion, edge deletion and a final relabeling. -/
private theorem operations_of_subgraph (e : W ↪ V) (h : H ≤ G.comap e) :
    MinorByOperations H G := by
  let s : Set V := Set.range e
  let er : W ≃ s := Equiv.ofInjective e e.injective
  let K : SimpleGraph s := H.comap er.symm
  have hK : K ≤ G.induce s := by
    intro x y hxy
    have he (z : s) : e (er.symm z) = z.val :=
      Equiv.apply_ofInjective_symm e.injective z
    change G.Adj x.val y.val
    have hh : G.Adj (e (er.symm x)) (e (er.symm y)) := h hxy
    simpa only [he] using hh
  have hfinal : H = K.comap er := by
    ext x y
    change H.Adj x y ↔ H.Adj (er.symm (er x)) (er.symm (er y))
    simp only [Equiv.symm_apply_apply]
  exact .deleteVertices s (.deleteEdges hK (.finish er hfinal))

private theorem model_of_operations (h : MinorByOperations H G) :
    IsGraphMinor H G := by
  induction h with
  | finish e he =>
    exact ⟨subgraphModel e.toEmbedding (le_of_eq he)⟩
  | @deleteEdges V G K h rest ih =>
    obtain ⟨M⟩ := ih
    have hs : K ≤ G.comap (Function.Embedding.refl V) := h
    exact ⟨(subgraphModel (Function.Embedding.refl V) hs).comp M⟩
  | @deleteVertices V G s rest ih =>
    obtain ⟨M⟩ := ih
    exact ⟨(subgraphModel (Function.Embedding.subtype (· ∈ s)) le_rfl).comp M⟩
  | contract hab rest ih =>
    obtain ⟨M⟩ := ih
    exact ⟨(contractionModel hab).comp M⟩
  | relabel e rest ih =>
    obtain ⟨M⟩ := ih
    exact ⟨(subgraphModel e.toEmbedding le_rfl).comp M⟩

/-- Contracting a pair reduces the number of vertices by one. -/
private theorem card_edgeCollapse_lt [Fintype V] [DecidableEq V] {a b : V}
    (hab : a ≠ b) :
    Fintype.card (Option {i : V // i ≠ a ∧ i ≠ b}) < Fintype.card V := by
  have h := Fintype.card_congr (edgeSplitEquiv a b hab)
  rw [Fintype.card_option, Fintype.card_option] at h
  rw [Fintype.card_option]
  omega

/-- Any finite branch-set model can be realized by ordinary minor operations.
If some branch set contains an edge, contract that edge and recurse. In the
absence of such edges, every branch set is a singleton. -/
private theorem operations_of_model_induction (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      GraphMinorModel H G → MinorByOperations H G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hn M
    classical
    by_cases he : ∃ (a b : V) (j : W),
        G.Adj a b ∧ M.label a = some j ∧ M.label b = some j
    · obtain ⟨a, b, j, hab, ha, hb⟩ := he
      let q := edgeCollapse a b hab.ne
      let G' := G.map q
      have hlt : Fintype.card (Option {i : V // i ≠ a ∧ i ≠ b}) < n := by
        rw [← hn]
        exact card_edgeCollapse_lt hab.ne
      let M' : GraphMinorModel H G' := M.contractWithin hab (ha.trans hb.symm)
      exact .contract hab
        (ih _ hlt _ G' rfl M')
    · have hsingle {a b : V} {j : W} (ha : M.label a = some j)
          (hb : M.label b = some j) : a = b := by
        rcases (M.connected ha hb).cases_tail with hab | ⟨c, _, hc⟩
        · exact hab.symm
        · exact (he ⟨c, b, j, hc⟩).elim
      let rep : W → V := fun j => (M.cover j).choose
      have hrep (j : W) : M.label (rep j) = some j := (M.cover j).choose_spec
      let e : W ↪ V :=
        ⟨rep, fun {_ _} h => Option.some.inj ((hrep _).symm.trans
          ((congrArg M.label h).trans (hrep _)))⟩
      apply operations_of_subgraph e
      intro j k hjk
      obtain ⟨a, b, hab, ha, hb⟩ := M.edge hjk
      change G.Adj (rep j) (rep k)
      rw [hsingle (hrep j) ha, hsingle (hrep k) hb]
      exact hab

/-- On finite source graphs, connected branch-set models are exactly finite
sequences of the elementary minor operations (up to relabeling). The target
may use any vertex type universe. -/
theorem isGraphMinor_iff_operations [Fintype V] :
    IsGraphMinor H G ↔ MinorByOperations H G := by
  constructor
  · rintro ⟨M⟩
    exact operations_of_model_induction (Fintype.card V) V G rfl M
  · exact model_of_operations

end Operations

section Spn

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
variable {G : SimpleGraph V}

/-- An induced graph on any embedded vertex set is SPN. Extend a copositive
matrix by zero rows and columns using a rectangular nonnegative congruence,
then restrict the SPN decomposition to the embedded vertices. -/
private theorem SPNGraph.comap_embedding (hG : SPNGraph G) (e : W ↪ V) :
    SPNGraph (G.comap e) := by
  classical
  intro A hAs hA
  let L : Matrix W V ℝ := fun x y => if e x = y then 1 else 0
  let B := Lᴴ * A * L
  have hL (x : W) (y : V) : 0 ≤ L x y := by
    by_cases h : e x = y <;> simp [L, h]
  have hB : COP B := hA.cop_congr_nonneg L hL
  have hleft (x y : W) : (Lᴴ * A) (e x) y = A x y := by
    rw [Matrix.mul_apply]
    change (∑ z : W, (if e z = e x then (1 : ℝ) else 0) * A z y) = A x y
    simp [e.injective.eq_iff, ite_mul]
  have hright (x : V) (y : W) : B x (e y) = (Lᴴ * A) x y := by
    change (Lᴴ * A * L) x (e y) = _
    rw [Matrix.mul_apply]
    simp [L, e.injective.eq_iff, mul_ite]
  have hentry (x y : W) : B (e x) (e y) = A x y := by
    rw [hright, hleft]
  have hzeroLeft (x : V) (hx : ¬ ∃ z : W, e z = x) (y : V) : B x y = 0 := by
    have hne (z : W) : e z ≠ x := fun h => hx ⟨z, h⟩
    have hrow (z : W) : (Lᴴ * A) x z = 0 := by
      rw [Matrix.mul_apply]
      change (∑ j : W, (if e j = x then (1 : ℝ) else 0) * A j z) = 0
      simp [hne]
    change (Lᴴ * A * L) x y = _
    rw [Matrix.mul_apply]
    simp only [hrow, zero_mul, Finset.sum_const_zero]
  have hzeroRight (y : V) (hy : ¬ ∃ z : W, e z = y) (x : V) : B x y = 0 := by
    have hne (z : W) : e z ≠ y := fun h => hy ⟨z, h⟩
    change (Lᴴ * A * L) x y = _
    rw [Matrix.mul_apply]
    simp [L, hne]
  have hBs : SupportedOn G B := by
    intro x y hxy hn
    by_cases hx : ∃ a : W, e a = x
    · obtain ⟨a, rfl⟩ := hx
      by_cases hy : ∃ b : W, e b = y
      · obtain ⟨b, rfl⟩ := hy
        rw [hentry]
        exact hAs a b (fun h => hxy (congrArg e h)) hn
      · exact hzeroRight y hy (e a)
    · exact hzeroLeft x hx y
  have h := (hG B hBs hB).submatrix e
  have heq : B.submatrix e e = A := by
    ext x y
    exact hentry x y
  exact heq ▸ h

end Spn

/-- Each elementary graph minor operation preserves the graph property.
The instances for intermediate finite vertex types come from the source
finiteness and the vertex embedding or equivalence used at that step. -/
private theorem spn_of_operations {V : Type u} {W : Type v} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : MinorByOperations H G) :
    ∀ [Fintype V], SPNGraph G → SPNGraph H := by
  induction h with
  | finish e he =>
    intro _ hG
    rw [he]
    exact hG.comap_equiv e
  | deleteEdges h rest ih =>
    intro _ hG
    exact ih (hG.mono h)
  | deleteVertices s rest ih =>
    intro _ hG
    classical
    exact ih (hG.comap_embedding (Function.Embedding.subtype (· ∈ s)))
  | contract hab rest ih =>
    intro _ hG
    exact ih (hG.edge_contraction hab)
  | @relabel V X G e rest ih =>
    intro _ hG
    letI : Finite X := Finite.of_injective e e.injective
    letI : Fintype X := Fintype.ofFinite X
    exact ih (hG.comap_equiv e)

/-- Hogben–Shaked-Monderer (2019), Conjecture 5.4. Every ordinary finite
graph minor of an SPN graph is SPN. The graph minor relation is the connected
branch-set relation, and its finite operation characterization is proved
above. The SPN predicate permits zero entries on graph edges and imposes no
graph support restriction on the two summands. -/
theorem SPNGraph.minor_closed {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : SPNGraph G)
    (hHG : IsGraphMinor H G) : SPNGraph H :=
  spn_of_operations (isGraphMinor_iff_operations.mp hHG) hG

end

end D5.S3.LinearAlgebra.Copositive
