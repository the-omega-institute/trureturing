/- GID: D5/S3/Combinatorics/Graph/Coloring/OrientationCoefficients
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/OrientationCoefficients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Top ascent coefficients recover the root of a matching tree orientation. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.

Orientation.adj
proof_shape: bind-only
escape_witness: none. Consumers include Orientation.before_iff_walk and Orientation.arcEquivEdge.

Orientation.follows_append
proof_shape: content
escape_witness: Induction on the first walk factors following the concatenation into following the two pieces.

Orientation.isPath_of_follows
proof_shape: content
escape_witness: Two consecutive undirected edges cannot repeat in a directed walk of an acyclic graph.

Orientation.before_irrefl
proof_shape: content
escape_witness: A nonempty directed walk returning to its start contradicts the simple-path length.

Orientation.isSource_away_iff
proof_shape: content
escape_witness: The penultimate vertex on the unique root path gives an incoming arc at every nonroot vertex.

Orientation.reaches_of_unique_source
proof_shape: content
escape_witness: Induction on the predecessor count constructs a directed walk from the source.

Orientation.top_coefficient
proof_shape: content
escape_witness: The arc-edge bijection identifies equality at the edge count with strict increase on all arcs.

Orientation.isGreatest_first_exponent_top
proof_shape: content
escape_witness: The predecessor-rank coloring attains the upper bound on the first-color exponent.

Orientation.matching_orientation
proof_shape: content
escape_witness: The equal greatest exponents force the matched orientation to have a unique source and hence to be outward.

exists_matching_of_multiset_eq
proof_shape: content
escape_witness: The membership witness in the mapped multiset identifies an actual orientation of the other graph.

ancestor_iff_follows
proof_shape: content
escape_witness: The suffix of the unique root path follows the outward orientation, and directed concatenation recovers the reverse implication.

before_iff_ancestor_ne
proof_shape: bind-only
escape_witness: none. Consumers include strict_away_iff, graphIso_of_ancestorIso, and RootedOrder.ofGraph.

strictCoefficients_away
proof_shape: bind-only
escape_witness: none. Consumer is AvalOrientationMultiset.result through rewriting the strict tables.

graphIso_of_ancestorIso
proof_shape: content
escape_witness: The cover relation is transported in both directions along the ancestor-order isomorphism.
-/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The orientation-multiset bridge for Aval–Djenabou–McNamara, Question 5.5

The color with Lean index zero is the paper's color one. Each orientation of the
given vertex set contributes one occurrence to the multiset of coefficient tables.
-/

namespace D5.S3.Combinatorics.Graph.Coloring.OrientationCoefficients

open SimpleGraph
open scoped BigOperators

universe u v

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A direction for each undirected edge, with both directions excluded. -/
structure Orientation (G : SimpleGraph V) where
  arc : V → V → Prop
  edge_iff : ∀ a b, G.Adj a b ↔ arc a b ∨ arc b a
  asymm : ∀ ⦃a b⦄, arc a b → ¬ arc b a

namespace Orientation

@[ext] private theorem ext {D E : Orientation G} (h : ∀ a b, D.arc a b ↔ E.arc a b) : D = E := by
  cases D
  cases E
  congr
  exact funext fun a => funext fun b => propext (h a b)

theorem adj (D : Orientation G) {a b : V} (h : D.arc a b) : G.Adj a b :=
  (D.edge_iff a b).mpr (Or.inl h)

/-- The two endpoints of an edge ordered according to its direction. -/
def EdgeChoice (G : SimpleGraph V) :=
  ∀ e : G.edgeSet, {p : V × V // s(p.1, p.2) = e.val}

private theorem existsUnique_arc_over (D : Orientation G) (e : G.edgeSet) :
    ∃! p : V × V, s(p.1, p.2) = e.val ∧ D.arc p.1 p.2 := by
  obtain ⟨⟨a, b⟩, hab⟩ := Sym2.mk_surjective e.val
  change s(a, b) = e.val at hab
  have he : s(a, b) ∈ G.edgeSet := hab.symm ▸ e.property
  obtain h | h := (D.edge_iff a b).mp he
  · refine ⟨(a, b), ⟨hab, h⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨heq, hxy⟩
    rcases Sym2.eq_iff.mp (heq.trans hab.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (D.asymm h hxy).elim
  · refine ⟨(b, a), ⟨Sym2.eq_swap.trans hab, h⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨heq, hxy⟩
    rcases Sym2.eq_iff.mp (heq.trans hab.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (D.asymm h hxy).elim
    · rfl

noncomputable def toEdgeChoice (D : Orientation G) : EdgeChoice G :=
  fun e => ⟨(D.existsUnique_arc_over e).exists.choose,
    (D.existsUnique_arc_over e).exists.choose_spec.1⟩

def ofEdgeChoice (f : EdgeChoice G) : Orientation G where
  arc a b := ∃ h : G.Adj a b, (f ⟨s(a, b), h⟩).val = (a, b)
  edge_iff a b := by
    constructor
    · intro hab
      have hef : s((f ⟨s(a, b), hab⟩).val.1, (f ⟨s(a, b), hab⟩).val.2) =
          s((a, b).1, (a, b).2) := (f ⟨s(a, b), hab⟩).property
      rcases Sym2.mk_eq_mk_iff.mp hef with hf | hf
      · exact Or.inl ⟨hab, hf⟩
      · have he : (⟨s(b, a), hab.symm⟩ : G.edgeSet) = ⟨s(a, b), hab⟩ :=
          Subtype.ext Sym2.eq_swap
        exact Or.inr ⟨hab.symm, by rw [he]; exact hf⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact h.symm
  asymm := by
    rintro a b ⟨hab, hf⟩ ⟨hba, hg⟩
    have he : (⟨s(b, a), hba⟩ : G.edgeSet) = ⟨s(a, b), hab⟩ :=
      Subtype.ext Sym2.eq_swap
    rw [he, hf] at hg
    exact hab.ne (congrArg Prod.fst hg)

noncomputable def equivEdgeChoice (G : SimpleGraph V) : Orientation G ≃ EdgeChoice G where
  toFun := toEdgeChoice
  invFun := ofEdgeChoice
  left_inv D := by
    ext a b
    change (∃ h : G.Adj a b, (D.toEdgeChoice ⟨s(a, b), h⟩).val = (a, b)) ↔ D.arc a b
    constructor
    · rintro ⟨h, he⟩
      have hd := (D.existsUnique_arc_over ⟨s(a, b), h⟩).exists.choose_spec.2
      change D.arc (D.toEdgeChoice ⟨s(a, b), h⟩).val.1
        (D.toEdgeChoice ⟨s(a, b), h⟩).val.2 at hd
      simpa only [he] using hd
    · intro hab
      exact ⟨D.adj hab, ((D.existsUnique_arc_over ⟨s(a, b), D.adj hab⟩).unique
        (D.existsUnique_arc_over ⟨s(a, b), D.adj hab⟩).exists.choose_spec ⟨rfl, hab⟩)⟩
  right_inv f := by
    funext e
    apply Subtype.ext
    have hp := ((ofEdgeChoice f).existsUnique_arc_over e).exists.choose_spec
    rcases hp.2 with ⟨h, he⟩
    have hEdge : (⟨_, h⟩ : G.edgeSet) = e := Subtype.ext hp.1
    rw [hEdge] at he
    exact he.symm

noncomputable instance [Fintype V] : Fintype (Orientation G) := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  letI : Fintype (EdgeChoice G) := by unfold EdgeChoice; infer_instance
  exact Fintype.ofEquiv (EdgeChoice G) (equivEdgeChoice G).symm

/-- Directed edges in one-to-one correspondence with ordinary edges. -/
noncomputable def arcEquivEdge (D : Orientation G) :
    {p : V × V // D.arc p.1 p.2} ≃ G.edgeSet :=
  Equiv.ofBijective (fun p => ⟨s(p.val.1, p.val.2), D.adj p.property⟩) <| by
    constructor
    · intro p q he
      apply Subtype.ext
      exact (D.existsUnique_arc_over ⟨_, D.adj p.property⟩).unique
        ⟨rfl, p.property⟩ ⟨(congrArg Subtype.val he).symm, q.property⟩
    · intro e
      obtain ⟨p, ⟨hp, ha⟩, _⟩ := D.existsUnique_arc_over e
      exact ⟨⟨p, ha⟩, Subtype.ext hp⟩

def IsSource (D : Orientation G) (b : V) : Prop := ∀ a, ¬ D.arc a b

/-- A walk follows the orientation when it traverses every edge in its direction. -/
def Follows (D : Orientation G) : {a b : V} → G.Walk a b → Prop
  | _, _, .nil => True
  | _, _, .cons (u := a) (v := b) _ p => D.arc a b ∧ D.Follows p

theorem follows_append (D : Orientation G) {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    D.Follows (p.append q) ↔ D.Follows p ∧ D.Follows q := by
  induction p with
  | nil => simp [Follows]
  | cons h p ih => simp [Walk.cons_append, Follows, ih, and_assoc]

private theorem follows_concat (D : Orientation G) {a b c : V} (p : G.Walk a b) (h : G.Adj b c) :
    D.Follows (p.concat h) ↔ D.Follows p ∧ D.arc b c := by
  rw [Walk.concat_eq_append, D.follows_append]
  simp [Follows]

theorem isPath_of_follows (D : Orientation G) (hG : G.IsAcyclic) {a b : V}
    (p : G.Walk a b) (hp : D.Follows p) : p.IsPath := by
  apply (hG.isPath_iff_isChain p).mpr
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    obtain ⟨hd, hp⟩ := hp
    have hi := ih hp
    cases p with
    | nil => simp [Walk.edges_cons]
    | @cons b x c hbx q =>
      obtain ⟨hb, _⟩ := hp
      rw [Walk.edges_cons, Walk.edges_cons] at ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, by simpa only [Walk.edges_cons] using hi⟩
      intro he
      rcases Sym2.eq_iff.mp he with ⟨he, _⟩ | ⟨he, _⟩
      · exact hab.ne he
      · exact D.asymm hd (he ▸ hb)

/-- Nonempty directed reachability. -/
def Before (D : Orientation G) : V → V → Prop := Relation.TransGen D.arc

private theorem before_iff_walk (D : Orientation G) {a b : V} :
    D.Before a b ↔ ∃ p : G.Walk a b, D.Follows p ∧ 0 < p.length := by
  constructor
  · intro h
    induction h with
    | single h =>
      exact ⟨.cons (D.adj h) .nil, ⟨h, trivial⟩, by simp⟩
    | tail _ h ih =>
      obtain ⟨p, hp, _⟩ := ih
      exact ⟨p.concat (D.adj h), (D.follows_concat _ _).mpr ⟨hp, h⟩, by simp⟩
  · rintro ⟨p, hp, hl⟩
    induction p with
    | nil => simp at hl
    | cons h p ih =>
      obtain ⟨ha, ht⟩ := hp
      cases p with
      | nil => exact .single ha
      | cons h' q => exact (ih ht (by simp)).head ha

theorem before_irrefl (D : Orientation G) (hG : G.IsAcyclic) (a : V) : ¬ D.Before a a := by
  intro h
  obtain ⟨p, hp, hl⟩ := D.before_iff_walk.mp h
  have he : (⟨p, D.isPath_of_follows hG p hp⟩ : G.Path a a) = ⟨.nil, by simp⟩ :=
    (hG.subsingleton_path a a).elim _ _
  have hz : p.length = 0 := congrArg (fun q : G.Path a a => q.val.length) he
  omega

private theorem isSource_iff_no_before (D : Orientation G) (b : V) :
    D.IsSource b ↔ ∀ a, ¬ D.Before a b := by
  constructor
  · intro hs a h
    cases h with
    | single h => exact hs _ h
    | tail _ h => exact hs _ h
  · intro hs a h
    exact hs a (.single h)

section Finite

variable [Fintype V]

open scoped Classical in
noncomputable def predecessors (D : Orientation G) (b : V) : Finset V :=
  Finset.univ.filter (fun a => D.Before a b)

@[simp] private theorem mem_predecessors (D : Orientation G) {a b : V} :
    a ∈ D.predecessors b ↔ D.Before a b := by
  classical
  simp [predecessors]

/-- The number of strict predecessors increases along arcs and is zero at sources. -/
noncomputable def rank (D : Orientation G) (b : V) : ℕ := (D.predecessors b).card

private theorem rank_lt (D : Orientation G) (hG : G.IsAcyclic) {a b : V} (h : D.arc a b) :
    D.rank a < D.rank b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro z hz
    exact D.mem_predecessors.mpr (.tail (D.mem_predecessors.mp hz) h)
  · intro he
    have ha : a ∈ D.predecessors b := D.mem_predecessors.mpr (.single h)
    exact D.before_irrefl hG a (D.mem_predecessors.mp (he ▸ ha))

private theorem rank_lt_card (D : Orientation G) (hG : G.IsAcyclic) (b : V) :
    D.rank b < Fintype.card V := by
  apply Finset.card_lt_univ_of_notMem (x := b)
  exact fun hb => D.before_irrefl hG b (D.mem_predecessors.mp hb)

@[simp] private theorem rank_eq_zero (D : Orientation G) (b : V) :
    D.rank b = 0 ↔ D.IsSource b := by
  rw [rank, Finset.card_eq_zero, D.isSource_iff_no_before]
  exact Finset.eq_empty_iff_forall_notMem.trans
    (forall_congr' fun a => not_congr D.mem_predecessors)

open scoped Classical in
noncomputable def sources (D : Orientation G) : Finset V :=
  Finset.univ.filter D.IsSource

@[simp] private theorem mem_sources (D : Orientation G) (b : V) : b ∈ D.sources ↔ D.IsSource b := by
  classical
  simp [sources]

private theorem has_unique_source_iff (D : Orientation G) :
    (∃! r, D.IsSource r) ↔ D.sources.card = 1 := by
  simp [Finset.card_eq_one_iff_existsUnique]

end Finite

/-- The orientation from smaller to larger distance from the chosen root. -/
def away (hG : G.IsTree) (r : V) : Orientation G where
  arc a b := G.Adj a b ∧ G.dist r a < G.dist r b
  edge_iff a b := by
    refine ⟨fun hab => ?_, fun h => h.elim And.left (fun hba => hba.1.symm)⟩
    rcases lt_or_gt_of_ne (hG.dist_ne_of_adj r hab) with h | h
    · exact Or.inl ⟨hab, h⟩
    · exact Or.inr ⟨hab.symm, h⟩
  asymm := fun {_ _} h h' => (Nat.lt_asymm h.2) h'.2

private theorem length_eq_dist (hG : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    p.length = G.dist a b := by
  obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist a b
  have he : (⟨p, hp⟩ : G.Path a b) = ⟨q, hq⟩ := (hG.isAcyclic.subsingleton_path a b).elim _ _
  exact (congrArg (fun w : G.Path a b => w.val.length) he).trans hlen

theorem isSource_away_iff (hG : G.IsTree) (r b : V) :
    (away hG r).IsSource b ↔ b = r := by
  constructor
  · intro hs
    obtain ⟨p, hp, _⟩ := hG.connected.exists_path_of_dist b r
    cases p with
    | nil => rfl
    | @cons b a r h p =>
      have hl := length_eq_dist hG hp.reverse
      have htail := (Walk.cons_isPath_iff h p).mp hp |>.1
      have ht := length_eq_dist hG htail.reverse
      rw [Walk.length_reverse, Walk.length_cons, ← Walk.length_reverse p, ht] at hl
      exact (hs a ⟨h.symm, by omega⟩).elim
  · rintro rfl a h
    exact (Nat.not_lt_zero (G.dist b a)) (by simpa using h.2)

theorem reaches_of_unique_source [Fintype V] (D : Orientation G) (hG : G.IsAcyclic)
    {r : V} (hroot : ∀ b, D.IsSource b → b = r) (b : V) :
    ∃ p : G.Walk r b, D.Follows p := by
  induction b using (measure D.rank).wf.induction with
  | h b ih =>
    by_cases hs : D.IsSource b
    · obtain rfl := hroot b hs
      exact ⟨.nil, trivial⟩
    · obtain ⟨a, ha⟩ := not_forall.mp hs
      have ha : D.arc a b := not_not.mp ha
      obtain ⟨p, hp⟩ := ih a (D.rank_lt hG ha)
      exact ⟨p.concat (D.adj ha), (D.follows_concat _ _).mpr ⟨hp, ha⟩⟩

private theorem eq_away_of_unique_source [Fintype V] (D : Orientation G) (hG : G.IsTree)
    {r : V} (hroot : ∀ b, D.IsSource b → b = r) : D = away hG r := by
  have hdist : ∀ {a b}, D.arc a b → G.dist r a < G.dist r b := by
    intro a b hab
    obtain ⟨p, hp⟩ := D.reaches_of_unique_source hG.isAcyclic hroot a
    have hq := (D.follows_concat p (D.adj hab)).mpr ⟨hp, hab⟩
    have he := length_eq_dist hG (D.isPath_of_follows hG.isAcyclic _ hq)
    rw [Walk.length_concat, length_eq_dist hG (D.isPath_of_follows hG.isAcyclic p hp)] at he
    omega
  ext a b
  constructor
  · intro h
    exact ⟨D.adj h, hdist h⟩
  · rintro ⟨hadj, hlt⟩
    exact ((D.edge_iff a b).mp hadj).resolve_right (fun h => Nat.lt_asymm hlt (hdist h))

end Orientation

open scoped Classical in
/-- The exponent of each color variable. -/
noncomputable def profile [Fintype V] {k : ℕ} (c : V → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun a => c a = i).card

private theorem sum_profile [Fintype V] {k : ℕ} (c : V → Fin k) :
    ∑ i : Fin k, profile c i = Fintype.card V := by
  classical
  unfold profile
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-- A table for all finite initial color palettes and all monomials in each palette. -/
abbrev ColorTable := (k : ℕ) → (Fin k → ℕ) → ℕ

abbrev ChromaticTable := ℕ → ColorTable

noncomputable def edgeCount [Fintype V] (G : SimpleGraph V) : ℕ := Nat.card G.edgeSet

namespace Orientation

def Strict {k : ℕ} (D : Orientation G) (c : V → Fin k) : Prop :=
  ∀ ⦃a b⦄, D.arc a b → c a < c b

def Proper {k : ℕ} (G : SimpleGraph V) (c : V → Fin k) : Prop :=
  ∀ ⦃a b⦄, G.Adj a b → c a ≠ c b

private theorem Strict.proper {k : ℕ} {D : Orientation G} {c : V → Fin k} (hs : D.Strict c) :
    Proper G c := by
  intro a b hab
  rcases (D.edge_iff a b).mp hab with ha | hb
  · exact ne_of_lt (hs ha)
  · exact ne_of_gt (hs hb)

open scoped Classical in
noncomputable def ascents [Fintype V] {k : ℕ} (D : Orientation G) (c : V → Fin k) : ℕ :=
  (Finset.univ.filter fun p : {p : V × V // D.arc p.1 p.2} => c p.val.1 < c p.val.2).card

private theorem ascents_eq_edgeCount_iff [Fintype V] {k : ℕ} (D : Orientation G) (c : V → Fin k) :
    D.ascents c = edgeCount G ↔ D.Strict c := by
  classical
  have he : Fintype.card {p : V × V // D.arc p.1 p.2} = edgeCount G := by
    let : Fintype G.edgeSet := Fintype.ofFinite _
    rw [edgeCount, Nat.card_eq_fintype_card]
    exact Fintype.card_congr D.arcEquivEdge
  rw [ascents, ← he, Finset.card_eq_iff_eq_univ, Finset.filter_eq_self]
  constructor
  · intro h a b hab
    exact h ⟨(a, b), hab⟩ (Finset.mem_univ _)
  · rintro h ⟨⟨a, b⟩, hab⟩ _
    exact h hab

open scoped Classical in
noncomputable def chromaticCoefficients [Fintype V] (D : Orientation G) : ChromaticTable :=
  fun t k m =>
    (Finset.univ.filter fun c : V → Fin k =>
      Proper G c ∧ D.ascents c = t ∧ profile c = m).card

open scoped Classical in
noncomputable def strictCoefficients [Fintype V] (D : Orientation G) : ColorTable :=
  fun k m =>
    (Finset.univ.filter fun c : V → Fin k => D.Strict c ∧ profile c = m).card

private theorem chromatic_pos_iff [Fintype V] (D : Orientation G) {t k : ℕ} {m : Fin k → ℕ} :
    0 < D.chromaticCoefficients t k m ↔
      ∃ c : V → Fin k, Proper G c ∧ D.ascents c = t ∧ profile c = m := by
  classical
  simp [chromaticCoefficients, Finset.card_pos, Finset.Nonempty]

private theorem strict_pos_iff [Fintype V] (D : Orientation G) {k : ℕ} {m : Fin k → ℕ} :
    0 < D.strictCoefficients k m ↔ ∃ c : V → Fin k, D.Strict c ∧ profile c = m := by
  classical
  simp [strictCoefficients, Finset.card_pos, Finset.Nonempty]

theorem top_coefficient [Fintype V] (D : Orientation G) :
    D.chromaticCoefficients (edgeCount G) = D.strictCoefficients := by
  classical
  funext k m
  unfold chromaticCoefficients strictCoefficients
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.ascents_eq_edgeCount_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1.proper, h⟩⟩

/-- A strict coloring in which exactly the sources receive the first color. -/
private theorem exists_strict_zero_iff_source [Fintype V] (D : Orientation G) (hG : G.IsAcyclic) :
    ∃ c : V → Fin (Fintype.card V + 1), D.Strict c ∧ ∀ b, c b = 0 ↔ D.IsSource b := by
  refine ⟨fun b => ⟨D.rank b, (D.rank_lt_card hG b).trans (Nat.lt_succ_self _)⟩, ?_, ?_⟩
  · intro a b h
    exact D.rank_lt hG h
  · intro b
    rw [← D.rank_eq_zero b, Fin.ext_iff]
    rfl

/-- The largest exponent of the first color among nonzero top-ascent coefficients. -/
theorem isGreatest_first_exponent_top [Fintype V] (D : Orientation G) (hG : G.IsAcyclic) :
    IsGreatest {d : ℕ | ∃ (k : ℕ) (m : Fin (k + 1) → ℕ),
      0 < D.chromaticCoefficients (edgeCount G) (k + 1) m ∧ m 0 = d} D.sources.card := by
  classical
  rw [D.top_coefficient]
  constructor
  · obtain ⟨c, hc, hz⟩ := D.exists_strict_zero_iff_source hG
    refine ⟨Fintype.card V, profile c, D.strict_pos_iff.mpr ⟨c, hc, rfl⟩, ?_⟩
    unfold profile
    congr 1
    ext b
    simpa using hz b
  · rintro d ⟨k, m, hm, rfl⟩
    obtain ⟨c, hc, rfl⟩ := D.strict_pos_iff.mp hm
    apply Finset.card_le_card
    intro b hb
    have hz : c b = 0 := (Finset.mem_filter.mp hb).2
    refine (D.mem_sources b).mpr (fun a ha => ?_)
    exact (Nat.not_lt_zero (c a).val) (by simpa [hz] using hc ha)

private theorem card_eq_of_chromatic_eq [Fintype V] [Fintype W] (D : Orientation G)
    (E : Orientation H) (hG : G.IsAcyclic) (h : D.chromaticCoefficients = E.chromaticCoefficients) :
    Fintype.card V = Fintype.card W := by
  obtain ⟨c, hc, _⟩ := D.exists_strict_zero_iff_source hG
  have hp := D.chromatic_pos_iff.mpr ⟨c, hc.proper, rfl, rfl⟩
  rw [h] at hp
  obtain ⟨d, _, _, hd⟩ := E.chromatic_pos_iff.mp hp
  rw [← sum_profile c, ← sum_profile d, hd]

private theorem edgeCount_add_one [Fintype V] (hG : G.IsTree) :
    edgeCount G + 1 = Fintype.card V := by
  let : Fintype G.edgeSet := Fintype.ofFinite _
  rw [edgeCount, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  exact hG.card_edgeFinset

/-- The highest ascent coefficients identify the matching orientation's root. -/
theorem matching_orientation [Fintype V] [Fintype W] (hG : G.IsTree) (hH : H.IsTree) (r : V)
    (E : Orientation H) (h : (away hG r).chromaticCoefficients = E.chromaticCoefficients) :
    ∃ s : W, (∀ b, E.IsSource b ↔ b = s) ∧ E = away hH s ∧
      (away hG r).strictCoefficients = E.strictCoefficients := by
  have hn := (away hG r).card_eq_of_chromatic_eq E hG.isAcyclic h
  have he : edgeCount G = edgeCount H := by
    have hg := edgeCount_add_one hG
    have hh := edgeCount_add_one hH
    omega
  have htop : (away hG r).chromaticCoefficients (edgeCount G) =
      E.chromaticCoefficients (edgeCount H) := by rw [h, he]
  have hsG := (away hG r).isGreatest_first_exponent_top hG.isAcyclic
  have hsH := E.isGreatest_first_exponent_top hH.isAcyclic
  rw [htop] at hsG
  have hs : (away hG r).sources.card = E.sources.card := hsG.unique hsH
  have hone : (away hG r).sources.card = 1 :=
    (away hG r).has_unique_source_iff.mp
      ⟨r, (isSource_away_iff hG r r).mpr rfl, fun b => (isSource_away_iff hG r b).mp⟩
  obtain ⟨s, hs, hunique⟩ := E.has_unique_source_iff.mpr (hs.symm.trans hone)
  refine ⟨s, fun b => ⟨hunique b, fun h => h.symm ▸ hs⟩,
    E.eq_away_of_unique_source hH hunique, ?_⟩
  rwa [(away hG r).top_coefficient, E.top_coefficient] at htop

end Orientation

/-- The literal multiset indexed by actual orientations of the given graph. -/
noncomputable def orientationMultiset [Fintype V] (G : SimpleGraph V) :
    Multiset ChromaticTable :=
  (Finset.univ : Finset (Orientation G)).val.map Orientation.chromaticCoefficients

theorem exists_matching_of_multiset_eq [Fintype V] [Fintype W]
    (h : orientationMultiset G = orientationMultiset H) (D : Orientation G) :
    ∃ E : Orientation H, D.chromaticCoefficients = E.chromaticCoefficients := by
  have hm : D.chromaticCoefficients ∈ orientationMultiset G :=
    Multiset.mem_map.mpr ⟨D, Finset.mem_univ D, rfl⟩
  rw [h] at hm
  obtain ⟨E, _, hE⟩ := Multiset.mem_map.mp hm
  exact ⟨E, hE.symm⟩

/-- The rooted order of Hasebe–Tsujie, read on the unique undirected path. -/
def Ancestor (G : SimpleGraph V) (r a b : V) : Prop :=
  ∃ p : G.Walk r b, p.IsPath ∧ a ∈ p.support

theorem ancestor_iff_follows [Fintype V] (hG : G.IsTree) (r a b : V) :
    Ancestor G r a b ↔ ∃ q : G.Walk a b, (Orientation.away hG r).Follows q := by
  let D := Orientation.away hG r
  have hr (b : V) := D.reaches_of_unique_source hG.isAcyclic
    (fun a => (Orientation.isSource_away_iff hG r a).mp) b
  constructor
  · rintro ⟨p, hp, ha⟩
    obtain ⟨p', hp'⟩ := hr b
    have he : p = p' := congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path r b).elim ⟨p, hp⟩
        ⟨p', D.isPath_of_follows hG.isAcyclic _ hp'⟩)
    obtain ⟨q, w, heq⟩ := Walk.mem_support_iff_exists_append.mp ha
    exact ⟨w, ((D.follows_append q w).mp (heq ▸ he.symm ▸ hp')).2⟩
  · rintro ⟨q, hq⟩
    obtain ⟨p, hp⟩ := hr a
    have hf := (D.follows_append p q).mpr ⟨hp, hq⟩
    exact ⟨p.append q, D.isPath_of_follows hG.isAcyclic _ hf,
      Walk.mem_support_iff_exists_append.mpr ⟨p, q, rfl⟩⟩

private theorem ancestor_iff_eq_or_before [Fintype V] (hG : G.IsTree) (r a b : V) :
    Ancestor G r a b ↔ a = b ∨ (Orientation.away hG r).Before a b := by
  rw [ancestor_iff_follows hG, (Orientation.away hG r).before_iff_walk]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons h q => exact Or.inr ⟨.cons h q, hp, by simp⟩
  · rintro (rfl | ⟨p, hp, _⟩)
    · exact ⟨.nil, trivial⟩
    · exact ⟨p, hp⟩

theorem before_iff_ancestor_ne [Fintype V] (hG : G.IsTree) (r a b : V) :
    (Orientation.away hG r).Before a b ↔ Ancestor G r a b ∧ a ≠ b := by
  rw [ancestor_iff_eq_or_before hG]
  constructor
  · intro h
    refine ⟨Or.inr h, fun he => ?_⟩
    subst b
    exact (Orientation.away hG r).before_irrefl hG.isAcyclic a h
  · rintro ⟨h, hn⟩
    exact h.resolve_left hn

def StrictRootedColoring {k : ℕ} (G : SimpleGraph V) (r : V) (c : V → Fin k) : Prop :=
  ∀ a b, Ancestor G r a b → a ≠ b → c a < c b

private theorem strict_away_iff [Fintype V] {k : ℕ} (hG : G.IsTree) (r : V) (c : V → Fin k) :
    (Orientation.away hG r).Strict c ↔ StrictRootedColoring G r c := by
  constructor
  · intro h a b hab hn
    have hb := (before_iff_ancestor_ne hG r a b).mpr ⟨hab, hn⟩
    clear hab hn
    induction hb with
    | single ha => exact h ha
    | tail _ ha ih => exact ih.trans (h ha)
  · intro h a b ha
    have hb := (before_iff_ancestor_ne hG r a b).mp (.single ha)
    exact h a b hb.1 hb.2

open scoped Classical in
noncomputable def strictRootedCoefficients [Fintype V] (G : SimpleGraph V) (r : V) : ColorTable :=
  fun k m =>
    (Finset.univ.filter fun c : V → Fin k => StrictRootedColoring G r c ∧ profile c = m).card

theorem strictCoefficients_away [Fintype V] (hG : G.IsTree) (r : V) :
    (Orientation.away hG r).strictCoefficients = strictRootedCoefficients G r := by
  classical
  funext k m
  simp only [Orientation.strictCoefficients, strictRootedCoefficients, strict_away_iff hG]

/-- The arcs of an oriented forest are exactly the covers of its reachability order. -/
private theorem Orientation.arc_iff_cover (D : Orientation G) (hG : G.IsAcyclic) (a b : V) :
    D.arc a b ↔ D.Before a b ∧ ¬ ∃ z, D.Before a z ∧ D.Before z b := by
  constructor
  · intro hab
    refine ⟨.single hab, ?_⟩
    rintro ⟨z, haz, hzb⟩
    obtain ⟨p, hp, hplen⟩ := D.before_iff_walk.mp haz
    obtain ⟨q, hq, hqlen⟩ := D.before_iff_walk.mp hzb
    have hw := D.isPath_of_follows hG _ ((D.follows_append p q).mpr ⟨hp, hq⟩)
    have he : (⟨p.append q, hw⟩ : G.Path a b) = SimpleGraph.Path.singleton (D.adj hab) :=
      (hG.subsingleton_path a b).elim _ _
    have hl := congrArg (fun w : G.Path a b => w.val.length) he
    change (p.append q).length = (Walk.cons (D.adj hab) .nil).length at hl
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hl
    omega
  · rintro ⟨hab, hcover⟩
    obtain ⟨p, hp, hl⟩ := D.before_iff_walk.mp hab
    cases p with
    | nil => simp at hl
    | @cons a z b haz p =>
      obtain ⟨h, hp⟩ := hp
      cases p with
      | nil => exact h
      | cons hzb q =>
        exact (hcover ⟨z, .single h, D.before_iff_walk.mpr ⟨.cons hzb q, hp, by simp⟩⟩).elim

theorem graphIso_of_ancestorIso [Fintype V] [Fintype W] (hG : G.IsTree) (hH : H.IsTree)
    {r : V} {s : W} (e : Ancestor G r ≃r Ancestor H s) : Nonempty (G ≃g H) := by
  have hb (a b : V) : (Orientation.away hH s).Before (e a) (e b) ↔
      (Orientation.away hG r).Before a b := by
    rw [before_iff_ancestor_ne hG, before_iff_ancestor_ne hH, e.map_rel_iff, e.injective.ne_iff]
  have hArc (a b : V) : (Orientation.away hH s).arc (e a) (e b) ↔
      (Orientation.away hG r).arc a b := by
    rw [(Orientation.away hG r).arc_iff_cover hG.isAcyclic,
      (Orientation.away hH s).arc_iff_cover hH.isAcyclic, hb]
    refine and_congr_right (fun _ => not_congr ?_)
    constructor
    · rintro ⟨w, ha, hb'⟩
      obtain ⟨z, rfl⟩ := e.surjective w
      exact ⟨z, (hb a z).mp ha, (hb z b).mp hb'⟩
    · rintro ⟨z, ha, hb'⟩
      exact ⟨e z, (hb a z).mpr ha, (hb z b).mpr hb'⟩
  exact ⟨{
    toEquiv := e.toEquiv
    map_rel_iff' := fun {a b} => by
      change H.Adj (e a) (e b) ↔ G.Adj a b
      rw [(Orientation.away hH s).edge_iff, (Orientation.away hG r).edge_iff, hArc, hArc]
  }⟩

end D5.S3.Combinatorics.Graph.Coloring.OrientationCoefficients
