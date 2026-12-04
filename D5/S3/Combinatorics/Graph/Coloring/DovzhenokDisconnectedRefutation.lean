/- GID: D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.claim; result=D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.result; claim=D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.claim
   digest: A totally colored two-edge matching admits only irregular hosts of order at most one. -/

/-
admission_basis: open-problem-resolution (#39677; Refuted).
Direct frozen dependencies: none. The designated result is exempt from Reg
under the explicit refutation-result provision of CLAUDE.md §3.9.
-/

import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Totally colored disconnected patterns

Dovzhenok's Problem 1(2) asks whether every eligible disconnected pattern
has infinitely many irregular hosts. The two components of the witness
are distinguished by their vertex colors. Their unordered edges index
the qualifying subgraphs, including subgraphs that omit extra host edges.
-/

namespace D5.S3.Combinatorics.Graph.Coloring.DovzhenokDisconnectedRefutation

open SimpleGraph
open scoped Sym2

/-- Color assignments to the vertices and unordered pairs of a simple graph.
Only the restriction of the second assignment to edges is used. -/
structure TotalGraph (C V : Type) where
  graph : SimpleGraph V
  vertexColor : V → C
  edgeColor : Sym2 V → C

variable {C V W : Type}

/-- A color-preserving copy, whose image can omit host edges. -/
def PreservesColors {G : TotalGraph C V} {F : TotalGraph C W}
    (f : F.graph.Copy G.graph) : Prop :=
  (∀ v, G.vertexColor (f v) = F.vertexColor v) ∧
    ∀ v w, F.graph.Adj v w → G.edgeColor s(f v, f w) = F.edgeColor s(v, w)

/-- The host subgraph is color-isomorphic to the pattern with its inherited colors. -/
def IsCopy (F : TotalGraph C W) (G : TotalGraph C V) (S : G.graph.Subgraph) : Prop :=
  ∃ e : F.graph ≃g S.coe,
    (∀ v, G.vertexColor (e v).val = F.vertexColor v) ∧
    ∀ v w, F.graph.Adj v w → G.edgeColor s((e v).val, (e w).val) = F.edgeColor s(v, w)

private theorem isCopy_iff_image {F : TotalGraph C W} {G : TotalGraph C V}
    {S : G.graph.Subgraph} :
    IsCopy F G S ↔ ∃ f : F.graph.Copy G.graph, PreservesColors f ∧ f.toSubgraph = S := by
  constructor
  · rintro ⟨e, hvertex, hedge⟩
    let f := S.coeCopy.comp e.toCopy
    exact ⟨f, ⟨hvertex, hedge⟩, by
      simp only [f, SimpleGraph.Copy.toSubgraph, SimpleGraph.Copy.comp, Subgraph.map_comp,
        Subgraph.map_iso_top]
      exact S.map_hom_top⟩
  · rintro ⟨f, ⟨hvertex, hedge⟩, rfl⟩
    exact ⟨f.isoToSubgraph, hvertex, hedge⟩

/-- The number of distinct qualifying subgraphs containing a given vertex. -/
noncomputable def copyDegree (F : TotalGraph C W) (G : TotalGraph C V) (v : V) : ℕ :=
  Nat.card {S : G.graph.Subgraph // IsCopy F G S ∧ v ∈ S.verts}

/-- A graph isomorphism preserving every vertex and edge color. -/
def ColorIso (G : TotalGraph C V) (H : TotalGraph C W) : Prop :=
  ∃ e : G.graph ≃g H.graph, PreservesColors e.toCopy

/-- The universal sufficient condition in Dovzhenok's Problem 1(2). -/
def claim : Prop :=
  ∀ (C : Type) [Nonempty C] (W : Type) [Fintype W] (F : TotalGraph C W),
    3 ≤ Fintype.card W → ¬F.graph.Connected → 2 ≤ Nat.card F.graph.edgeSet →
    ∃ G : ℕ → Σ n : ℕ, TotalGraph C (Fin n),
      (∀ i, Function.Injective (copyDegree F (G i).2)) ∧
      Pairwise (fun i j => ¬ColorIso (G i).2 (G j).2)

private def pattern : TotalGraph Bool (Bool × Bool) where
  graph := SimpleGraph.fromRel fun x y => x.1 = y.1 ∧ x.2 ≠ y.2
  vertexColor := Prod.fst
  edgeColor := fun _ => true

private theorem pattern_adj (x y : Bool × Bool) :
    pattern.graph.Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  rw [show pattern.graph = SimpleGraph.fromRel _ from rfl, SimpleGraph.fromRel_adj]
  grind

private theorem pattern_disconnected : ¬pattern.graph.Connected := by
  have sameColor {x y : Bool × Bool} (p : pattern.graph.Walk x y) : x.1 = y.1 := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact ((pattern_adj _ _).mp h).1.trans ih
  intro h
  obtain ⟨p⟩ := h.preconnected (true, false) (false, false)
  cases sameColor p

private theorem pattern_edge_card : 2 ≤ Nat.card pattern.graph.edgeSet := by
  let f : Bool → pattern.graph.edgeSet := fun c =>
    ⟨s((c, false), (c, true)), (pattern.graph.mem_edgeSet).mpr <|
      (pattern_adj _ _).mpr ⟨rfl, Bool.false_ne_true⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    have he : s((a, false), (a, true)) = s((b, false), (b, true)) :=
      congrArg Subtype.val h
    have hm : (a, false) ∈ s((b, false), (b, true)) :=
      he ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hm with h | h <;> exact congrArg Prod.fst h
  simpa using Nat.card_le_card_of_injective f hf

private def mono (G : TotalGraph Bool V) (c : Bool) : SimpleGraph V where
  Adj v w := G.graph.Adj v w ∧ G.vertexColor v = c ∧ G.vertexColor w = c ∧
    G.edgeColor s(v, w) = true
  symm := ⟨by
    intro v w h
    exact ⟨h.1.symm, h.2.2.1, h.2.1, Sym2.eq_swap ▸ h.2.2.2⟩⟩
  loopless := ⟨fun v h => G.graph.irrefl (v := v) h.1⟩

private theorem color_of_mem_mono {G : TotalGraph Bool V} {c : Bool} {e : (mono G c).edgeSet}
    {v : V} (hv : v ∈ e.val) : G.vertexColor v = c := by
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
  have he := e.prop
  rw [hw] at he
  exact ((mono G c).mem_edgeSet.mp he).2.1

private def PairEdges (G : TotalGraph Bool V) :=
  (mono G true).edgeSet × (mono G false).edgeSet

private def pairSubgraph (G : TotalGraph Bool V) (p : PairEdges G) : G.graph.Subgraph where
  verts := {v | v ∈ p.1.val ∨ v ∈ p.2.val}
  Adj v w := s(v, w) = p.1.val ∨ s(v, w) = p.2.val
  adj_sub := by
    rintro v w (h | h)
    · exact ((mono G true).mem_edgeSet.mp (h.symm ▸ p.1.prop)).1
    · exact ((mono G false).mem_edgeSet.mp (h.symm ▸ p.2.prop)).1
  edge_vert := by
    intro v w h
    change s(v, w) = p.1.val ∨ s(v, w) = p.2.val at h
    rcases h with he | he
    · exact Or.inl (he ▸ Sym2.mem_mk_left v w)
    · exact Or.inr (he ▸ Sym2.mem_mk_left v w)
  symm := ⟨by
    intro v w h
    exact h.imp (fun he => Sym2.eq_swap.trans he) (fun he => Sym2.eq_swap.trans he)⟩

private theorem pairSubgraph_injective (G : TotalGraph Bool V) :
    Function.Injective (pairSubgraph G) := by
  intro p q h
  have edges (e : Sym2 V) : (e = p.1.val ∨ e = p.2.val) ↔ (e = q.1.val ∨ e = q.2.val) := by
    induction e using Sym2.ind with
    | _ v w =>
      change (pairSubgraph G p).Adj v w ↔ (pairSubgraph G q).Adj v w
      rw [h]
  have separated (e : (mono G true).edgeSet) (f : (mono G false).edgeSet) : e.val ≠ f.val := by
    intro he
    let v := e.val.out.1
    have hv : v ∈ e.val := Sym2.out_fst_mem _
    exact (Ne.symm Bool.false_ne_true) ((color_of_mem_mono (e := e) hv).symm.trans
      (color_of_mem_mono (e := f) (he ▸ hv)))
  apply Prod.ext
  · exact Subtype.ext (((edges p.1.val).mp (Or.inl rfl)).resolve_right (separated _ _))
  · exact Subtype.ext (((edges p.2.val).mp (Or.inr rfl)).resolve_left (Ne.symm (separated _ _)))

private theorem copy_image (G : TotalGraph Bool V)
    (f : pattern.graph.Copy G.graph) (hc : PreservesColors (F := pattern) (G := G) f) :
    ∃ p : PairEdges G, f.toSubgraph = pairSubgraph G p := by
  have edge (c : Bool) : pattern.graph.Adj (c, false) (c, true) :=
    (pattern_adj _ _).mpr ⟨rfl, Bool.false_ne_true⟩
  let e (c : Bool) : (mono G c).edgeSet :=
    ⟨s(f (c, false), f (c, true)), (mono G c).mem_edgeSet.mpr
      ⟨f.toHom.map_adj (edge c), hc.1 _, hc.1 _, hc.2 _ _ (edge c)⟩⟩
  refine ⟨(e true, e false), Subgraph.ext ?_ ?_⟩
  · ext v
    change (v ∈ f.toSubgraph.verts) ↔
      (v ∈ s(f (true, false), f (true, true)) ∨ v ∈ s(f (false, false), f (false, true)))
    simp only [SimpleGraph.Copy.toSubgraph, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ,
      Set.mem_range, Sym2.mem_iff]
    constructor
    · rintro ⟨⟨c, d⟩, rfl⟩
      cases c <;> cases d <;> simp
    · rintro ((h | h) | (h | h))
      · exact ⟨(true, false), h.symm⟩
      · exact ⟨(true, true), h.symm⟩
      · exact ⟨(false, false), h.symm⟩
      · exact ⟨(false, true), h.symm⟩
  · funext v w
    apply propext
    change f.toSubgraph.Adj v w ↔
      s(v, w) = s(f (true, false), f (true, true)) ∨
      s(v, w) = s(f (false, false), f (false, true))
    simp only [SimpleGraph.Copy.toSubgraph, Subgraph.map_adj, Subgraph.top_adj, Relation.Map]
    constructor
    · rintro ⟨⟨c, d⟩, ⟨c', d'⟩, hadj, rfl, rfl⟩
      obtain ⟨rfl, hne⟩ := (pattern_adj _ _).mp hadj
      cases c <;> cases d <;> cases d' <;> simp_all [Sym2.eq_swap]
    · have back (c : Bool) (h : s(v, w) = s(f (c, false), f (c, true))) :
          ∃ a b, pattern.graph.Adj a b ∧ f.toHom a = v ∧ f.toHom b = w := by
        rcases (Sym2.mk_eq_mk_iff (p := (v, w)) (q := (f (c, false), f (c, true)))).mp h with h | h
        · exact ⟨(c, false), (c, true), edge c, (congrArg Prod.fst h).symm,
            (congrArg Prod.snd h).symm⟩
        · exact ⟨(c, true), (c, false), (edge c).symm, (congrArg Prod.fst h).symm,
            (congrArg Prod.snd h).symm⟩
      exact fun h => h.elim (back true) (back false)

private theorem pair_isCopy (G : TotalGraph Bool V) (p : PairEdges G) :
    IsCopy pattern G (pairSubgraph G p) := by
  let e : Bool → Sym2 V := fun c => if c then p.1.val else p.2.val
  have he (c : Bool) : e c ∈ (mono G c).edgeSet := by
    cases c
    · exact p.2.prop
    · exact p.1.prop
  let g (c : Bool) (b : Bool) : V := if b then (e c).out.2 else (e c).out.1
  have gEdge (c : Bool) : s(g c false, g c true) = e c :=
    Sym2.mk_fst_out_snd_out _
  have gAdj (c : Bool) : (mono G c).Adj (g c false) (g c true) :=
    (mono G c).mem_edgeSet.mp ((gEdge c).symm ▸ he c)
  have gColor (c b : Bool) : G.vertexColor (g c b) = c := by
    cases b
    · exact (gAdj c).2.1
    · exact (gAdj c).2.2.1
  have gInj (c : Bool) : Function.Injective (g c) := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact ((gAdj c).1.ne hab).elim
    · exact ((gAdj c).1.ne hab.symm).elim
    · rfl
  have gColoredAdj (c a b : Bool) (hne : a ≠ b) : (mono G c).Adj (g c a) (g c b) := by
    cases a <;> cases b
    · exact (hne rfl).elim
    · exact gAdj c
    · exact (gAdj c).symm
    · exact (hne rfl).elim
  let f : pattern.graph.Copy G.graph :=
    { toHom := ⟨fun x => g x.1 x.2, by
        rintro ⟨c, a⟩ ⟨d, b⟩ h
        rcases (pattern_adj _ _).mp h with ⟨rfl, hne⟩
        exact (gColoredAdj c a b hne).1⟩
      injective' := by
        rintro ⟨c, a⟩ ⟨d, b⟩ (h : g c a = g d b)
        have hcd : c = d := (gColor c a).symm.trans ((congrArg G.vertexColor h).trans (gColor d b))
        subst d
        rw [gInj c h] }
  have hc : PreservesColors (G := G) (F := pattern) f := by
    refine ⟨fun x => gColor x.1 x.2, ?_⟩
    rintro ⟨c, a⟩ ⟨d, b⟩ h
    rcases (pattern_adj _ _).mp h with ⟨rfl, hne⟩
    exact (gColoredAdj c a b hne).2.2.2
  obtain ⟨q, hq⟩ := copy_image G f hc
  have edgeOfPair (c : Bool) :
      (pairSubgraph G q).Adj (g c false) (g c true) := by
    rw [← hq]
    exact ⟨(c, false), (c, true), (pattern_adj _ _).mpr ⟨rfl, Bool.false_ne_true⟩, rfl, rfl⟩
  have hq₁ : p.1.val = q.1.val := by
    have h := edgeOfPair true
    change s(g true false, g true true) = q.1.val ∨ s(g true false, g true true) = q.2.val at h
    rw [gEdge] at h
    refine h.resolve_right fun heq => ?_
    have hm : g true false ∈ q.2.val := heq ▸ Sym2.out_fst_mem (e true)
    exact Bool.false_ne_true ((color_of_mem_mono hm).symm.trans (gColor true false))
  have hq₂ : p.2.val = q.2.val := by
    have h := edgeOfPair false
    change s(g false false, g false true) = q.1.val ∨ s(g false false, g false true) = q.2.val at h
    rw [gEdge] at h
    refine h.resolve_left fun heq => ?_
    have hm : g false false ∈ q.1.val := heq ▸ Sym2.out_fst_mem (e false)
    exact Bool.false_ne_true ((gColor false false).symm.trans (color_of_mem_mono hm))
  have hpq : p = q := Prod.ext (Subtype.ext hq₁) (Subtype.ext hq₂)
  exact isCopy_iff_image.mpr ⟨f, hc, hq.trans (congrArg (pairSubgraph G) hpq.symm)⟩

private noncomputable def incidentEquiv (G : TotalGraph Bool V) (v : V)
    (hv : G.vertexColor v = true) :
    ((mono G true).incidenceSet v × (mono G false).edgeSet) ≃
      {S : G.graph.Subgraph // IsCopy pattern G S ∧ v ∈ S.verts} := by
  let pair (p : (mono G true).incidenceSet v × (mono G false).edgeSet) : PairEdges G :=
    (⟨p.1.val, p.1.prop.1⟩, p.2)
  refine Equiv.ofBijective (fun p => ⟨pairSubgraph G (pair p), pair_isCopy G (pair p),
    Or.inl p.1.prop.2⟩) ⟨?_, ?_⟩
  · intro a b h
    have hp : pair a = pair b := pairSubgraph_injective G (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg (fun p : PairEdges G => p.1.val) hp))
      (congrArg (fun p : PairEdges G => p.2) hp)
  · intro S
    obtain ⟨f, hc, hf⟩ := isCopy_iff_image.mp S.prop.1
    obtain ⟨p, hp⟩ := copy_image G f hc
    have hm : v ∈ p.1.val ∨ v ∈ p.2.val := by
      have hm := S.prop.2
      rw [← hf, hp] at hm
      exact hm
    have hred := hm.resolve_right fun hblue =>
      Bool.false_ne_true ((color_of_mem_mono hblue).symm.trans hv)
    exact ⟨(⟨p.1.val, p.1.prop, hred⟩, p.2), Subtype.ext (hp.symm.trans hf)⟩

private theorem degree_repeats {U : Type} [Fintype U] [Nontrivial U] (H : SimpleGraph U)
    [DecidableRel H.Adj] : ¬Function.Injective (fun v => H.degree v) := by
  intro hinj
  let d (u : U) : Fin (Fintype.card U) := ⟨H.degree u, H.degree_lt_card_verts u⟩
  have hd : Function.Injective d := fun _ _ h => hinj (congrArg Fin.val h)
  have hsurj : Function.Surjective d :=
    ((Fintype.bijective_iff_injective_and_card d).mpr ⟨hd, by simp⟩).2
  obtain ⟨a, ha⟩ := hsurj ⟨0, Fintype.card_pos⟩
  obtain ⟨b, hb⟩ := hsurj ⟨Fintype.card U - 1, by have := Fintype.card_pos (α := U); omega⟩
  have ha' : H.degree a = 0 := congrArg Fin.val ha
  have hb' : H.degree b = Fintype.card U - 1 := congrArg Fin.val hb
  exact ((H.degree_eq_zero a).mp ha').not_isUniversal b ((H.degree_eq_card_sub_one b).mp hb')

private theorem small_host [Finite V] (G : TotalGraph Bool V)
    (hirreg : Function.Injective (copyDegree pattern G)) : Subsingleton V := by
  classical
  let := Fintype.ofFinite V
  by_cases hex : Nonempty (PairEdges G)
  · obtain ⟨p⟩ := hex
    let R := {v : V // G.vertexColor v = true}
    let H : SimpleGraph R := (mono G true).induce {v | G.vertexColor v = true}
    let a : R := ⟨p.1.val.out.1, color_of_mem_mono (Sym2.out_fst_mem _)⟩
    let b : R := ⟨p.1.val.out.2, color_of_mem_mono (Sym2.out_snd_mem _)⟩
    have hEdge : (mono G true).Adj a.val b.val :=
      (mono G true).mem_edgeSet.mp ((Sym2.mk_fst_out_snd_out p.1.val).symm ▸ p.1.prop)
    let : Nontrivial R := ⟨⟨a, b, fun h => hEdge.ne (congrArg Subtype.val h)⟩⟩
    have count (v : R) :
        copyDegree pattern G v.val = H.degree v * Nat.card (mono G false).edgeSet := by
      have heq : (mono G true).neighborSet v.val ≃ H.neighborSet v :=
        { toFun := fun w => ⟨⟨w.val, w.prop.2.2.1⟩, w.prop⟩
          invFun := fun w => ⟨w.val.val, w.prop⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hcount : Nat.card ((mono G true).incidenceSet v.val) = H.degree v := by
        rw [Nat.card_eq_fintype_card, SimpleGraph.card_incidenceSet_eq_degree,
          ← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr heq,
          SimpleGraph.card_neighborSet_eq_degree]
      rw [copyDegree, ← Nat.card_congr (incidentEquiv G v.val v.prop), Nat.card_prod, hcount]
    exfalso
    apply degree_repeats H
    intro u v h
    apply Subtype.ext
    apply hirreg
    change H.degree u = H.degree v at h
    rw [count u, count v, h]
  · refine ⟨fun u v => hirreg ?_⟩
    have zero (w : V) : copyDegree pattern G w = 0 := by
      let : IsEmpty {S : G.graph.Subgraph // IsCopy pattern G S ∧ w ∈ S.verts} :=
        ⟨fun S => by
          obtain ⟨f, hc, _⟩ := isCopy_iff_image.mp S.prop.1
          obtain ⟨p, _⟩ := copy_image G f hc
          exact hex ⟨p⟩⟩
      exact Nat.card_of_isEmpty
    rw [zero u, zero v]

/-- The colored matching rules out an infinite family of irregular hosts. -/
theorem result : ¬claim := by
  classical
  intro h
  obtain ⟨G, hirreg, hpair⟩ :=
    h Bool (Bool × Bool) pattern (by decide) pattern_disconnected pattern_edge_card
  have size (i : ℕ) : (G i).1 < 2 := by
    let := small_host (G i).2 (hirreg i)
    have hcard : Fintype.card (Fin (G i).1) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    simpa using hcard
  let code (i : ℕ) : Option Bool :=
    if hi : 0 < (G i).1 then some ((G i).2.vertexColor ⟨0, hi⟩) else none
  apply not_injective_infinite_finite code
  intro i j hij
  by_contra hne
  apply hpair hne
  have hsize : (G i).1 = (G j).1 := by
    dsimp [code] at hij
    split at hij <;> split at hij <;> try contradiction
    all_goals have := size i; have := size j; omega
  let e : Fin (G i).1 ≃ Fin (G j).1 := finCongr hsize
  let := small_host (G i).2 (hirreg i)
  let := small_host (G j).2 (hirreg j)
  have noEdge {n : ℕ} [Subsingleton (Fin n)] (H : SimpleGraph (Fin n)) (a b : Fin n) :
      ¬ H.Adj a b := fun hadj => hadj.ne (Subsingleton.elim _ _)
  let iso : (G i).2.graph ≃g (G j).2.graph :=
    { toEquiv := e
      map_rel_iff' := fun {a b} =>
        ⟨fun h => (noEdge _ _ _ h).elim, fun h => (noEdge _ _ _ h).elim⟩ }
  refine ⟨iso, ⟨?_, fun a b hadj => (noEdge _ a b hadj).elim⟩⟩
  intro v
  have hi : 0 < (G i).1 := Nat.zero_lt_of_lt v.isLt
  have hj : 0 < (G j).1 := hsize ▸ hi
  have hc : (G i).2.vertexColor ⟨0, hi⟩ = (G j).2.vertexColor ⟨0, hj⟩ := by
    simpa [code, hi, hj] using hij
  change (G j).2.vertexColor (e v) = (G i).2.vertexColor v
  rw [Subsingleton.elim v ⟨0, hi⟩, Subsingleton.elim (e ⟨0, hi⟩) ⟨0, hj⟩]
  exact hc.symm


end D5.S3.Combinatorics.Graph.Coloring.DovzhenokDisconnectedRefutation

-- The end-of-file linter rechecks the mandatory single-line utility header.
set_option linter.style.longLine.maxLineLength 400
