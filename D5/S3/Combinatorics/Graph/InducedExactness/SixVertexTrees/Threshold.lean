/- GID: D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.claim; result=D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.result; claim=D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.claim
   digest: The broom, double star and three-one-one spider have exact host threshold fifteen. -/

import D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.SpiderCertificate
import D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.DoubleStarCertificate
import D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.BroomCertificate
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold

open SimpleGraph Replay
open CaroTuzaZarbRamseyRefutation (Exact)
open D5.S3.Combinatorics.Graph.SpiderExactness
open scoped SimpleGraph

set_option autoImplicit false

private theorem restricted_of_exact {p : Pattern} {n : Nat} {G : SimpleGraph (Fin n)}
    (h : Exact p.graph G) : RestrictedExact p G := by
  classical
  intro e
  rcases h.2 e with hiso | ⟨hleft, hright⟩
  · obtain ⟨iso⟩ := hiso
    have eq := iso.card_edgeFinset_eq
    exact ⟨fun hlt => (ne_of_lt (Finset.card_lt_card (edgeFinset_strict_mono hlt))) eq,
      fun hlt => (ne_of_lt (Finset.card_lt_card (edgeFinset_strict_mono hlt))) eq.symm⟩
  · exact ⟨fun hlt => hleft (.of_le hlt.le), fun hlt => hright (.of_le hlt.le)⟩

private def together {a b : Nat} (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b)) :
    SimpleGraph (Fin (a + b)) :=
  (A.sum B).comap finSumFinEquiv.symm

private instance {a b : Nat} (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b))
    [DecidableRel A.Adj] [DecidableRel B.Adj] : DecidableRel (together A B).Adj :=
  fun i j =>
    let d (x y : Fin a ⊕ Fin b) : Decidable ((A.sum B).Adj x y) :=
      match x, y with
      | .inl u, .inl v => inferInstanceAs (Decidable (A.Adj u v))
      | .inr u, .inr v => inferInstanceAs (Decidable (B.Adj u v))
      | .inl _, .inr _ => isFalse (by simp)
      | .inr _, .inl _ => isFalse (by simp)
    d (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

private def Fits (p : Pattern) (S : SimpleGraph (Fin 6)) : Prop :=
  ∃ f : Fin 6 ↪ Fin 6, S.comap f < p.graph

private theorem fits_of_labels {p : Pattern} {S : SimpleGraph (Fin 6)} (f : Fin 6 → Fin 6)
    (hinj : Function.Injective f)
    (hle : ∀ i j, S.Adj (f i) (f j) → p.graph.Adj i j)
    (hproper : ∃ i j, p.graph.Adj i j ∧ ¬ S.Adj (f i) (f j)) : Fits p S := by
  obtain ⟨i, j, hij, hno⟩ := hproper
  exact ⟨⟨f, hinj⟩, lt_of_le_not_ge (fun _ _ => hle _ _) (fun h => hno (h hij))⟩

private abbrev edge : SimpleGraph (Fin 2) := ⊤
private abbrev emptyPair : SimpleGraph (Fin 2) := ⊥
private abbrev single : SimpleGraph (Fin 1) := ⊤

private theorem twoEdges_fits (p : Pattern) : Fits p (together edge (together edge emptyPair)) := by
  cases p
  · exact fits_of_labels ![0,1,4,5,2,3] (by decide) (by decide) (by decide)
  · exact fits_of_labels ![0,2,1,4,3,5] (by decide) (by decide) (by decide)
  · exact fits_of_labels ![0,1,2,3,4,5] (by decide) (by decide) (by decide)

private theorem pathEdge_fits (p : Pattern) :
    Fits p (together (pathGraph 3) (together edge single)) := by
  cases p
  · exact fits_of_labels ![1,0,2,5,3,4] (by decide) (by decide) (by decide)
  · exact fits_of_labels ![1,3,0,2,4,5] (by decide) (by decide) (by decide)
  · exact fits_of_labels ![1,0,3,4,2,5] (by decide) (by decide) (by decide)

variable {V : Type*} {G : SimpleGraph V}

private def Separated {a b : Nat} (e : Fin a ↪ V) (f : Fin b ↪ V) : Prop :=
  (∀ i j, e i ≠ f j) ∧ ∀ i j, ¬ G.Adj (e i) (f j)

private def join {a b : Nat} {e : Fin a ↪ V} {f : Fin b ↪ V}
    (h : Separated (G := G) e f) : Fin (a + b) ↪ V :=
  finSumFinEquiv.symm.toEmbedding.trans
    ⟨Sum.elim e f, e.injective.sumElim f.injective h.1⟩

private theorem join_le {a b : Nat} {e : Fin a ↪ V} {f : Fin b ↪ V}
    {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)}
    (h : Separated (G := G) e f) (ha : G.comap e ≤ A) (hb : G.comap f ≤ B) :
    G.comap (join h) ≤ together A B := by
  have hs : G.comap (Sum.elim e f) ≤ A.sum B := by
    rintro (i | i) (j | j) hij
    · exact ha hij
    · exact (h.2 i j hij).elim
    · exact (h.2 j i hij.symm).elim
    · exact hb hij
  exact fun _ _ hij => hs hij

private theorem reject {p : Pattern} {S : SimpleGraph (Fin 6)}
    (hG : RestrictedExact p G) (e : Fin 6 ↪ V) (he : G.comap e ≤ S)
    (hS : Fits p S) : False := by
  obtain ⟨f, hf⟩ := hS
  exact (hG (f.trans e)).2 (lt_of_le_of_lt (fun i j h => @he (f i) (f j) h) hf)

private theorem choose [Finite V] {s : Set V} {k : Nat} (hk : k ≤ s.ncard) :
    ∃ e : Fin k ↪ V, ∀ i, e i ∈ s := by
  let : Fintype s := Fintype.ofFinite s
  have hc : Fintype.card (Fin k) ≤ Fintype.card s := by
    rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨e.trans (Function.Embedding.subtype (· ∈ s)), fun i => (e i).property⟩

private theorem separate_component {C : G.ConnectedComponent}
    {a b : Nat} {e : Fin a ↪ V} {f : Fin b ↪ V}
    (he : ∀ i, e i ∈ C.supp) (hf : ∀ j, f j ∉ C.supp) : Separated (G := G) e f :=
  ⟨fun i j h => hf j (h ▸ he i), fun i j h => hf j ((C.mem_supp_congr_adj h).mp (he i))⟩

private theorem join_in {s : Set V} {a b : Nat} {e : Fin a ↪ V} {f : Fin b ↪ V}
    {h : Separated (G := G) e f} (he : ∀ i, e i ∈ s) (hf : ∀ j, f j ∈ s) :
    ∀ i, join h i ∈ s := by
  intro i
  change Sum.elim e f (finSumFinEquiv.symm i) ∈ s
  cases finSumFinEquiv.symm i with
  | inl j => exact he j
  | inr j => exact hf j

private def pair (v w : V) (hne : v ≠ w) : Fin 2 ↪ V :=
  ⟨![v,w], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl⟩

private theorem exists_separatedPair [Finite V] {s : Set V}
    (hroom : 2 ≤ s.ncard) (hsize : ∀ C : G.ConnectedComponent, C.supp.ncard < s.ncard) :
    ∃ e : Fin 2 ↪ V, (∀ i, e i ∈ s) ∧ G.comap e ≤ emptyPair := by
  obtain ⟨f, hf⟩ := choose hroom
  let C := G.connectedComponentMk (f 0)
  have hC : f 0 ∈ C.supp := rfl
  have hne : ¬ s ⊆ C.supp := fun h => (not_le_of_gt (hsize C)) (Set.ncard_le_ncard h)
  obtain ⟨w, hw, hwC⟩ : ∃ w, w ∈ s ∧ w ∉ C.supp := by simpa [Set.subset_def] using hne
  have hd : f 0 ≠ w := fun h => hwC (h ▸ hC)
  have hn : ¬ G.Adj (f 0) w := fun h => hwC ((C.mem_supp_congr_adj h).mp hC)
  refine ⟨pair (f 0) w hd, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hf 0
    · exact hw
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (G.irrefl hij).elim
    · exact (hn hij).elim
    · exact (hn hij.symm).elim
    · exact (G.irrefl hij).elim

private theorem takePair [Finite V] {s : Set V}
    (hsize : ∀ C : G.ConnectedComponent, C.supp.ncard ≤ 5)
    {k : Nat} (hroom : 5 + k ≤ s.ncard) :
    ∃ (e : Fin 2 ↪ V) (t : Set V), t ⊆ s ∧ k ≤ t.ncard ∧ (∀ i, e i ∈ s) ∧
      ∀ {b : Nat} (f : Fin b ↪ V), (∀ j, f j ∈ t) → Separated (G := G) e f := by
  classical
  by_cases hasEdge : ∃ v ∈ s, ∃ w ∈ s, G.Adj v w
  · obtain ⟨v, hv, w, hw, hvw⟩ := hasEdge
    let C := G.connectedComponentMk v
    have hvC : v ∈ C.supp := rfl
    have hwC := (C.mem_supp_congr_adj hvw).mp hvC
    have hr := Set.ncard_le_ncard_sdiff_add_ncard s C.supp
    have hc := hsize C
    refine ⟨pair v w hvw.ne, s \ C.supp, Set.sdiff_subset, by omega, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hv
      · exact hw
    · intro b f hf
      apply separate_component (C := C) _ (fun j => (hf j).2)
      intro i
      fin_cases i
      · exact hvC
      · exact hwC
  · obtain ⟨e, he⟩ := choose (show 2 ≤ s.ncard by omega)
    have hsub : Set.range e ⊆ s := Set.range_subset_iff.mpr he
    have hecard : (Set.range e).ncard = 2 := by
      rw [Set.ncard_range_of_injective e.injective, Nat.card_fin]
    have hr := Set.ncard_le_ncard_sdiff_add_ncard s (Set.range e)
    refine ⟨e, s \ Set.range e, Set.sdiff_subset, by omega, he, ?_⟩
    intro b f hf
    exact ⟨fun i j h => (hf j).2 ⟨i, h⟩, fun i j h => hasEdge ⟨e i, he i, f j, (hf j).1, h⟩⟩

private theorem no_small_components {p : Pattern} {G : SimpleGraph (Fin 16)}
    (hG : RestrictedExact p G) (hsize : ∀ C : G.ConnectedComponent, C.supp.ncard ≤ 5) :
    False := by
  obtain ⟨e, t, _, ht, _, he⟩ :=
    takePair hsize (s := Set.univ) (k := 11) (by simp)
  obtain ⟨f, u, hu, huc, hf, hsep⟩ := takePair hsize (s := t) (k := 6) (by omega)
  obtain ⟨g, hg, hge⟩ := exists_separatedPair (G := G) (s := u) (by omega)
    (fun C => by have := hsize C; omega)
  let fg := join (hsep g hg)
  have hfg : ∀ i, fg i ∈ t := join_in hf (fun j => hu (hg j))
  exact reject hG (join (he fg hfg))
    (join_le _ le_top (join_le _ le_top hge)) (twoEdges_fits p)

private theorem connected_subgraph [Finite V] (C : G.ConnectedComponent)
    {k : Nat} (hk : 0 < k) (hc : k ≤ C.supp.ncard) :
    ∃ (e : Fin k ↪ V), (∀ i, e i ∈ C.supp) ∧ (G.comap e).Connected := by
  let : Fintype C := Fintype.ofFinite C
  have hcard : k ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    exact hc
  obtain ⟨s, hs, hconn⟩ :=
    ConnectedInduced.exists_finset_card_induce_connected C.connected_toSimpleGraph hk hcard
  let f := (Finset.equivFinOfCardEq hs).symm
  let inc : (s : Set C) ↪ V :=
    (Function.Embedding.subtype (· ∈ (s : Set C))).trans (Function.Embedding.subtype (· ∈ C.supp))
  exact ⟨f.toEmbedding.trans inc, fun i => (f i).val.property,
    (Iso.comap f (C.toSimpleGraph.induce (s : Set C))).connected_iff.mpr hconn⟩

private theorem component_bound {p : Pattern} {k : Nat} [Finite V]
    (hG : RestrictedExact p G) (hk : 0 < k)
    (forbid : ∀ H : SimpleGraph (Fin k), H.Connected → RestrictedExact p H → False)
    (C : G.ConnectedComponent) : C.supp.ncard < k := by
  by_contra! hc
  obtain ⟨e, _, conn⟩ := connected_subgraph C hk hc
  exact forbid _ conn (fun f => hG (f.trans e))

private theorem nonedge {p : Pattern} [Finite V] {s : Set V} (hG : RestrictedExact p G)
    (hsize : 6 ≤ s.ncard) :
    ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra! h
  obtain ⟨e, he⟩ := choose hsize
  have htop : (⊤ : SimpleGraph (Fin 6)) ≤ G.comap e :=
    fun i j hij => h (e i) (he i) (e j) (he j) (fun h => hij (e.injective h))
  have hpat : p.graph < (⊤ : SimpleGraph (Fin 6)) := by
    apply lt_of_le_not_ge le_top
    intro hh
    have hno : ¬ p.graph.Adj 3 5 := by cases p <;> decide
    exact hno (hh (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 3 5))
  exact (hG e).1 (lt_of_lt_of_le hpat htop)

private theorem third [Finite V] {s : Set V} {u v : V}
    (hsize : 3 ≤ s.ncard) : ∃ w ∈ s, u ≠ w ∧ v ≠ w := by
  classical
  have hr := Set.ncard_le_ncard_sdiff_add_ncard s ({u, v} : Set V)
  have hpair : ({u, v} : Set V).ncard ≤ 2 := by
    simpa only [Set.ncard_singleton] using Set.ncard_insert_le u ({v} : Set V)
  obtain ⟨e, he⟩ := choose (s := s \ {u, v}) (k := 1) (by omega)
  exact ⟨e 0, (he 0).1, fun h => (he 0).2 (by simp [← h]),
    fun h => (he 0).2 (by simp [← h])⟩

private def triple (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : Fin 3 ↪ V :=
  ⟨![u,v,w], by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (huv h).elim
    · exact (huw h).elim
    · exact (huv h.symm).elim
    · rfl
    · exact (hvw h).elim
    · exact (huw h.symm).elim
    · exact (hvw h.symm).elim
    · rfl⟩

private theorem subpath {p : Pattern} [Finite V] (hG : RestrictedExact p G) {s : Set V}
    (hs : 6 ≤ s.ncard) :
    ∃ e : Fin 3 ↪ V, (∀ i, e i ∈ s) ∧ G.comap e ≤ pathGraph 3 := by
  obtain ⟨u, hu, w, hw, huw, hno⟩ := nonedge hG hs
  obtain ⟨v, hv, huv, hwv⟩ := third (s := s) (u := u) (v := w) (by omega)
  refine ⟨triple u v w huv huw hwv.symm, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (G.irrefl hij).elim
    · decide
    · exact (hno hij).elim
    · decide
    · exact (G.irrefl hij).elim
    · decide
    · exact (hno hij.symm).elim
    · decide
    · exact (G.irrefl hij).elim

private theorem singleEdge_outside [Finite V] {C : G.ConnectedComponent}
    (hroom : 3 ≤ C.suppᶜ.ncard)
    (hspread : ∀ D : G.ConnectedComponent, D ≠ C → D.supp.ncard < C.suppᶜ.ncard) :
    ∃ e : Fin 3 ↪ V, (∀ i, e i ∉ C.supp) ∧ G.comap e ≤ together edge single := by
  obtain ⟨f, hf⟩ := choose (s := C.suppᶜ) (show 2 ≤ C.suppᶜ.ncard by omega)
  let D := G.connectedComponentMk (f 0)
  have hd : f 0 ∈ D.supp := rfl
  have hDC : D ≠ C := fun h => (hf 0) (h ▸ hd)
  have hne : ¬ C.suppᶜ ⊆ D.supp := fun h => (not_le_of_gt (hspread D hDC)) (Set.ncard_le_ncard h)
  obtain ⟨v, hv, hvD⟩ : ∃ v, v ∈ C.suppᶜ ∧ v ∉ D.supp := by
    simpa [Set.subset_def] using hne
  have hfv : f 0 ≠ v := fun h => hvD (h ▸ hd)
  obtain ⟨w, hw, hfw, hvw⟩ := third (u := f 0) (v := v) hroom
  have build (a b c : V) (ha : a ∈ C.suppᶜ) (hb : b ∈ C.suppᶜ)
      (hc : c ∈ C.suppᶜ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hna : ¬ G.Adj a c) (hnb : ¬ G.Adj b c) :
      ∃ e : Fin 3 ↪ V, (∀ i, e i ∉ C.supp) ∧ G.comap e ≤ together edge single := by
    refine ⟨triple a b c hab hac hbc, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (G.irrefl hij).elim
      · decide
      · exact (hna hij).elim
      · decide
      · exact (G.irrefl hij).elim
      · exact (hnb hij).elim
      · exact (hna hij.symm).elim
      · exact (hnb hij.symm).elim
      · exact (G.irrefl hij).elim
  by_cases hwD : w ∈ D.supp
  · exact build (f 0) w v (hf 0) hw hv hfw hfv hvw.symm
      (fun h => hvD ((D.mem_supp_congr_adj h).mp hd))
      (fun h => hvD ((D.mem_supp_congr_adj h).mp hwD))
  · exact build v w (f 0) hv hw (hf 0) hvw hfv.symm hfw.symm
      (fun h => hvD ((D.mem_supp_congr_adj h).mpr hd))
      (fun h => hwD ((D.mem_supp_congr_adj h).mpr hd))

private theorem no_big_with_spread {p : Pattern} [Finite V] (hG : RestrictedExact p G)
    (C : G.ConnectedComponent) (hc : 6 ≤ C.supp.ncard) (hroom : 3 ≤ C.suppᶜ.ncard)
    (hspread : ∀ D : G.ConnectedComponent, D ≠ C → D.supp.ncard < C.suppᶜ.ncard) : False := by
  obtain ⟨e, he, hpath⟩ := subpath hG hc
  obtain ⟨f, hf, hedge⟩ := singleEdge_outside hroom hspread
  let hsep := separate_component (C := C) he hf
  exact reject hG (join hsep) (join_le hsep hpath hedge) (pathEdge_fits p)

private theorem no_spider16 (G : SimpleGraph (Fin 16)) (hG : RestrictedExact .spider G) : False := by
  have cap (C : G.ConnectedComponent) : C.supp.ncard < 8 :=
    component_bound hG (by decide) (fun H hc he => SpiderCertificate.result ⟨H, hc, he⟩) C
  by_cases small : ∀ C : G.ConnectedComponent, C.supp.ncard ≤ 5
  · exact no_small_components hG small
  · push Not at small
    obtain ⟨C, hC⟩ := small
    have hc := cap C
    have hn : C.suppᶜ.ncard = 16 - C.supp.ncard := by rw [Set.ncard_compl, Nat.card_fin]
    exact no_big_with_spread hG C hC (by omega) (fun D _ => by have := cap D; omega)

private theorem twoPaths_fits : Fits .doubleStar (together (pathGraph 3) (pathGraph 3)) :=
  fits_of_labels ![1,4,0,2,3,5] (by decide) (by decide) (by decide)

private def claw : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private instance : DecidableRel claw.Adj := fun i j => by
  change Decidable (i ≠ j ∧ (i = 0 ∨ j = 0))
  infer_instance

private theorem clawEdge_fits : Fits .broom (together claw edge) :=
  fits_of_labels ![0,1,2,3,4,5] (by decide) (by decide) (by decide)

private theorem no_doubleStar16 (G : SimpleGraph (Fin 16))
    (hG : RestrictedExact .doubleStar G) : False := by
  have cap (C : G.ConnectedComponent) : C.supp.ncard < 11 :=
    component_bound hG (by decide) (fun H hc he => DoubleStarCertificate.result ⟨H, hc, he⟩) C
  by_cases small : ∀ C : G.ConnectedComponent, C.supp.ncard ≤ 5
  · exact no_small_components hG small
  · push Not at small
    obtain ⟨C, hC⟩ := small
    have hc := cap C
    have hn : C.suppᶜ.ncard = 16 - C.supp.ncard := by rw [Set.ncard_compl, Nat.card_fin]
    by_cases spread : ∀ D : G.ConnectedComponent, D ≠ C → D.supp.ncard < C.suppᶜ.ncard
    · exact no_big_with_spread hG C hC (by omega) spread
    · push Not at spread
      obtain ⟨D, hDC, hD⟩ := spread
      obtain ⟨e, he, hpe⟩ := subpath hG hC
      obtain ⟨f, hf, hpf⟩ := subpath hG (show 6 ≤ D.supp.ncard by omega)
      have hsep := separate_component (C := C) he (f := f) (fun i hi =>
        hDC (((D.mem_supp_iff _).mp (hf i)).symm.trans ((C.mem_supp_iff _).mp hi)))
      exact reject hG (join hsep) (join_le hsep hpe hpf) twoPaths_fits

private theorem subclaw {G : SimpleGraph (Fin 16)}
    (hG : RestrictedExact .broom G) (C : G.ConnectedComponent) (hc : 7 ≤ C.supp.ncard) :
    ∃ e : Fin 4 ↪ Fin 16, (∀ i, e i ∈ C.supp) ∧ G.comap e ≤ claw := by
  obtain ⟨e, he, hconn⟩ := connected_subgraph C (by decide) hc
  obtain ⟨a, b, c, hab, hac, hbc, hnab, hnac, hnbc⟩ :=
    BroomInitial.independent7 _ hconn (fun f => hG (f.trans e))
  let leaves := (triple a b c hab hac hbc).trans e
  have hleaves : ∀ i, leaves i ∈ C.supp := fun i => he _
  have hcard : (Set.range leaves).ncard = 3 := by
    rw [Set.ncard_range_of_injective leaves.injective, Nat.card_fin]
  have hr := Set.ncard_le_ncard_sdiff_add_ncard C.supp (Set.range leaves)
  obtain ⟨root, hroot⟩ := choose (s := C.supp \ Set.range leaves) (k := 1) (by omega)
  let f : Fin 4 ↪ Fin 16 :=
    finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim root leaves,
      root.injective.sumElim leaves.injective (fun i j h => (hroot i).2 ⟨j, h.symm⟩)⟩
  have hin : ∀ i, f i ∈ C.supp := by
    intro i
    change Sum.elim root leaves ((finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm i) ∈ C.supp
    cases (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm i with
    | inl j => exact (hroot j).1
    | inr j => exact hleaves j
  refine ⟨f, hin, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (G.irrefl hij).elim
    | exact (hnab hij).elim
    | exact (hnac hij).elim
    | exact (hnbc hij).elim
    | exact (hnab hij.symm).elim
    | exact (hnac hij.symm).elim
    | exact (hnbc hij.symm).elim
    | decide

private theorem no_broom16 (G : SimpleGraph (Fin 16)) (hG : RestrictedExact .broom G) : False := by
  by_cases large : ∃ C : G.ConnectedComponent, 7 ≤ C.supp.ncard
  · obtain ⟨C, hC⟩ := large
    have hc := component_bound hG (by decide) (fun H hc he => BroomCertificate.result ⟨H, hc, he⟩) C
    have hn : C.suppᶜ.ncard = 16 - C.supp.ncard := by rw [Set.ncard_compl, Nat.card_fin]
    obtain ⟨e, he, hclaw⟩ := subclaw hG C hC
    obtain ⟨f, hf⟩ := choose (s := C.suppᶜ) (k := 2) (by omega)
    have hsep := separate_component (C := C) he hf
    exact reject hG (join hsep) (join_le hsep hclaw le_top) clawEdge_fits
  · push Not at large
    by_cases small : ∀ C : G.ConnectedComponent, C.supp.ncard ≤ 5
    · exact no_small_components hG small
    · push Not at small
      obtain ⟨C, hC⟩ := small
      have hc := large C
      have hn : C.suppᶜ.ncard = 16 - C.supp.ncard := by rw [Set.ncard_compl, Nat.card_fin]
      exact no_big_with_spread hG C hC (by omega) (fun D _ => by have := large D; omega)

/-- Some pattern has an exact host of order sixteen. -/
def claim : Prop := ∃ (p : Pattern) (G : SimpleGraph (Fin 16)), Exact p.graph G

/-- No graph of order sixteen is exact for any of the three patterns. -/
theorem result : ¬ claim := by
  rintro ⟨p, G, hG⟩
  have hr := restricted_of_exact hG
  cases p
  · exact no_broom16 G hr
  · exact no_doubleStar16 G hr
  · exact no_spider16 G hr

/-- Each pattern has an exact host on fifteen vertices, and all of its finite exact
hosts have order at most fifteen. -/
theorem exact_threshold (p : Pattern) :
    (∃ G : SimpleGraph (Fin 15), Exact p.graph G) ∧
      ∀ (n : Nat) (G : SimpleGraph (Fin n)), Exact p.graph G → n ≤ 15 := by
  refine ⟨⟨host, exact_host p⟩, ?_⟩
  intro n G h
  by_contra! hn
  let e : Fin 16 ↪ Fin n := Fin.castLEEmb (by omega)
  exact result ⟨p, G.comap e, by
    refine ⟨by decide, fun f => ?_⟩
    exact h.2 (f.trans e)⟩

end D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold
