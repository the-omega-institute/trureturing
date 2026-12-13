/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Copy]
   utility: none
   digest: Exact ordinary and target Ramsey numbers for six-edge matching targets. -/

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fin.VecNotation
import D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure

/-! Ramsey chains as in Yoshida, *Target Ramsey Numbers*, Definition 1.1
(https://arxiv.org/html/2612.02508v2#S1). -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey

open SimpleGraph Set

variable {U V W : Type*}

/-- A graph on the host vertex set specifies the red edges. Its complement specifies blue. -/
def colorGraph (R : SimpleGraph V) (red : Bool) : SimpleGraph V :=
  if red then R else Rᶜ

/-- The links are subgraphs of the host. Containment is by an injective graph homomorphism
between the abstract link graphs. Only the host edge sets are required to be disjoint. -/
def HasRamseyChain (R : SimpleGraph V) (G : SimpleGraph U) : Prop :=
  ∃ (m : ℕ) (links : Fin (m + 1) → (⊤ : SimpleGraph V).Subgraph),
    m + 1 = G.edgeSet.ncard ∧
    (∀ i, (links i).edgeSet.ncard = i.val + 1) ∧
    (∀ i, ∃ b, (links i).spanningCoe ≤ colorGraph R b) ∧
    (∀ i j, i ≠ j → Disjoint (links i).edgeSet (links j).edgeSet) ∧
    (∀ i j, i.val + 1 = j.val → (links i).coe ⊑ (links j).coe) ∧
    Nonempty ((links (Fin.last m)).coe ≃g G)

/-- Every red–blue coloring of the complete graph of order `n` has a monochromatic copy. -/
def OrdinaryForces (G : SimpleGraph U) (n : ℕ) : Prop :=
  ∀ R : SimpleGraph (Fin n), ∃ b, G ⊑ colorGraph R b

/-- Every red–blue coloring of the complete graph of order `n` has a target chain. -/
def TargetForces (G : SimpleGraph U) (n : ℕ) : Prop :=
  ∀ R : SimpleGraph (Fin n), HasRamseyChain R G

/-- A forcing chain gives an ordinary monochromatic copy through its terminal link. -/
theorem TargetForces.ordinary {G : SimpleGraph U} {n : ℕ}
    (h : TargetForces G n) : OrdinaryForces G n := by
  intro R
  obtain ⟨m, links, _, _, hmono, _, _, ⟨e⟩⟩ := h R
  obtain ⟨b, hb⟩ := hmono (Fin.last m)
  exact ⟨b, ⟨(Copy.ofLE _ _ hb).comp
    ((links (Fin.last m)).coeEmbeddingSpanningCoe.toCopy.comp e.symm.toCopy)⟩⟩

private theorem colorGraph_comap (R : SimpleGraph V) (f : W ↪ V) (b : Bool) :
    (colorGraph R b).comap f = colorGraph (R.comap f) b := by
  cases b with
  | false =>
    ext x y
    change (_ ≠ _ ∧ ¬R.Adj (f x) (f y)) ↔ (x ≠ y ∧ ¬R.Adj (f x) (f y))
    exact and_congr_left' f.injective.ne_iff
  | true => rfl

private theorem ordinary_mono {G : SimpleGraph U} {n p : ℕ} (hn : n ≤ p)
    (h : OrdinaryForces G n) : OrdinaryForces G p := by
  intro R
  let f : Fin n ↪ Fin p := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
  obtain ⟨b, hb⟩ := h (R.comap f)
  rw [← colorGraph_comap] at hb
  exact ⟨b, hb.trans ⟨(Embedding.comap f (colorGraph R b)).toCopy⟩⟩

/-- The union of `k` mutually vertex-disjoint edges. -/
def matchingGraph (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

private theorem matching_adj (k : ℕ) (i : Fin k) :
    (matchingGraph k).Adj (i, false) (i, true) := ⟨rfl, Bool.false_ne_true⟩

private theorem matching_neighbors (k : ℕ) (x : Fin k × Bool) :
    (matchingGraph k).neighborSet x = {(x.1, !x.2)} := by
  rcases x with ⟨i, b⟩
  ext y
  rcases y with ⟨j, c⟩
  cases b <;> cases c <;> simp [matchingGraph, eq_comm]

private theorem matching_edgeCount (k : ℕ) : (matchingGraph k).edgeSet.ncard = k := by
  have hm : (⊤ : (matchingGraph k).Subgraph).IsMatching := by
    intro x _
    have h := matching_neighbors k x
    refine ⟨(x.1, !x.2), ?_, ?_⟩
    · exact (Set.ext_iff.mp h _).mpr rfl
    · intro y hy
      exact (Set.ext_iff.mp h y).mp hy
  have hc := WellHuedTutteExposure.matching_verts_ncard hm
  rw [Subgraph.verts_top, Subgraph.edgeSet_top, Set.ncard_univ, Nat.card_prod] at hc
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool] at hc
  omega

private def copyOfPairs {G : SimpleGraph V} {k : ℕ} (f : Fin k × Bool ↪ V)
    (hf : ∀ i, G.Adj (f (i, false)) (f (i, true))) : Copy (matchingGraph k) G where
  toHom := ⟨f, by
    rintro ⟨i, b⟩ ⟨j, c⟩ ⟨hij, hbc⟩
    dsimp at hij hbc
    subst j
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact hf i
    · exact (hf i).symm
    · exact (hbc rfl).elim⟩
  injective' := f.injective

private def matchingPrefix {i j : ℕ} (h : i ≤ j) :
    Copy (matchingGraph i) (matchingGraph j) :=
  copyOfPairs
    { toFun := fun x => (Fin.castLE h x.1, x.2)
      inj' := fun _ _ e => Prod.ext (Fin.castLE_injective h (congrArg Prod.fst e))
        (congrArg (fun z : Fin j × Bool => z.2) e) }
    (fun k => matching_adj j (Fin.castLE h k))

private theorem copy_edgeCount {G : SimpleGraph U} {H : SimpleGraph V} (f : Copy G H) :
    f.toSubgraph.edgeSet.ncard = G.edgeSet.ncard := by
  rw [Subgraph.edgeSet_map, Subgraph.edgeSet_top, Set.ncard_image_of_injective _]
  exact Sym2.map.injective f.injective

private theorem copy_edges_in {G : SimpleGraph U} {H : SimpleGraph V}
    (f : Copy G (⊤ : SimpleGraph V)) (hf : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) :
    f.toSubgraph.spanningCoe ≤ H := by
  rintro _ _ ⟨a, b, hab, rfl, rfl⟩
  exact hf a b hab

private theorem copy_top_degree {G : SimpleGraph U} {H : SimpleGraph V} [Finite V]
    (f : Copy G H) (d : ℕ) (hd : ∀ u, (G.neighborSet u).ncard ≤ d) (v : V) :
    (f.toSubgraph.spanningCoe.neighborSet v).ncard ≤ d := by
  by_cases hv : v ∈ Set.range f
  · obtain ⟨u, rfl⟩ := hv
    have he : f.toSubgraph.spanningCoe.neighborSet (f u) = f '' (G.neighborSet u) := by
      ext w
      change (∃ a b, G.Adj a b ∧ f a = f u ∧ f b = w) ↔ _
      exact ⟨fun ⟨a, b, hab, ha, hb⟩ => ⟨b, f.injective ha ▸ hab, hb⟩,
        fun ⟨b, hb, hw⟩ => ⟨u, b, hb, rfl, hw⟩⟩
    rw [he, Set.ncard_image_of_injective _ (show Function.Injective (fun x => f x) from f.injective)]
    exact hd u
  · have he : f.toSubgraph.spanningCoe.neighborSet v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨a, _, _, ha, _⟩
      exact hv ⟨a, ha⟩
    simp [he]

private def availableColor (R D : SimpleGraph V) (b : Bool) : SimpleGraph V :=
  colorGraph R b \ D

private theorem availableColor_exists {R D : SimpleGraph V} {x y : V}
    (hne : x ≠ y) (hd : ¬D.Adj x y) : ∃ b, (availableColor R D b).Adj x y := by
  by_cases h : R.Adj x y
  · exact ⟨true, h, hd⟩
  · exact ⟨false, ⟨hne, h⟩, hd⟩

private theorem availableColor_disjoint {R D : SimpleGraph V} {x y : V}
    (hr : (availableColor R D true).Adj x y)
    (hb : (availableColor R D false).Adj x y) : False :=
  hb.1.2 hr.1

private def wedge (R D : SimpleGraph V) (s : Set V) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s,
    (availableColor R D true).Adj x y ∧ (availableColor R D false).Adj x z

private theorem uniform_of_no_wedge [Finite V] (R D : SimpleGraph V) {s : Set V} {d : ℕ}
    (hD : ∀ v, (D.neighborSet v).ncard ≤ d) (hs : 2 * d < s.ncard)
    (hw : ¬wedge R D s) :
    ∃ b, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬D.Adj x y → (availableColor R D b).Adj x y := by
  classical
  by_cases hr : ∃ x ∈ s, ∃ y ∈ s, (availableColor R D true).Adj x y
  · obtain ⟨a, ha, b, hb, hab⟩ := hr
    refine ⟨true, fun x hx y hy hxy hDxy => ?_⟩
    obtain ⟨c, hc⟩ := availableColor_exists (R := R) hxy hDxy
    cases c with
    | true => exact hc
    | false =>
      exfalso
      have hax : a ≠ x := by
        rintro rfl
        exact hw ⟨a, ha, b, hb, y, hy, hab, hc⟩
      have hdax : D.Adj a x := by
        by_contra hn
        obtain ⟨e, he⟩ := availableColor_exists (R := R) hax hn
        cases e with
        | true => exact hw ⟨x, hx, a, ha, y, hy, he.symm, hc⟩
        | false => exact hw ⟨a, ha, b, hb, x, hx, hab, he⟩
      let t := D.neighborSet a ∪ D.neighborSet x
      have ht : t.ncard ≤ 2 * d := (Set.ncard_union_le _ _).trans (by have := hD a; have := hD x; omega)
      have hst : ¬s ⊆ t := fun h => (hs.not_ge ((Set.ncard_le_ncard h).trans ht))
      obtain ⟨z, hz, hzt⟩ := Set.not_subset.mp hst
      have haz : ¬D.Adj a z := fun h => hzt (Or.inl h)
      have hxz : ¬D.Adj x z := fun h => hzt (Or.inr h)
      have hneaz : a ≠ z := by rintro rfl; exact hxz hdax.symm
      obtain ⟨e, he⟩ := availableColor_exists (R := R) hneaz haz
      have hnexz : x ≠ z := by rintro rfl; exact haz hdax
      obtain ⟨f, hf⟩ := availableColor_exists (R := R) hnexz hxz
      cases e with
      | false => exact hw ⟨a, ha, b, hb, z, hz, hab, he⟩
      | true =>
        cases f with
        | false => exact hw ⟨z, hz, a, ha, x, hx, he.symm, hf.symm⟩
        | true => exact hw ⟨x, hx, z, hz, y, hy, hf, hc⟩
  · refine ⟨false, fun x hx y hy hn hd => ?_⟩
    obtain ⟨b, hb⟩ := availableColor_exists (R := R) hn hd
    cases b with
    | false => exact hb
    | true => exact (hr ⟨x, hx, y, hy, hb⟩).elim

private theorem available_edge_of_degree [Finite V] {D : SimpleGraph V} {s : Set V} {d : ℕ}
    (hd : ∀ x, (D.neighborSet x).ncard ≤ d) (hs : d + 2 ≤ s.ncard) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬D.Adj x y := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : s.ncard ≠ 0)
  by_contra h
  have hh : s \ {x} ⊆ D.neighborSet x := by
    rintro y ⟨hy, hyx⟩
    by_contra hn
    exact h ⟨x, hx, y, hy, Ne.symm hyx, hn⟩
  have hle := (Set.ncard_le_ncard hh).trans (hd x)
  rw [Set.ncard_sdiff_singleton_of_mem hx] at hle
  omega

private def prependPair {k : ℕ} (f : Fin k × Bool ↪ V) {x y : V} (hxy : x ≠ y)
    (hx : ∀ i, f i ≠ x) (hy : ∀ i, f i ≠ y) : Fin (k + 1) × Bool ↪ V where
  toFun z := Fin.cases (cond z.2 y x) (fun i => f (i, z.2)) z.1
  inj' := by
    rintro ⟨i, b⟩ ⟨j, c⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · cases b <;> cases c <;> simp [hxy, hxy.symm]
    · cases b
      · exact fun h => (hx _ h.symm).elim
      · exact fun h => (hy _ h.symm).elim
    · cases c <;> simp [hx, hy]
    · intro h
      have e := f.injective h
      exact Prod.ext (congrArg Fin.succ (congrArg Prod.fst e)) (congrArg (fun z : Fin k × Bool => z.2) e)

private theorem prependMatching {G : SimpleGraph V} {s t : Set V} {k : ℕ}
    (f : Copy (matchingGraph k) G) (hf : ∀ i, f i ∈ s \ t)
    {x y : V} (hxy : G.Adj x y) (hx : x ∈ s) (hy : y ∈ s) (hxt : x ∈ t) (hyt : y ∈ t) :
    ∃ g : Copy (matchingGraph (k + 1)) G, ∀ i, g i ∈ s := by
  let g := prependPair f.toEmbedding hxy.ne (fun i h => (hf i).2 (h ▸ hxt))
    (fun i h => (hf i).2 (h ▸ hyt))
  refine ⟨copyOfPairs g (fun i => ?_), ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact hxy
    · exact f.toHom.map_adj (matching_adj k j)
  · rintro ⟨i, b⟩
    refine Fin.cases ?_ (fun j => (hf (j, b)).1) i
    cases b
    · exact hx
    · exact hy

private def emptyMatching (H : SimpleGraph V) : Copy (matchingGraph 0) H :=
  copyOfPairs ⟨fun i => i.1.elim0, fun i => i.1.elim0⟩ (fun i => i.elim0)

private theorem matching_of_uniform [Finite V] {D H : SimpleGraph V} {s : Set V} {b : ℕ}
    (hEdge : ∀ t ⊆ s, b ≤ t.ncard → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬D.Adj x y)
    (hMono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬D.Adj x y → H.Adj x y) :
    ∀ k : ℕ, (k = 0 ∨ 2 * (k - 1) + b ≤ s.ncard) →
      ∃ f : Copy (matchingGraph k) H, ∀ i, f i ∈ s := by
  intro k
  induction k generalizing s with
  | zero =>
    intro _
    exact ⟨emptyMatching H, fun i => i.1.elim0⟩
  | succ k ih =>
    intro hcard
    have hcard := hcard.resolve_left (Nat.succ_ne_zero _)
    obtain ⟨x, hx, y, hy, hxy, hd⟩ := hEdge s Subset.rfl (by omega)
    let t : Set V := {x, y}
    have ht : t ⊆ s := by simp [t, hx, hy, Set.insert_subset_iff]
    have hn := Set.ncard_sdiff_add_ncard_of_subset ht
    have htcard : t.ncard = 2 := Set.ncard_pair hxy
    obtain ⟨f, hf⟩ := ih (s := s \ t) (fun u hu => hEdge u (hu.trans Set.sdiff_subset))
      (fun a ha c hc => hMono a ha.1 c hc.1)
      (by by_cases hz : k = 0 <;> omega)
    exact prependMatching f hf (hMono x hx y hy hxy hd) hx hy (by simp [t]) (by simp [t])

private theorem triple_ncard {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Set V).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]

private theorem matching_of_available [Finite V] (R D : SimpleGraph V) {s : Set V} {b d : ℕ}
    (hD : ∀ v, (D.neighborSet v).ncard ≤ d)
    (hEdge : ∀ t ⊆ s, b ≤ t.ncard → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬D.Adj x y)
    (hdb : 2 * d < b + 3) :
    ∀ k : ℕ, (k = 0 ∨ 3 * (k - 1) + b ≤ s.ncard) →
      ∃ c, ∃ f : Copy (matchingGraph k) (availableColor R D c), ∀ i, f i ∈ s := by
  intro k
  induction k generalizing s with
  | zero =>
    exact fun _ => ⟨true, emptyMatching _, fun i => i.1.elim0⟩
  | succ k ih =>
    intro hcard
    have hcard := hcard.resolve_left (Nat.succ_ne_zero _)
    by_cases hk : k = 0
    · obtain ⟨x, hx, y, hy, hxy, hDxy⟩ := hEdge s Subset.rfl (by omega)
      obtain ⟨c, hc⟩ := availableColor_exists (R := R) hxy hDxy
      subst k
      exact ⟨c, prependMatching (t := Set.univ) (emptyMatching _)
        (fun i => i.1.elim0) hc hx hy (Set.mem_univ _) (Set.mem_univ _)⟩
    by_cases hw : wedge R D s
    · obtain ⟨x, hx, y, hy, z, hz, hxy, hxz⟩ := hw
      have hyz : y ≠ z := by rintro rfl; exact availableColor_disjoint hxy hxz
      let t : Set V := {x, y, z}
      have ht : t ⊆ s := by simp [t, hx, hy, hz, Set.insert_subset_iff]
      have hn := Set.ncard_sdiff_add_ncard_of_subset ht
      have htcard : t.ncard = 3 := triple_ncard hxy.ne hxz.ne hyz
      obtain ⟨c, f, hf⟩ := ih (s := s \ t) (fun u hu => hEdge u (hu.trans Set.sdiff_subset))
        (Or.inr (by omega))
      cases c
      · exact ⟨false, prependMatching f hf hxz hx hz (by simp [t]) (by simp [t])⟩
      · exact ⟨true, prependMatching f hf hxy hx hy (by simp [t]) (by simp [t])⟩
    · obtain ⟨c, hc⟩ := uniform_of_no_wedge R D hD (by omega) hw
      exact ⟨c, matching_of_uniform hEdge hc (k + 1) (Or.inr (by omega))⟩

private def MatchingLinks (R D : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : (i : Fin k) → Copy (matchingGraph (i.val + 1)) (⊤ : SimpleGraph V),
    (∀ i, ∃ b, (f i).toSubgraph.spanningCoe ≤ availableColor R D b) ∧
    ∀ i j, i ≠ j → Disjoint (f i).toSubgraph.edgeSet (f j).toSubgraph.edgeSet

private theorem disjointEdges_of_available {R D : SimpleGraph V} {M : (⊤ : SimpleGraph V).Subgraph}
    {b : Bool} (h : M.spanningCoe ≤ availableColor R D b) :
    Disjoint M.edgeSet D.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e
  obtain ⟨x, y⟩ := e
  exact fun hm hd => (h hm).2 hd

private theorem available_le_color {R D : SimpleGraph V} {b : Bool} :
    availableColor R D b ≤ colorGraph R b := fun _ _ h => h.1

private theorem available_mono_delete {R D E : SimpleGraph V} {b : Bool} (h : D ≤ E) :
    availableColor R E b ≤ availableColor R D b := fun _ _ hadj => ⟨hadj.1, fun hd => hadj.2 (h hd)⟩

private theorem copy_into_top {R D : SimpleGraph V} {G : SimpleGraph U} {b : Bool}
    (f : Copy G (availableColor R D b)) :
    ∃ g : Copy G (⊤ : SimpleGraph V), g.toSubgraph.spanningCoe ≤ availableColor R D b := by
  refine ⟨(Copy.ofLE _ _ le_top).comp f, ?_⟩
  exact copy_edges_in _ (fun _ _ => f.toHom.map_adj)

private theorem matchingLinks_push {R D : SimpleGraph V} {k : ℕ}
    (f : Copy (matchingGraph (k + 1)) (⊤ : SimpleGraph V))
    (hf : ∃ b, f.toSubgraph.spanningCoe ≤ availableColor R D b)
    (h : MatchingLinks R (D ⊔ f.toSubgraph.spanningCoe) k) : MatchingLinks R D (k + 1) := by
  obtain ⟨g, hg, hdis⟩ := h
  refine ⟨Fin.lastCases f g, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hf
    · obtain ⟨b, hb⟩ := hg j
      exact ⟨b, by
        simpa only [Fin.lastCases_castSucc] using hb.trans (available_mono_delete le_sup_left)⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun h => (h rfl).elim
    · intro _
      obtain ⟨b, hb⟩ := hg j
      have h := disjointEdges_of_available (hb.trans (available_mono_delete le_sup_right))
      simpa [Subgraph.edgeSet_spanningCoe] using h.symm
    · intro _
      obtain ⟨b, hb⟩ := hg i
      have h := disjointEdges_of_available (hb.trans (available_mono_delete le_sup_right))
      simpa [Subgraph.edgeSet_spanningCoe] using h
    · intro hn
      simpa using hdis i j (fun e => hn (congrArg Fin.castSucc e))

private theorem matchingLinks_of_degree {n : ℕ} (R : SimpleGraph (Fin n)) (hn : 14 ≤ n)
    {k d : ℕ} (hkd : k + d ≤ 7) (hnk : 3 * k + d ≤ n + 1)
    (D : SimpleGraph (Fin n)) (hD : ∀ v, (D.neighborSet v).ncard ≤ d) :
    MatchingLinks R D k := by
  induction k generalizing d D with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    let b := max (d + 2) (2 * d - 2)
    have hdb : 2 * d < b + 3 := by
      have := le_max_right (d + 2) (2 * d - 2)
      dsimp [b]
      omega
    have hbn : 3 * k + b ≤ n := by
      have h₁ : 3 * k + (d + 2) ≤ n := by omega
      have h₂ : 3 * k + (2 * d - 2) ≤ n := by
        by_cases hd : d ≤ 4 <;> omega
      dsimp [b]
      omega
    have hcard : (Set.univ : Set (Fin n)).ncard = n := by simp
    obtain ⟨c, f, _⟩ := matching_of_available R D (s := Set.univ) (b := b) hD
      (fun t _ ht => available_edge_of_degree hD (le_trans (le_max_left ..) ht))
      hdb (k + 1) (Or.inr (by omega))
    obtain ⟨g, hg⟩ := copy_into_top f
    apply matchingLinks_push g ⟨c, hg⟩
    refine ih (d := d + 1) (by omega) (by omega) _ (fun v => ?_)
    rw [show (D ⊔ g.toSubgraph.spanningCoe).neighborSet v =
      D.neighborSet v ∪ g.toSubgraph.spanningCoe.neighborSet v from rfl]
    apply (Set.ncard_union_le _ _).trans
    apply Nat.add_le_add (hD v)
    exact copy_top_degree g 1 (fun x => by rw [matching_neighbors]; simp) v

private theorem chain_of_matchings_then_target {R : SimpleGraph V} {G : SimpleGraph U} {k : ℕ}
    (f : Copy G (⊤ : SimpleGraph V)) (hcount : G.edgeSet.ncard = k + 1)
    (hmono : ∃ b, f.toSubgraph.spanningCoe ≤ colorGraph R b)
    (hprefix : matchingGraph k ⊑ G) (hm : MatchingLinks R f.toSubgraph.spanningCoe k) :
    HasRamseyChain R G := by
  obtain ⟨g, hg, hdis⟩ := hm
  let links : Fin (k + 1) → (⊤ : SimpleGraph V).Subgraph :=
    Fin.lastCases f.toSubgraph (fun i => (g i).toSubgraph)
  refine ⟨k, links, hcount.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [links, Fin.lastCases_last, Fin.val_last, copy_edgeCount] using hcount
    · simp only [links, Fin.lastCases_castSucc, Fin.val_castSucc, copy_edgeCount, matching_edgeCount]
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [links] using hmono
    · obtain ⟨b, hb⟩ := hg j
      exact ⟨b, by simpa [links] using hb.trans available_le_color⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun h => (h rfl).elim
    · intro _
      obtain ⟨b, hb⟩ := hg j
      simpa [links, Subgraph.edgeSet_spanningCoe] using (disjointEdges_of_available hb).symm
    · intro _
      obtain ⟨b, hb⟩ := hg i
      simpa [links, Subgraph.edgeSet_spanningCoe] using disjointEdges_of_available hb
    · intro h
      simpa [links] using hdis i j (fun e => h (congrArg Fin.castSucc e))
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · intro h
      have h' := j.isLt
      simp only [Fin.val_last, Fin.val_castSucc] at h
      omega
    · intro h
      simp only [Fin.val_castSucc, Fin.val_last] at h
      have hsub : matchingGraph (i.val + 1) ⊑ G := by rwa [h]
      change (links i.castSucc).coe ⊑ (links (Fin.last k)).coe
      have hi : links i.castSucc = (g i).toSubgraph := Fin.lastCases_castSucc ..
      have hj : links (Fin.last k) = f.toSubgraph := Fin.lastCases_last ..
      rw [hi, hj]
      exact (show (g i).toSubgraph.coe ⊑ matchingGraph (i.val + 1) from
        ⟨(g i).isoToSubgraph.symm.toCopy⟩).trans (hsub.trans ⟨f.isoToSubgraph.toCopy⟩)
    · intro h
      simp only [Fin.val_castSucc] at h
      have hsub := matchingPrefix (show i.val + 1 ≤ j.val + 1 by omega)
      change (links i.castSucc).coe ⊑ (links j.castSucc).coe
      have hi : links i.castSucc = (g i).toSubgraph := Fin.lastCases_castSucc ..
      have hj : links j.castSucc = (g j).toSubgraph := Fin.lastCases_castSucc ..
      rw [hi, hj]
      exact ⟨(g j).isoToSubgraph.toCopy.comp (hsub.comp (g i).isoToSubgraph.symm.toCopy)⟩
  · have hj : links (Fin.last k) = f.toSubgraph := Fin.lastCases_last ..
    rw [hj]
    exact ⟨f.isoToSubgraph.symm⟩

private theorem split_lower [Finite U] {G : SimpleGraph U} {n : ℕ}
    (hV : ∀ x, ∃ y, G.Adj x y)
    {k a : ℕ} (hp : matchingGraph k ⊑ G)
    (hred : a < Nat.card U) (hblue : n - a < k) :
    ¬ OrdinaryForces G n := by
  classical
  intro h
  let R : SimpleGraph (Fin n) :=
    SimpleGraph.fromRel (fun x y => x.val < a ∧ y.val < a)
  have hr (x y : Fin n) : R.Adj x y ↔ x ≠ y ∧ x.val < a ∧ y.val < a := by
    rw [SimpleGraph.fromRel_adj]
    tauto
  obtain ⟨b, ⟨f⟩⟩ := h R
  cases b with
  | true =>
    have he (x : U) : (f x).val < a := by
      obtain ⟨y, hxy⟩ := hV x
      exact ((hr _ _).mp (f.toHom.map_adj hxy)).2.1
    let emb : U ↪ Fin a := ⟨fun x => ⟨(f x).val, he x⟩,
      fun x y e => f.injective (Fin.ext (congrArg (fun z : Fin a => z.val) e))⟩
    have hcard := Nat.card_le_card_of_injective emb emb.injective
    simp at hcard
    omega
  | false =>
    obtain ⟨g⟩ := hp
    let c := f.comp g
    have he (i : Fin k) : a ≤ (c (i, false)).val ∨ a ≤ (c (i, true)).val := by
      have h := c.toHom.map_adj (matching_adj k i)
      change Rᶜ.Adj _ _ at h
      have hn := (SimpleGraph.compl_adj _ _ _).mp h
      by_contra hh
      push Not at hh
      exact hn.2 ((hr _ _).mpr ⟨hn.1, hh.1, hh.2⟩)
    let side (i : Fin k) : Bool := if a ≤ (c (i, false)).val then false else true
    have hside (i : Fin k) : a ≤ (c (i, side i)).val := by
      dsimp [side]
      split
      · assumption
      · exact (he i).resolve_left (by assumption)
    let emb : Fin k ↪ Fin (n - a) :=
      ⟨fun i => ⟨(c (i, side i)).val - a, by have := (c (i, side i)).isLt; have := hside i; omega⟩,
        fun i j h => by
          have e := congrArg Fin.val h
          change (c (i, side i)).val - a = (c (j, side j)).val - a at e
          have hi := hside i
          have hj := hside j
          have hv : c (i, side i) = c (j, side j) := Fin.ext (by omega)
          exact congrArg Prod.fst (c.injective hv)⟩
    have hcard := Nat.card_le_card_of_injective emb emb.injective
    simp at hcard
    omega

private theorem exact_of_bounds {G : SimpleGraph U} {n : ℕ}
    (hn : 0 < n) (hupper : TargetForces G n) (hlower : ¬ OrdinaryForces G (n - 1)) :
    IsLeast {t | 0 < t ∧ OrdinaryForces G t} n ∧ IsLeast {t | 0 < t ∧ TargetForces G t} n := by
  have hle (t : ℕ) (ht : OrdinaryForces G t) : n ≤ t := by
    by_contra h
    exact hlower (ordinary_mono (by omega) ht)
  exact ⟨⟨⟨hn, hupper.ordinary⟩, fun _ ht => hle _ ht.2⟩,
    ⟨⟨hn, hupper⟩, fun _ ht => hle _ ht.2.ordinary⟩⟩

/-- The ordinary and target Ramsey numbers of six disjoint edges are both seventeen. -/
theorem sixMatching_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces (matchingGraph 6) n} 17 ∧
    IsLeast {n | 0 < n ∧ TargetForces (matchingGraph 6) n} 17 := by
  apply exact_of_bounds (by decide)
  · intro R
    have hd : ∀ v, ((⊥ : SimpleGraph (Fin 17)).neighborSet v).ncard ≤ 0 := by simp
    obtain ⟨c, f, _⟩ := matching_of_available R ⊥ (s := Set.univ) (b := 2) hd
      (fun _ _ h => available_edge_of_degree hd h) (by decide) 6 (Or.inr (by simp))
    obtain ⟨g, hg⟩ := copy_into_top f
    refine chain_of_matchings_then_target (k := 5) g (matching_edgeCount 6)
      ⟨c, hg.trans available_le_color⟩ ⟨matchingPrefix (by decide)⟩ ?_
    exact matchingLinks_of_degree R (by decide) (d := 1) (by decide) (by decide) _
      (copy_top_degree g 1 (fun x => by rw [matching_neighbors]; simp))
  · refine split_lower (k := 6) (a := 11) ?_ ⟨matchingPrefix le_rfl⟩
      (by simp) (by decide)
    exact fun x => ⟨(x.1, !x.2), rfl, by cases x.2 <;> simp⟩

private theorem vertices_in [Finite V] {s : Set V} {k : ℕ} (h : k ≤ s.ncard) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ s := by
  let e := Finite.equivFinOfCardEq (Nat.card_coe_set_eq (s := s))
  refine ⟨(Fin.castLEEmb h).trans (e.symm.toEmbedding.trans (Function.Embedding.subtype _)),
    fun i => (e.symm (Fin.castLE h i)).property⟩

private def pathCopy {H : SimpleGraph V} {p : ℕ} (f : Fin p ↪ V)
    (hf : ∀ i : Fin p, ∀ hi : i.val + 1 < p, H.Adj (f i) (f ⟨i.val + 1, hi⟩)) :
    Copy (pathGraph p) H where
  toHom := ⟨f, by
    intro i j h
    rcases pathGraph_adj.mp h with h | h
    · exact (Fin.ext h : (⟨i.val + 1, h ▸ j.isLt⟩ : Fin p) = j) ▸ hf i _
    · exact ((Fin.ext h : (⟨j.val + 1, h ▸ i.isLt⟩ : Fin p) = i) ▸ hf j _).symm⟩
  injective' := f.injective

private theorem pathThree_of_edges {H : SimpleGraph V} {s : Set V} {a b c : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hac : a ≠ c) (hab : H.Adj a b) (hbc : H.Adj b c) :
    ∃ f : Copy (pathGraph 3) H, ∀ i, f i ∈ s := by
  let e : Fin 3 ↪ V :=
    ⟨![a, b, c], by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (hab.ne h).elim | exact (hab.ne h.symm).elim |
          exact (hbc.ne h).elim | exact (hbc.ne h.symm).elim |
          exact (hac h).elim | exact (hac h.symm).elim⟩
  refine ⟨pathCopy e (fun i hi => ?_), fun i => ?_⟩
  · fin_cases i
    · exact hab
    · exact hbc
    · exact (by decide : ¬ (2 + 1 < 3)) hi |>.elim
  · fin_cases i
    · exact ha
    · exact hb
    · exact hc

private theorem monoPathThree [Finite V] (R : SimpleGraph V) {s : Set V} (hs : 3 ≤ s.ncard) :
    ∃ b, ∃ f : Copy (pathGraph 3) (colorGraph R b), ∀ i, f i ∈ s := by
  obtain ⟨e, he⟩ := vertices_in hs
  let a := e 0
  let b := e 1
  let c := e 2
  have hab : a ≠ b := fun h => (show (0 : Fin 3) ≠ 1 by decide) (e.injective h)
  have hbc : b ≠ c := fun h => (show (1 : Fin 3) ≠ 2 by decide) (e.injective h)
  have hac : a ≠ c := fun h => (show (0 : Fin 3) ≠ 2 by decide) (e.injective h)
  by_cases h₁ : R.Adj a b <;> by_cases h₂ : R.Adj b c
  · exact ⟨true, pathThree_of_edges (he 0) (he 1) (he 2) hac h₁ h₂⟩
  · by_cases h₃ : R.Adj a c
    · exact ⟨true, pathThree_of_edges (he 1) (he 0) (he 2) hbc h₁.symm h₃⟩
    · exact ⟨false, pathThree_of_edges (H := Rᶜ) (he 0) (he 2) (he 1)
        hab ⟨hac, h₃⟩ (Rᶜ.adj_symm ⟨hbc, h₂⟩)⟩
  · by_cases h₃ : R.Adj a c
    · exact ⟨true, pathThree_of_edges (he 0) (he 2) (he 1) hab h₃ h₂.symm⟩
    · exact ⟨false, pathThree_of_edges (H := Rᶜ) (he 1) (he 0) (he 2)
        hbc (Rᶜ.adj_symm ⟨hab, h₁⟩) ⟨hac, h₃⟩⟩
  · exact ⟨false, pathThree_of_edges (H := Rᶜ) (he 0) (he 1) (he 2)
      hac ⟨hab, h₁⟩ ⟨hbc, h₂⟩⟩

private def emptySumCopy {P : SimpleGraph U} {H : SimpleGraph V} (f : Copy P H) :
    Copy (P ⊕g matchingGraph 0) H where
  toHom := ⟨Sum.elim f (fun i => i.1.elim0), by
    rintro (u | i) (v | j) h
    · exact f.toHom.map_adj (sum_adj_inl.mp h)
    · exact j.1.elim0
    · exact i.1.elim0
    · exact i.1.elim0⟩
  injective' := by
    rintro (u | i) (v | j) h
    · exact congrArg Sum.inl (f.injective h)
    · exact j.1.elim0
    · exact i.1.elim0
    · exact i.1.elim0

private theorem prependSumMatching {P : SimpleGraph U} {H : SimpleGraph V} {s t : Set V} {k : ℕ}
    (f : Copy (P ⊕g matchingGraph k) H) (hf : ∀ i, f i ∈ s \ t)
    {x y : V} (hxy : H.Adj x y) (hx : x ∈ s) (hy : y ∈ s) (hxt : x ∈ t) (hyt : y ∈ t) :
    ∃ g : Copy (P ⊕g matchingGraph (k + 1)) H, ∀ i, g i ∈ s := by
  let fr : Fin k × Bool ↪ V := ⟨fun i => f (.inr i), fun _ _ h => Sum.inr.inj (f.injective h)⟩
  let gr := prependPair fr hxy.ne (fun i h => (hf (.inr i)).2 (h ▸ hxt))
    (fun i h => (hf (.inr i)).2 (h ▸ hyt))
  let g : U ⊕ (Fin (k + 1) × Bool) ↪ V :=
    ⟨Sum.elim (fun i => f (.inl i)) gr, by
      have cross (u : U) (i : Fin (k + 1) × Bool) : f (.inl u) ≠ gr i := by
        rcases i with ⟨j, b⟩
        refine Fin.cases ?_ (fun j => ?_) j
        · cases b
          · exact fun h => (hf (.inl u)).2 (h ▸ hxt)
          · exact fun h => (hf (.inl u)).2 (h ▸ hyt)
        · exact fun h => Sum.inl_ne_inr (f.injective (show f (.inl u) = f (.inr (j, b)) from h))
      rintro (u | i) (v | j) h
      · exact congrArg Sum.inl (Sum.inl.inj (f.injective h))
      · exact (cross u j h).elim
      · exact (cross v i h.symm).elim
      · exact congrArg Sum.inr (gr.injective h)⟩
  have hg (i : Fin (k + 1)) : H.Adj (gr (i, false)) (gr (i, true)) := by
    refine Fin.cases hxy (fun j => ?_) i
    exact f.toHom.map_adj (sum_adj_inr.mpr (matching_adj k j))
  refine ⟨⟨⟨g, ?_⟩, g.injective⟩, ?_⟩
  · rintro (u | i) (v | j) h
    · exact f.toHom.map_adj (sum_adj_inl.mpr (sum_adj_inl.mp h))
    · cases h
    · cases h
    · exact (copyOfPairs gr hg).toHom.map_adj (sum_adj_inr.mp h)
  · rintro (u | ⟨i, b⟩)
    · exact (hf (.inl u)).1
    · refine Fin.cases ?_ (fun j => (hf (.inr (j, b))).1) i
      cases b
      · exact hx
      · exact hy

private theorem monoWithMatching [Finite U] [Finite V] {P : SimpleGraph U} {p : ℕ} (R : SimpleGraph V)
    (hP : ∀ s : Set V, p ≤ s.ncard → ∃ b, ∃ f : Copy P (colorGraph R b), ∀ i, f i ∈ s)
    (hsize : Nat.card U ≤ p) :
    ∀ (k : ℕ) (s : Set V), 3 * k + p ≤ s.ncard →
      ∃ b, ∃ f : Copy (P ⊕g matchingGraph k) (colorGraph R b), ∀ i, f i ∈ s := by
  intro k
  induction k with
  | zero =>
    intro s hs
    obtain ⟨b, f, hf⟩ := hP s (by omega)
    refine ⟨b, emptySumCopy f, ?_⟩
    rintro (u | i)
    · exact hf u
    · exact i.1.elim0
  | succ k ih =>
    intro s hs
    by_cases hw : wedge R ⊥ s
    · obtain ⟨x, hx, y, hy, z, hz, hxy, hxz⟩ := hw
      have hyz : y ≠ z := by rintro rfl; exact availableColor_disjoint hxy hxz
      let t : Set V := {x, y, z}
      have ht : t ⊆ s := by simp [t, hx, hy, hz, Set.insert_subset_iff]
      have hn := Set.ncard_sdiff_add_ncard_of_subset ht
      have htcard : t.ncard = 3 := triple_ncard hxy.ne hxz.ne hyz
      obtain ⟨b, f, hf⟩ := ih (s \ t) (by omega)
      cases b
      · exact ⟨false, prependSumMatching f hf hxz.1 hx hz (by simp [t]) (by simp [t])⟩
      · exact ⟨true, prependSumMatching f hf hxy.1 hx hy (by simp [t]) (by simp [t])⟩
    · obtain ⟨b, hb⟩ := uniform_of_no_wedge R ⊥ (d := 0) (by simp) (by omega) hw
      have hc : Nat.card (U ⊕ (Fin (k + 1) × Bool)) ≤ s.ncard := by
        rw [Nat.card_sum, Nat.card_prod]
        simp only [Nat.card_eq_fintype_card (α := Fin _), Nat.card_eq_fintype_card (α := Bool),
          Fintype.card_fin, Fintype.card_bool]
        omega
      let := Fintype.ofFinite U
      let e := Finite.equivFin (U ⊕ (Fin (k + 1) × Bool))
      obtain ⟨f, hf⟩ := vertices_in hc
      refine ⟨b, ⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩, fun i => hf (e i)⟩
      intro u v huv
      exact (hb _ (hf _) _ (hf _) (fun h => huv.ne (e.injective (f.injective h))) (by simp)).1

/-- A path on three vertices and four disjoint edges, with no edges between components. -/
def pathThreeFourEdges : SimpleGraph (Fin 3 ⊕ (Fin 4 × Bool)) :=
  pathGraph 3 ⊕g matchingGraph 4

private theorem sum_edgeCount [Finite U] [Finite W] (G : SimpleGraph U) (H : SimpleGraph W) :
    (G ⊕g H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  have h : (G ⊕g H).edgeSet =
      Sym2.map Sum.inl '' G.edgeSet ∪ Sym2.map Sum.inr '' H.edgeSet := by
    ext e
    obtain ⟨u, v⟩ := e
    rcases u with (u | u) <;> rcases v with (v | v) <;>
      simp [Sym2.exists, Sym2.eq, SimpleGraph.sum]
    · exact ⟨fun h => ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩,
        by rintro ⟨x, y, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩; exacts [h, h.symm]⟩
    · exact ⟨fun h => ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩,
        by rintro ⟨x, y, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩; exacts [h, h.symm]⟩
  have hd : Disjoint (Sym2.map (Sum.inl : U → U ⊕ W) '' G.edgeSet)
      (Sym2.map (Sum.inr : W → U ⊕ W) '' H.edgeSet) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨a, b⟩, _, rfl⟩ ⟨⟨c, d⟩, _, he⟩
    simp [Sym2.eq] at he
  rw [h, Set.ncard_union_eq hd,
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)]

private theorem path_edgeCount (p : ℕ) : (pathGraph p).edgeSet.ncard = p - 1 := by
  let e : Fin (p - 1) → Sym2 (Fin p) := fun i =>
    s(⟨i.val, by have := i.isLt; omega⟩, ⟨i.val + 1, by have := i.isLt; omega⟩)
  have he : Function.Injective e := by
    intro i j h
    rcases Sym2.rel_iff.mp (Sym2.eq.mp h) with h | h
    · exact Fin.ext (congrArg (fun x : Fin p => x.val) h.1)
    · have h₁ := congrArg Fin.val h.1
      have h₂ := congrArg Fin.val h.2
      change i.val = j.val + 1 at h₁
      change i.val + 1 = j.val at h₂
      omega
  have hs : Set.range e = (pathGraph p).edgeSet := by
    ext uv
    obtain ⟨u, v⟩ := uv
    change (∃ i, e i = s(u, v)) ↔ (pathGraph p).Adj u v
    rw [pathGraph_adj]
    constructor
    · rintro ⟨i, hi⟩
      rcases Sym2.rel_iff.mp (Sym2.eq.mp hi) with h | h
      · have h₁ := congrArg Fin.val h.1
        have h₂ := congrArg Fin.val h.2
        change i.val = u.val at h₁
        change i.val + 1 = v.val at h₂
        exact Or.inl (by omega)
      · have h₁ := congrArg Fin.val h.1
        have h₂ := congrArg Fin.val h.2
        change i.val = v.val at h₁
        change i.val + 1 = u.val at h₂
        exact Or.inr (by omega)
    · intro h
      have hu := u.isLt
      have hv := v.isLt
      rcases h with h | h
      · refine ⟨⟨u.val, by omega⟩, ?_⟩
        apply Sym2.eq.mpr
        apply Sym2.rel_iff.mpr
        exact Or.inl ⟨Fin.ext (by rfl), Fin.ext (by exact h)⟩
      · refine ⟨⟨v.val, by omega⟩, ?_⟩
        apply Sym2.eq.mpr
        apply Sym2.rel_iff.mpr
        exact Or.inr ⟨Fin.ext (by rfl), Fin.ext (by exact h)⟩
  rw [← hs, Set.ncard_range_of_injective he]
  simp

private theorem path_nonisolated {p : ℕ} (hp : 2 ≤ p) (x : Fin p) :
    ∃ y, (pathGraph p).Adj x y := by
  by_cases hx : x.val = 0
  · exact ⟨⟨1, by omega⟩, pathGraph_adj.mpr (Or.inl (by simp [hx]))⟩
  · exact ⟨⟨x.val - 1, by have := x.isLt; omega⟩, pathGraph_adj.mpr (Or.inr (by simp; omega))⟩

private theorem sum_path_nonisolated {p k : ℕ} (hp : 2 ≤ p)
    (x : Fin p ⊕ (Fin k × Bool)) : ∃ y, (pathGraph p ⊕g matchingGraph k).Adj x y := by
  rcases x with x | x
  · obtain ⟨y, hy⟩ := path_nonisolated hp x
    exact ⟨.inl y, sum_adj_inl.mpr hy⟩
  · exact ⟨.inr (x.1, !x.2), sum_adj_inr.mpr ⟨rfl, by cases x.2 <;> simp⟩⟩

private def sumMatchingPrefix {p k : ℕ} (hp : 2 ≤ p) :
    Copy (matchingGraph (k + 1)) (pathGraph p ⊕g matchingGraph k) := by
  let e : Fin 2 ↪ Fin p := Fin.castLEEmb hp
  let f : Fin (k + 1) × Bool ↪ Fin p ⊕ (Fin k × Bool) :=
    ⟨fun x => Fin.cases (.inl (e (cond x.2 1 0))) (fun i => .inr (i, x.2)) x.1, by
      rintro ⟨i, b⟩ ⟨j, c⟩
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · cases b <;> cases c
        · exact fun _ => rfl
        · exact fun h => ((by decide : (0 : Fin 2) ≠ 1) (e.injective (Sum.inl.inj h))).elim
        · exact fun h => ((by decide : (1 : Fin 2) ≠ 0) (e.injective (Sum.inl.inj h))).elim
        · exact fun _ => rfl
      · exact fun h => (Sum.inl_ne_inr h).elim
      · exact fun h => (Sum.inr_ne_inl h).elim
      · intro h
        have he : (i, b) = (j, c) := Sum.inr.inj h
        exact Prod.ext (congrArg Fin.succ (congrArg Prod.fst he))
          (congrArg (fun x : Fin k × Bool => x.2) he)⟩
  refine copyOfPairs f (fun i => ?_)
  refine Fin.cases ?_ (fun j => sum_adj_inr.mpr (matching_adj k j)) i
  exact sum_adj_inl.mpr (pathGraph_adj.mpr (Or.inl rfl))

private theorem pathThreeFourEdges_degree (u : Fin 3 ⊕ (Fin 4 × Bool)) :
    (pathThreeFourEdges.neighborSet u).ncard ≤ 2 := by
  rcases u with i | x
  · have he : pathThreeFourEdges.neighborSet (.inl i) =
        Sum.inl '' ((pathGraph 3).neighborSet i) := by
      ext x
      cases x <;> simp [pathThreeFourEdges, SimpleGraph.sum]
    rw [he, Set.ncard_image_of_injective _ Sum.inl_injective]
    have le := Set.ncard_le_ncard (show (pathGraph 3).neighborSet i ⊆ (Set.univ : Set (Fin 3)) \ {i}
      from fun _ h => ⟨Set.mem_univ _, ((SimpleGraph.mem_neighborSet _ _ _).mp h).ne.symm⟩)
    rwa [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ i), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at le
  · have he : pathThreeFourEdges.neighborSet (.inr x) =
        Sum.inr '' ((matchingGraph 4).neighborSet x) := by
      ext y
      cases y <;> simp [pathThreeFourEdges, SimpleGraph.sum]
    rw [he, Set.ncard_image_of_injective _ Sum.inr_injective, matching_neighbors]
    simp

private theorem pathThreeFourEdges_noTriangle {u v w : Fin 3 ⊕ (Fin 4 × Bool)}
    (huv : pathThreeFourEdges.Adj u v) (huw : pathThreeFourEdges.Adj u w)
    (hvw : pathThreeFourEdges.Adj v w) : False := by
  rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w <;>
    simp_all [pathThreeFourEdges, SimpleGraph.sum]
  · simp only [pathGraph_adj] at *
    omega
  · have he := (Set.ext_iff.mp (matching_neighbors 4 u) v).mp huv
    have hf := (Set.ext_iff.mp (matching_neighbors 4 u) w).mp huw
    have eq := (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp hf).symm
    exact hvw.ne eq

private theorem triangleFree_image {G : SimpleGraph U} {H : SimpleGraph V} (f : Copy G H)
    (hG : ∀ ⦃a b c⦄, G.Adj a b → G.Adj a c → G.Adj b c → False)
    {x y z : V} (hxy : f.toSubgraph.spanningCoe.Adj x y)
    (hxz : f.toSubgraph.spanningCoe.Adj x z) (hyz : f.toSubgraph.spanningCoe.Adj y z) : False := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
  obtain ⟨a', c, hac, haa, rfl⟩ := hxz
  obtain ⟨b', c', hbc, hbb, hcc⟩ := hyz
  cases f.injective haa
  cases f.injective hbb
  cases f.injective hcc
  exact hG hab hac hbc

private theorem available_edge_of_noTriangle [Finite V] {D : SimpleGraph V} {s : Set V}
    (hD : ∀ ⦃x y z⦄, D.Adj x y → D.Adj x z → D.Adj y z → False) (hs : 3 ≤ s.ncard) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬ D.Adj x y := by
  obtain ⟨f, hf⟩ := vertices_in hs
  by_contra h
  have hadj (i j : Fin 3) (hne : i ≠ j) : D.Adj (f i) (f j) := by
    by_contra hn
    exact h ⟨f i, hf i, f j, hf j, fun e => hne (f.injective e), hn⟩
  exact hD (hadj 0 1 (by decide)) (hadj 0 2 (by decide)) (hadj 1 2 (by decide))

/-- The ordinary and target Ramsey numbers of a three-vertex path and four edges are both fifteen. -/
theorem pathThreeFourEdges_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces pathThreeFourEdges n} 15 ∧
    IsLeast {n | 0 < n ∧ TargetForces pathThreeFourEdges n} 15 := by
  apply exact_of_bounds (by decide)
  · intro R
    obtain ⟨c, f, _⟩ := monoWithMatching (p := 3) R (fun _ => monoPathThree R)
      (by simp) 4 Set.univ (by simp)
    let g := (Copy.ofLE _ _ le_top).comp f
    have hg : g.toSubgraph.spanningCoe ≤ colorGraph R c :=
      copy_edges_in _ (fun _ _ => f.toHom.map_adj)
    have hd := copy_top_degree g 2 pathThreeFourEdges_degree
    obtain ⟨b, m, _⟩ := matching_of_available R g.toSubgraph.spanningCoe (s := Set.univ) (b := 3)
      hd (fun _ _ h => available_edge_of_noTriangle (fun _ _ _ => triangleFree_image g
        (fun _ _ _ => pathThreeFourEdges_noTriangle)) h)
      (by decide) 5 (Or.inr (by simp))
    obtain ⟨m', hm'⟩ := copy_into_top m
    refine chain_of_matchings_then_target (k := 5) g ?_ ⟨c, hg⟩ ⟨sumMatchingPrefix (by decide)⟩ ?_
    · change ((pathGraph 3) ⊕g (matchingGraph 4)).edgeSet.ncard = 6
      rw [sum_edgeCount, path_edgeCount, matching_edgeCount]
    · apply matchingLinks_push m' ⟨b, hm'⟩
      apply matchingLinks_of_degree R (by decide) (d := 3) (by decide) (by decide)
      intro v
      exact (Set.ncard_union_le _ _).trans
        (Nat.add_le_add (hd v) (copy_top_degree m' 1 (fun x => by rw [matching_neighbors]; simp) v))
  · exact split_lower (G := pathThreeFourEdges) (k := 5) (a := 10)
      (sum_path_nonisolated (by decide)) ⟨sumMatchingPrefix (by decide)⟩
      (by simp) (by decide)

private theorem copy_of_matching [Finite V] {H : SimpleGraph V} {M : H.Subgraph}
    (hm : M.IsMatching) {k : ℕ} (hk : k ≤ M.edgeSet.ncard) :
    matchingGraph k ⊑ H := by
  classical
  obtain ⟨e, he⟩ := vertices_in hk
  have ends (i : Fin k) : ∃ x y, M.Adj x y ∧ s(x, y) = e i := by
    have hi := he i
    generalize e i = edge at hi ⊢
    obtain ⟨x, y⟩ := edge
    exact ⟨x, y, hi, rfl⟩
  choose x y hadj hedge using ends
  let f : Fin k × Bool ↪ V := ⟨fun p => cond p.2 (y p.1) (x p.1), by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hmatch {u v p q : V} (ha : M.Adj u v) (hb : M.Adj p q) (hup : u = p) :
        s(u, v) = s(p, q) := by
      subst p
      rw [hm.eq_of_adj_left ha hb]
    have hij : i = j := by
      apply e.injective
      rw [← hedge i, ← hedge j]
      cases b <;> cases c
      · exact hmatch (hadj i) (hadj j) h
      · exact (hmatch (hadj i) (hadj j).symm h).trans Sym2.eq_swap
      · exact Sym2.eq_swap.trans (hmatch (hadj i).symm (hadj j) h)
      · exact Sym2.eq_swap.trans ((hmatch (hadj i).symm (hadj j).symm h).trans Sym2.eq_swap)
    subst j
    cases b <;> cases c
    · rfl
    · exact ((hadj i).ne h).elim
    · exact ((hadj i).ne h.symm).elim
    · rfl⟩
  exact ⟨copyOfPairs f (fun i => (hadj i).adj_sub)⟩

private theorem tight_if_no_matching [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (h : ¬ matchingGraph k ⊑ H) :
    ∃ A : Set V, A.ncard + Fintype.card V + 2 ≤
      (((⊤ : H.Subgraph).deleteVerts A).coe.oddComponents.ncard + 2 * k) := by
  classical
  let := Fintype.ofFinite H.Subgraph
  let S : Finset H.Subgraph := Finset.univ.filter Subgraph.IsMatching
  have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Subgraph.IsMatching]⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S (fun M => M.edgeSet.ncard) hS
  have hm := (Finset.mem_filter.mp hM).2
  have hk : M.edgeSet.ncard < k := Nat.lt_of_not_ge (fun hk => h (copy_of_matching hm hk))
  obtain ⟨A, hA⟩ := WellHuedTutteExposure.exists_tight_odd_components H M hm rfl
    (fun N hN => hmax N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩))
  exact ⟨A, by omega⟩

private abbrev afterDelete (H : SimpleGraph V) (A : Set V) := (⊤ : H.Subgraph).deleteVerts A

private theorem afterDelete_verts (H : SimpleGraph V) (A : Set V) :
    (afterDelete H A).verts = Aᶜ := by
  ext x
  exact and_iff_right (Set.mem_univ x)

private theorem afterDelete_ncard [Fintype V] (H : SimpleGraph V) (A : Set V) :
    Nat.card (afterDelete H A).verts + A.ncard = Fintype.card V := by
  rw [Nat.card_coe_set_eq, afterDelete_verts, add_comm, Set.ncard_add_ncard_compl,
    Nat.card_eq_fintype_card]

private theorem afterDelete_adj {H : SimpleGraph V} {A : Set V} {x y : (afterDelete H A).verts}
    (h : H.Adj x.val y.val) : (afterDelete H A).coe.Adj x y := by
  rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj]
  exact ⟨Set.mem_univ _, x.2.2, Set.mem_univ _, y.2.2, h⟩

private theorem components_count_le [Finite V] (H : SimpleGraph V) (c : H.ConnectedComponent) :
    H.oddComponents.ncard ≤ c.suppᶜ.ncard + 1 := by
  classical
  let f : H.ConnectedComponent → V := fun C => C.nonempty_supp.choose
  have hf (C : H.ConnectedComponent) : H.connectedComponentMk (f C) = C :=
    C.nonempty_supp.choose_spec
  have hinj : Function.Injective f := by
    intro C C' e
    rw [← hf C, e, hf]
  have hcard := Set.ncard_le_ncard_of_injOn f
    (s := H.oddComponents \ {c}) (t := c.suppᶜ)
    (fun C hC hc => hC.2 ((hf C).symm.trans hc)) hinj.injOn
  exact (Set.ncard_le_ncard_sdiff_add_ncard H.oddComponents {c}).trans (by simpa using hcard)

private theorem components_count_le_vertices [Finite V] (H : SimpleGraph V) :
    H.oddComponents.ncard ≤ Nat.card V := by
  classical
  let f : H.oddComponents → V := fun C => C.val.nonempty_supp.choose
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_le_card_of_injective f
  intro C C' he
  apply Subtype.ext
  have h₁ : H.connectedComponentMk (f C) = C.val := C.val.nonempty_supp.choose_spec
  have h₂ : H.connectedComponentMk (f C') = C'.val := C'.val.nonempty_supp.choose_spec
  rw [← h₁, he, h₂]

private theorem components_count_mul [Finite V] (H : SimpleGraph V) {m : ℕ}
    (hsize : ∀ c : H.ConnectedComponent, m ≤ c.supp.ncard) :
    H.oddComponents.ncard * m ≤ Nat.card V := by
  classical
  choose f hf using fun c : H.oddComponents => vertices_in (hsize c.val)
  rw [← Nat.card_coe_set_eq, ← Nat.card_fin (n := m), ← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun p : H.oddComponents × Fin m => f p.1 p.2)
  rintro ⟨c, i⟩ ⟨d, j⟩ e
  change f c i = f d j at e
  have hc : c = d := Subtype.ext (c.val.eq_of_common_vertex (hf c i) (e ▸ hf d j))
  subst d
  exact Prod.ext rfl ((f c).injective e)

private theorem neighbor_delete_card [Finite V] (H : SimpleGraph V) (A : Set V)
    (x : (afterDelete H A).verts) :
    (H.neighborSet x.val).ncard ≤ ((afterDelete H A).coe.neighborSet x).ncard + A.ncard := by
  have h := Set.ncard_le_ncard_sdiff_add_ncard (H.neighborSet x.val) A
  have he : (H.neighborSet x.val) \ A =
      Subtype.val '' ((afterDelete H A).coe.neighborSet x) := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨y, by simpa [afterDelete_verts] using hy.2⟩, afterDelete_adj hy.1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(afterDelete H A).adj_sub hy, by simpa [afterDelete_verts] using y.2⟩
  rwa [he, Set.ncard_image_of_injective _ Subtype.val_injective] at h

private theorem fiveMatching_of_minDegree [Fintype V] (H : SimpleGraph V)
    (hn : 10 ≤ Fintype.card V) (hd : ∀ x, 5 ≤ (H.neighborSet x).ncard) :
    matchingGraph 5 ⊑ H := by
  classical
  by_contra h
  obtain ⟨A, hA⟩ := tight_if_no_matching H h
  let G := (afterDelete H A).coe
  have hnA := afterDelete_ncard H A
  have hq := components_count_le_vertices G
  change A.ncard + Fintype.card V + 2 ≤ G.oddComponents.ncard + 2 * 5 at hA
  have hs : A.ncard ≤ 4 := by omega
  have hsize (c : G.ConnectedComponent) : 6 - A.ncard ≤ c.supp.ncard := by
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hsd : insert x (G.neighborSet x) ⊆ c.supp := by
      intro y hy
      rcases hy with rfl | hy
      · exact hx
      · exact (c.mem_supp_congr_adj (show G.Adj x y from hy)).mp hx
    have hle := Set.ncard_le_ncard hsd
    rw [Set.ncard_insert_of_notMem (by simp)] at hle
    have hh := neighbor_delete_card H A x
    change (H.neighborSet x.val).ncard ≤ (G.neighborSet x).ncard + A.ncard at hh
    have hh' := hd x.val
    omega
  have hmul := components_count_mul G hsize
  have hcases : A.ncard = 0 ∨ A.ncard = 1 ∨ A.ncard = 2 ∨ A.ncard = 3 ∨ A.ncard = 4 := by omega
  rcases hcases with hsa | hsa | hsa | hsa | hsa <;>
    simp only [hsa, Nat.reduceSub] at hmul <;> omega

private theorem matchingAcross [Finite V] (H : SimpleGraph V) {k : ℕ} {s t : Set V}
    (hst : Disjoint s t) (hs : k ≤ s.ncard)
    (h : ∀ x ∈ s, k ≤ (t ∩ H.neighborSet x).ncard) :
    matchingGraph k ⊑ H := by
  obtain ⟨e, he⟩ := vertices_in hs
  have aux : ∀ (j : ℕ) (hj : j ≤ k),
      ∃ f : Fin j ↪ V, (∀ i, f i ∈ t) ∧
        ∀ i : Fin j, H.Adj (e (Fin.castLE hj i)) (f i) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
    | succ j ih =>
      intro hj
      obtain ⟨f, hft, hfa⟩ := ih (Nat.le_of_succ_le hj)
      let x := e (Fin.castLE hj (Fin.last j))
      have hx := h x (he _)
      have hcard : (Set.range f).ncard = j := by rw [Set.ncard_range_of_injective f.injective]; simp
      have hn : ¬ t ∩ H.neighborSet x ⊆ Set.range f := fun hsub => by
        have hle := Set.ncard_le_ncard hsub
        omega
      obtain ⟨y, hy, hyf⟩ := Set.not_subset.mp hn
      let g : Fin (j + 1) ↪ V := ⟨Fin.lastCases y f, by
        intro i l
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) l
        · exact fun _ => rfl
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact fun h => (hyf ⟨l, h.symm⟩).elim
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact fun h => (hyf ⟨i, h⟩).elim
        · simp only [Fin.lastCases_castSucc]
          exact fun h => congrArg Fin.castSucc (f.injective h)⟩
      refine ⟨g, fun i => ?_, fun i => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · change Fin.lastCases y f (Fin.last j) ∈ t
          rw [Fin.lastCases_last]
          exact hy.1
        · change Fin.lastCases y f i.castSucc ∈ t
          rw [Fin.lastCases_castSucc]
          exact hft i
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · change H.Adj x (Fin.lastCases y f (Fin.last j))
          rw [Fin.lastCases_last]
          exact hy.2
        · change H.Adj (e (Fin.castLE (Nat.le_of_succ_le hj) i)) (Fin.lastCases y f i.castSucc)
          rw [Fin.lastCases_castSucc]
          exact hfa i
  obtain ⟨f, hf, hfa⟩ := aux k le_rfl
  let g : Fin k × Bool ↪ V := ⟨fun p => cond p.2 (f p.1) (e p.1), by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases b <;> cases c
    · exact Prod.ext (e.injective h) rfl
    · exact (Set.disjoint_left.mp hst (he i) ((show e i = f j from h) ▸ hf j)).elim
    · exact (Set.disjoint_left.mp hst (he j) ((show f i = e j from h) ▸ hf i)).elim
    · exact Prod.ext (f.injective h) rfl⟩
  exact ⟨copyOfPairs g (fun i => hfa i)⟩

private theorem fiveMatching_after_degree_two (R D : SimpleGraph (Fin 14))
    (hD : ∀ v, (D.neighborSet v).ncard ≤ 2) :
    ∃ b, matchingGraph 5 ⊑ availableColor R D b := by
  classical
  by_cases hr : matchingGraph 5 ⊑ availableColor R D true
  · exact ⟨true, hr⟩
  let H := availableColor R D true
  obtain ⟨A, hA⟩ := tight_if_no_matching H hr
  let S := (afterDelete H A).verts
  let G := (afterDelete H A).coe
  let B := (availableColor R D false).induce S
  have hn : Nat.card S + A.ncard = 14 := by
    have h := afterDelete_ncard H A
    rw [Fintype.card_fin] at h
    exact h
  have hq : G.oddComponents.ncard ≤ Nat.card S := components_count_le_vertices G
  change A.ncard + Fintype.card (Fin 14) + 2 ≤ G.oddComponents.ncard + 2 * 5 at hA
  rw [Fintype.card_fin] at hA
  have hs : A.ncard ≤ 4 := by omega
  have hR (x y : S) (hne : G.connectedComponentMk x ≠ G.connectedComponentMk y)
      (hd : ¬D.Adj x.val y.val) : ¬R.Adj x.val y.val :=
    fun h => hne (ConnectedComponent.connectedComponentMk_eq_of_adj (afterDelete_adj ⟨h, hd⟩))
  have away (x : S) (t : Set S)
      (ht : ∀ y ∈ t, G.connectedComponentMk x ≠ G.connectedComponentMk y) :
      t.ncard ≤ (t ∩ B.neighborSet x).ncard + 2 := by
    let D' := D.induce S
    have he : (D'.neighborSet x).ncard ≤ 2 := by
      have hsub : Subtype.val '' D'.neighborSet x ⊆ D.neighborSet x.val := by
        rintro _ ⟨y, hy, rfl⟩
        exact hy
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hle
      exact hle.trans (hD _)
    have hsub : t \ D'.neighborSet x ⊆ t ∩ B.neighborSet x := by
      rintro y ⟨hy, hd⟩
      have hne : x ≠ y := fun h => ht y hy (congrArg G.connectedComponentMk h)
      exact ⟨hy, ⟨fun h => hne (Subtype.ext h), hR x y (ht y hy) hd⟩, hd⟩
    exact (Set.ncard_le_ncard_sdiff_add_ncard t (D'.neighborSet x)).trans
      (Nat.add_le_add (Set.ncard_le_ncard hsub) he)
  by_cases hbig : ∃ c : G.ConnectedComponent, Nat.card S < c.supp.ncard + 7
  · obtain ⟨c, hc⟩ := hbig
    have hcount := components_count_le G c
    have hpart : c.supp.ncard + c.suppᶜ.ncard = Nat.card S := Set.ncard_add_ncard_compl _
    have hc7 : 7 ≤ c.supp.ncard := by omega
    have ho5 : 5 ≤ c.suppᶜ.ncard := by omega
    have hb := matchingAcross B (show Disjoint c.suppᶜ c.supp from disjoint_compl_left) ho5 (fun x hx => ?_)
    · exact ⟨false, hb.trans ⟨Copy.induce _ _⟩⟩
    · have h := away x c.supp (fun y hy e => hx (by simpa only [ConnectedComponent.mem_supp_iff,
        e] using hy))
      omega
  · have hd (x : S) : 5 ≤ (B.neighborSet x).ncard := by
      let c := G.connectedComponentMk x
      have ht : ∀ y ∈ c.suppᶜ, G.connectedComponentMk x ≠ G.connectedComponentMk y :=
        fun y hy e => hy e.symm
      have ha := away x c.suppᶜ ht
      have he := Set.ncard_le_ncard (Set.inter_subset_right (s := c.suppᶜ) (t := B.neighborSet x))
      have hp : c.supp.ncard + c.suppᶜ.ncard = Nat.card S := Set.ncard_add_ncard_compl _
      have hc : c.supp.ncard + 7 ≤ Nat.card S := Nat.le_of_not_gt (fun h => hbig ⟨c, h⟩)
      omega
    let := Fintype.ofFinite S
    have hb := fiveMatching_of_minDegree B (by rw [← Nat.card_eq_fintype_card]; omega) hd
    exact ⟨false, hb.trans ⟨Copy.induce _ _⟩⟩

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
