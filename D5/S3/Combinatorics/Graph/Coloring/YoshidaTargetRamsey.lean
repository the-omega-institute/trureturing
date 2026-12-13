/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Copy]
   utility: none
   digest: Exact ordinary and target Ramsey numbers for six-edge matching targets. -/

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Sum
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
