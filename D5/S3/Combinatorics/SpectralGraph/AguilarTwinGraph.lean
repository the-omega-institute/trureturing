/- GID: D5/S3/Combinatorics/SpectralGraph/AguilarTwinGraph
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/AguilarTwinGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Connected twin graphs attaining the maximum number of disjoint pairs at every order at least seven. -/

module

public import D5.S3.Combinatorics.SpectralGraph.LaplacianCone
public import D5.S3.Combinatorics.SpectralGraph.OddTwinGraphSpectrum

/-!
# Aguilar's all-orders twin graph conjecture

For every order at least seven there is a connected simple graph with simple
real Laplacian spectrum attaining Aguilar's bound on disjoint twin pairs
(arXiv:1911.06398v1, Section III, Definition III.1 and the following conjecture).
The odd graph doubles an antiregular base. Its cone handles the even order.
-/

@[expose] public section

namespace D5.S3.Combinatorics.SpectralGraph.Aguilar

open Matrix SimpleGraph

variable {V : Type*} [Fintype V]

/-- A family of disjoint twin pairs in the sense of Aguilar, Section III. -/
def TwinPairFamily {W : Type*} (G : SimpleGraph W) (m : ℕ) : Prop :=
  ∃ a b : Fin m → W,
    (∀ i, a i ≠ b i ∧ G.neighborSet (a i) \ {b i} = G.neighborSet (b i) \ {a i}) ∧
    Pairwise (fun i j => Disjoint ({a i, b i} : Set W) {a j, b j})

/-- The connected version of Aguilar's twin graph, at the prescribed order. -/
def FiniteTwinGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact G.Connected ∧ (G.lapMatrix ℝ).charpoly.Splits ∧
    (G.lapMatrix ℝ).charpoly.roots.Nodup ∧ TwinPairFamily G ((n - 1) / 2)

/-- Relabel the supplied graph and twin pairs on the prescribed finite vertex type. -/
private theorem finiteTwinGraph_map
    {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {n : ℕ}
    (hcard : Fintype.card W = n) (hcount : Fintype.card V = (n - 1) / 2)
    (hG : G.Connected) (hSimple : SimpleRealSpectrum (G.lapMatrix ℝ).mulVecLin)
    (a b : V → W) (hne : ∀ i, a i ≠ b i)
    (htwin : ∀ i, G.neighborSet (a i) \ {b i} = G.neighborSet (b i) \ {a i})
    (hdisj : Pairwise (fun i j => Disjoint ({a i, b i} : Set W) {a j, b j})) :
    FiniteTwinGraph (G.map (Fintype.equivFinOfCardEq hcard)) := by
  classical
  let e := Fintype.equivFinOfCardEq hcard
  let f := (Fintype.equivFinOfCardEq hcount).symm
  let G' := G.map e
  let : DecidableRel G'.Adj := fun a b => Classical.propDecidable (G'.Adj a b)
  let iso : G ≃g G' := SimpleGraph.Iso.map e G
  have hMatrix : G'.lapMatrix ℝ = Matrix.reindex e e (G.lapMatrix ℝ) := by
    ext i j
    obtain ⟨v, rfl⟩ := e.surjective i
    obtain ⟨w, rfl⟩ := e.surjective j
    have hAdj : G'.Adj (e v) (e w) ↔ G.Adj v w := iso.map_adj_iff
    have hDeg : G'.degree (e v) = G.degree v := G.degree_map_apply e.toEmbedding v
    by_cases hvw : v = w
    · subst w
      simp [lapMatrix, degMatrix, adjMatrix_apply, hDeg]
    · have he : e v ≠ e w := e.injective.ne hvw
      simp [lapMatrix, degMatrix, adjMatrix_apply, hAdj, Matrix.diagonal_apply_ne, he, hvw]
  obtain ⟨hSplit, hNodup⟩ := split_nodup_charpoly_of_simple_real_spectrum
    (G.isHermitian_lapMatrix ℝ) hSimple
  have hpoly : (G'.lapMatrix ℝ).charpoly = (G.lapMatrix ℝ).charpoly := by
    rw [hMatrix, Matrix.charpoly_reindex]
  change FiniteTwinGraph G'
  refine ⟨iso.connected_iff.mp hG, ?_, ?_, e ∘ a ∘ f, e ∘ b ∘ f, ?_, ?_⟩
  · rw [hpoly]
    exact hSplit
  · rw [hpoly]
    exact hNodup
  · intro i
    refine ⟨e.injective.ne (hne (f i)), ?_⟩
    ext x
    obtain ⟨w, rfl⟩ := e.surjective x
    have ha : G'.Adj (e (a (f i))) (e w) ↔ G.Adj (a (f i)) w := iso.map_adj_iff
    have hb : G'.Adj (e (b (f i))) (e w) ↔ G.Adj (b (f i)) w := iso.map_adj_iff
    simpa only [Function.comp_apply, Set.mem_sdiff, SimpleGraph.mem_neighborSet,
      Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq, ha, hb] using
      (Set.ext_iff.mp (htwin (f i)) w)
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨w, rfl⟩ := e.surjective x
    apply Set.disjoint_left.mp (hdisj (f.injective.ne hij))
    · simpa only [Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
        EmbeddingLike.apply_eq_iff_eq] using hx
    · simpa only [Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
        EmbeddingLike.apply_eq_iff_eq] using hy


private theorem root_has_nonneighbor (k : ℕ) (hk : 1 ≤ k) :
    ∃ s : Fin (k + 2), s ≠ 0 ∧ ¬ (antiregular (k + 2)).Adj 0 s := by
  by_contra! h
  have hu : (antiregular (k + 2)).IsUniversal 0 := fun _ hs => h _ hs.symm
  have hd := ((antiregular (k + 2)).degree_eq_card_sub_one 0).mpr hu
  rw [root_degree, Fintype.card_fin] at hd
  omega

private theorem universal_of_twin {V : Type*} {G : SimpleGraph V} {u v : V}
    (hu : G.IsUniversal u) (ht : G.neighborSet u \ {v} = G.neighborSet v \ {u}) :
    G.IsUniversal v := by
  intro w hvw
  by_cases huw : u = w
  · subst w
    exact (hu hvw.symm).symm
  · have hw : w ∈ G.neighborSet u \ {v} := ⟨hu huw, hvw.symm⟩
    rw [ht] at hw
    exact hw.1

private theorem cone_untwinned_vertex {V W : Type*} [Nontrivial V] (G : SimpleGraph V)
    (hG : Gᶜ.Connected) (e : (Fin 1 ⊕ V) ≃ W) :
    ∃ u : W, ∀ ⦃v : W⦄, u ≠ v →
      ((cone G).map e).neighborSet u \ {v} ≠ ((cone G).map e).neighborSet v \ {u} := by
  let iso := SimpleGraph.Iso.map e (cone G)
  let apex : Fin 1 ⊕ V := Sum.inl 0
  have hApex : ((cone G).map e).IsUniversal (e apex) := by
    intro w hw
    obtain ⟨i | x, rfl⟩ := e.surjective w
    · cases Subsingleton.elim i (0 : Fin 1)
      exact (hw rfl).elim
    · exact iso.map_adj_iff.mpr (cone_adj_inl_inr G 0 x)
  refine ⟨e apex, ?_⟩
  intro v hv hTwin
  have hUniversal := universal_of_twin hApex hTwin
  obtain ⟨i | x, rfl⟩ := e.surjective v
  · cases Subsingleton.elim i (0 : Fin 1)
    exact hv rfl
  · obtain ⟨y, hy⟩ := hG.preconnected.exists_adj_of_nontrivial x
    obtain ⟨hxy, hNotAdj⟩ := (G.compl_adj x y).mp hy
    have hxy' : e (Sum.inr x) ≠ e (Sum.inr y) := e.injective.ne (Sum.inr_injective.ne hxy)
    exact hNotAdj ((cone_adj_inr_inr G x y).mp (iso.map_adj_iff.mp (hUniversal hxy')))

private theorem twinPairFamily_bound {n m : ℕ} {G : SimpleGraph (Fin n)}
    (hf : TwinPairFamily G m)
    (hOddOrUntwinned : Odd n ∨ ∃ u : Fin n, ∀ ⦃v : Fin n⦄, u ≠ v →
      G.neighborSet u \ {v} ≠ G.neighborSet v \ {u}) :
    m ≤ (n - 1) / 2 := by
  obtain ⟨a, b, hTwin, hDisjoint⟩ := hf
  let endpoint (p : Bool × Fin m) := if p.1 then a p.2 else b p.2
  have hMem (p : Bool × Fin m) : endpoint p ∈ ({a p.2, b p.2} : Set (Fin n)) := by
    rcases p with ⟨side, i⟩
    cases side <;> simp [endpoint]
  have hInj : Function.Injective endpoint := by
    rintro ⟨s, i⟩ ⟨t, j⟩ h
    have hIndex : i = j := by
      by_contra hNe
      exact Set.disjoint_left.mp (hDisjoint hNe) (hMem (s, i)) (h ▸ hMem (t, j))
    subst j
    cases s <;> cases t <;> simp_all [endpoint, (hTwin i).1, (hTwin i).1.symm]
  rcases hOddOrUntwinned with ⟨k, hk⟩ | ⟨u, hu⟩
  · have hCard := Fintype.card_le_of_injective endpoint hInj
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hCard
    omega
  · have hNotSurj : ¬ Function.Surjective endpoint := by
      intro hSurj
      obtain ⟨⟨s, i⟩, he⟩ := hSurj u
      cases s
      · change b i = u at he
        rw [← he] at hu
        exact hu (hTwin i).1.symm (hTwin i).2.symm
      · change a i = u at he
        rw [← he] at hu
        exact hu (hTwin i).1 (hTwin i).2
    have hCard := Fintype.card_lt_of_injective_not_surjective endpoint hInj hNotSurj
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hCard
    omega

/-- Assemble the witnesses at both parities from the spectrum of the odd
antiregular construction at each base size `k + 2`, where `k ≥ 1`. -/
private theorem twin_graphs_of_odd_spectrum
    (oddSpectrum : ∀ k : ℕ, 1 ≤ k →
      SimpleRealSpectrum ((oddAntiregularGraph k).lapMatrix ℝ).mulVecLin)
    (n : ℕ) (hn : 7 ≤ n) :
    ∃ G : SimpleGraph (Fin n), FiniteTwinGraph G ∧
      ∀ m : ℕ, TwinPairFamily G m → m ≤ (n - 1) / 2 := by
  classical
  let k := (n - 1) / 2 - 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hn' : n = 2 * (k + 2) + 1 ∨ n = 2 * (k + 2) + 2 := by dsimp [k]; omega
  let H := antiregular (k + 2)
  let G := oddAntiregularGraph k
  have hSimple := oddSpectrum k hk
  rcases hn' with hOdd | hEven
  · have hOrder : Fintype.card (OddVertex (Fin (k + 2))) = n := by
      rw [oddGraph_order, Fintype.card_fin, hOdd]
    have hCount : Fintype.card (Fin (k + 2)) = (n - 1) / 2 := by
      rw [Fintype.card_fin, hOdd]
      omega
    refine ⟨G.map (Fintype.equivFinOfCardEq hOrder), ?_, ?_⟩
    · exact finiteTwinGraph_map hOrder hCount (oddGraph_connected H 0 oddExtra (connected (k + 1)))
        hSimple (copy 0) (copy 1) copy_zero_ne_one
        (oddGraph_twin_neighborhoods H 0 oddExtra) twinPair_disjoint
    · intro m hm
      exact twinPairFamily_bound hm (Or.inl ⟨k + 2, by omega⟩)
  · obtain ⟨s, hs, hNonadj⟩ := root_has_nonneighbor k hk
    have hCompl : Gᶜ.Connected := oddGraph_compl_connected H 0 oddExtra s hs hNonadj
    have hOrder : Fintype.card (Fin 1 ⊕ OddVertex (Fin (k + 2))) = n := by
      rw [evenGraph_order, Fintype.card_fin, hEven]
    have hCount : Fintype.card (Fin (k + 2)) = (n - 1) / 2 := by
      rw [Fintype.card_fin, hEven]
      omega
    let e := Fintype.equivFinOfCardEq hOrder
    refine ⟨(cone G).map e, ?_, ?_⟩
    · refine finiteTwinGraph_map hOrder hCount (cone_connected G)
        (cone_simple_lap_spectrum G hCompl hSimple)
        (fun v => Sum.inr (copy 0 v)) (fun v => Sum.inr (copy 1 v))
        (fun v => Sum.inr_injective.ne (copy_zero_ne_one v))
        (even_twin_neighborhoods H 0 oddExtra) ?_
      intro i j hij
      simpa [twinPair] using even_twinPair_disjoint (V := Fin (k + 2)) hij
    · intro m hm
      exact twinPairFamily_bound hm (Or.inr (cone_untwinned_vertex G hCompl e))

/-- Aguilar's conjecture, with connectivity and an upper bound for every
family of disjoint twin pairs in the witness. -/
theorem aguilar_twin_graph_exists (n : ℕ) (hn : 7 ≤ n) :
    ∃ G : SimpleGraph (Fin n), FiniteTwinGraph G ∧
      ∀ m : ℕ, TwinPairFamily G m → m ≤ (n - 1) / 2 :=
  twin_graphs_of_odd_spectrum (fun k _ => oddAntiregularGraph_eigenspaces_le_one k) n hn

end D5.S3.Combinatorics.SpectralGraph.Aguilar
