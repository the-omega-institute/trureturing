/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: none
   digest: The normalized balanced color-omitting double-star Ramsey numbers converge. -/

module

public import D5.S3.Combinatorics.Graph.BalancedDoubleStars.BlowupLowerBound

/-!
# The balanced double-star Ramsey limit

The host order can exceed the number of vertices in the double star.
For an eligible center edge, disjoint leaf selection depends on the two
available neighbor counts and the size of their union.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars

open Finset SimpleGraph
open scoped Classical

/-- The available leaves for the center `x`, excluding the opposite center `y`. -/
noncomputable def availableLeaves {V : Type} [Fintype V]
    (G : SimpleGraph V) (x y : V) : Finset V :=
  (G.neighborFinset x).erase y

private theorem mem_availableLeaves {V : Type} [Fintype V]
    {G : SimpleGraph V} {x y z : V} :
    z ∈ availableLeaves G x y ↔ z ≠ y ∧ G.Adj x z := by
  simp [availableLeaves]

private theorem availableLeaves_card {V : Type} [Fintype V]
    {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    #(availableLeaves G x y) = G.degree x - 1 :=
  card_erase_of_mem ((G.mem_neighborFinset x y).mpr h)

private theorem exists_disjoint_leaf_sets {V : Type} [DecidableEq V] {A B : Finset V} {a : Nat}
    (hA : a ≤ #A) (hB : a ≤ #B) (hAB : 2 * a ≤ #(A ∪ B)) :
    ∃ X ⊆ A, ∃ Y ⊆ B, #X = a ∧ #Y = a ∧ Disjoint X Y := by
  by_cases h : a ≤ #(A \ B)
  · obtain ⟨X, hX, hXa⟩ := exists_subset_card_eq h
    obtain ⟨Y, hY, hYa⟩ := exists_subset_card_eq hB
    exact ⟨X, hX.trans sdiff_subset, Y, hY, hXa, hYa,
      sdiff_disjoint.mono hX hY⟩
  · obtain ⟨X, hDX, hXA, hXa⟩ :=
      exists_subsuperset_card_eq (sdiff_subset : A \ B ⊆ A) (by omega) hA
    have he : B \ X = (A ∪ B) \ X := by
      ext z
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hz, hn⟩ => ⟨Or.inr hz, hn⟩, fun ⟨hz, hn⟩ =>
        ⟨by
          by_contra hzB
          exact hn (hDX (mem_sdiff.mpr ⟨hz.resolve_right hzB, hzB⟩)), hn⟩⟩
    have hroom : a ≤ #(B \ X) := by
      rw [he, card_sdiff_of_subset (hXA.trans subset_union_left), hXa]
      omega
    obtain ⟨Y, hY, hYa⟩ := exists_subset_card_eq hroom
    exact ⟨X, hXA, Y, hY.trans sdiff_subset, hXa, hYa,
      (sdiff_disjoint.mono_left hY).symm⟩

private theorem map_doubleStar_le {V : Type} {a : Nat} {G : SimpleGraph V}
    {f : DoubleStarVertices a ↪ V}
    (hc : G.Adj (f (.inl false)) (f (.inl true)))
    (hX : ∀ i, G.Adj (f (.inl false)) (f (.inr (.inl i))))
    (hY : ∀ i, G.Adj (f (.inl true)) (f (.inr (.inr i)))) :
    (doubleStar a).map f ≤ G := by
  apply map_le_iff_le_comap.mpr
  intro u v huv
  rcases u with (b | (i | i)) <;> rcases v with (d | (j | j))
  · cases b <;> cases d
    · exact (huv rfl).elim
    · exact hc
    · exact hc.symm
    · exact (huv rfl).elim
  · have hb : b = false := huv
    subst b
    exact hX j
  · have hb : b = true := huv
    subst b
    exact hY j
  · have hd : d = false := huv
    subst d
    exact (hX i).symm
  · exact huv.elim
  · exact huv.elim
  · have hd : d = true := huv
    subst d
    exact (hY i).symm
  · exact huv.elim
  · exact huv.elim

private theorem doubleStar_embedding_at {V : Type} [Fintype V] [DecidableEq V] {a : Nat}
    {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    (hX : a ≤ #(availableLeaves G x y)) (hY : a ≤ #(availableLeaves G y x))
    (hU : 2 * a ≤ #(availableLeaves G x y ∪ availableLeaves G y x)) :
    ∃ f : DoubleStarVertices a ↪ V, (doubleStar a).map f ≤ G := by
  obtain ⟨X, hXA, Y, hYB, hXa, hYa, hXY⟩ := exists_disjoint_leaf_sets hX hY hU
  let eX := (Finset.equivFinOfCardEq hXa).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let eY := (Finset.equivFinOfCardEq hYa).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hx (i) : eX i ≠ y ∧ G.Adj x (eX i) :=
    mem_availableLeaves.mp (hXA ((Finset.equivFinOfCardEq hXa).symm i).property)
  have hy (i) : eY i ≠ x ∧ G.Adj y (eY i) :=
    mem_availableLeaves.mp (hYB ((Finset.equivFinOfCardEq hYa).symm i).property)
  let centers : Bool ↪ V := ⟨fun b => if b then y else x, by
    intro b d h
    cases b <;> cases d <;> simp_all [hxy.ne, hxy.ne.symm]⟩
  let leaves : Fin a ⊕ Fin a ↪ V := ⟨Sum.elim eX eY, eX.injective.sumElim eY.injective
    (fun i j he => by
      have hXi : eX i ∈ X := ((Finset.equivFinOfCardEq hXa).symm i).property
      have hYj : eY j ∈ Y := ((Finset.equivFinOfCardEq hYa).symm j).property
      exact Finset.disjoint_left.mp hXY hXi (he ▸ hYj))⟩
  let f : DoubleStarVertices a ↪ V := ⟨Sum.elim centers leaves,
    centers.injective.sumElim leaves.injective (by
    intro b i h
    rcases i with (i | i) <;> cases b
    · exact (hx i).2.ne h
    · exact (hx i).1 h.symm
    · exact (hy i).1 h.symm
    · exact (hy i).2.ne h)⟩
  exact ⟨f, map_doubleStar_le hxy (fun i => (hx i).2) (fun i => (hy i).2)⟩

private theorem leaf_counts_of_embedding {V : Type} [Fintype V] [DecidableEq V] {a : Nat}
    {G : SimpleGraph V} {f : DoubleStarVertices a ↪ V} (hf : (doubleStar a).map f ≤ G) :
    let x := f (.inl false)
    let y := f (.inl true)
    G.Adj x y ∧ a ≤ #(availableLeaves G x y) ∧ a ≤ #(availableLeaves G y x) ∧
      2 * a ≤ #(availableLeaves G x y ∪ availableLeaves G y x) := by
  dsimp only
  have hom := map_le_iff_le_comap.mp hf
  let L : Fin a ↪ V := ⟨fun i => f (.inr (.inl i)), fun _ _ h => by simpa using f.injective h⟩
  let R : Fin a ↪ V := ⟨fun i => f (.inr (.inr i)), fun _ _ h => by simpa using f.injective h⟩
  let X := univ.map L
  let Y := univ.map R
  have hX : X ⊆ availableLeaves G (f (.inl false)) (f (.inl true)) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    refine mem_availableLeaves.mpr ⟨?_, hom (show (doubleStar a).Adj
      (.inl false) (.inr (.inl i)) from rfl)⟩
    intro h
    have he := f.injective (show f (.inr (.inl i)) = f (.inl true) from h)
    cases he
  have hY : Y ⊆ availableLeaves G (f (.inl true)) (f (.inl false)) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    refine mem_availableLeaves.mpr ⟨?_, hom (show (doubleStar a).Adj
      (.inl true) (.inr (.inr i)) from rfl)⟩
    intro h
    have he := f.injective (show f (.inr (.inr i)) = f (.inl false) from h)
    cases he
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    obtain ⟨j, _, he⟩ := mem_map.mp hw
    have he' := f.injective (show f (.inr (.inr j)) = f (.inr (.inl i)) from he)
    cases he'
  have hXa : #X = a := by simp [X]
  have hYa : #Y = a := by simp [Y]
  have hU := card_le_card (union_subset_union hX hY)
  rw [card_union_of_disjoint hXY, hXa, hYa] at hU
  exact ⟨hom Bool.false_ne_true, hXa.ge.trans (card_le_card hX), hYa.ge.trans (card_le_card hY), by omega⟩

/-- At any host order, two eligible centers support the copy exactly when the
individual leaf counts and the union count meet their respective demands. -/
theorem hasCopy_iff_leaf_counts {a n : Nat} (χ : TopEdgeLabeling (Fin n) (Fin 3)) :
    HasCopy a χ ↔ ∃ (c : Fin 3) (x y : Fin n),
      let G := (χ.labelGraph c)ᶜ
      G.Adj x y ∧ a ≤ #(availableLeaves G x y) ∧ a ≤ #(availableLeaves G y x) ∧
        2 * a ≤ #(availableLeaves G x y ∪ availableLeaves G y x) := by
  constructor
  · rintro ⟨c, f, hf⟩
    exact ⟨c, f (.inl false), f (.inl true), leaf_counts_of_embedding hf⟩
  · rintro ⟨c, x, y, hxy, hX, hY, hU⟩
    obtain ⟨f, hf⟩ := doubleStar_embedding_at hxy hX hY hU
    exact ⟨c, f, hf⟩

end D5.S3.Combinatorics.Graph.BalancedDoubleStars
