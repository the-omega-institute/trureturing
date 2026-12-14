/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: none
   digest: The normalized balanced color-omitting double-star Ramsey numbers converge. -/

module

public import D5.S3.Combinatorics.Graph.BalancedDoubleStars.BlowupLowerBound
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The balanced double-star Ramsey limit

The host order can exceed the number of vertices in the double star.
For an eligible center edge, disjoint leaf selection depends on the two
available neighbor counts and the size of their union.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars

open Finset SimpleGraph

/-- The available leaves for the center `x`, excluding the opposite center `y`. -/
@[expose] def availableLeaves {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (G.neighborFinset x).erase y

private theorem mem_availableLeaves {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} :
    z ∈ availableLeaves G x y ↔ z ≠ y ∧ G.Adj x z := by
  simp [availableLeaves]

private theorem availableLeaves_card {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (h : G.Adj x y) :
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
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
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
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : DoubleStarVertices a ↪ V} (hf : (doubleStar a).map f ≤ G) :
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
  exact ⟨hom Bool.false_ne_true, hXa.ge.trans (card_le_card hX),
    hYa.ge.trans (card_le_card hY), by omega⟩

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

private theorem dense_contains_doubleStar (a : Nat) (k : Nat) :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = k → a * k < #G.edgeFinset →
        ∃ f : DoubleStarVertices a ↪ V, (doubleStar a).map f ≤ G := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ G _ hk he
    classical
    by_cases hlow : ∃ x, G.degree x ≤ a
    · obtain ⟨x, hx⟩ := hlow
      let S : Set V := {x}ᶜ
      have hS : Fintype.card S = k - 1 := by
        change Fintype.card {y : V // ¬ y = x} = k - 1
        simp [hk]
      have hkpos : 0 < k := hk ▸ Fintype.card_pos_iff.mpr ⟨x⟩
      have heS : a * (k - 1) < #(G.induce S).edgeFinset := by
        rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
        have hsplit : a * (k - 1) + a = a * k := by
          rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
        omega
      obtain ⟨f, hf⟩ := ih (k - 1) (by omega) (G.induce S) hS heS
      refine ⟨f.trans (.subtype _), map_le_iff_le_comap.mpr ?_⟩
      intro u v huv
      exact (map_le_iff_le_comap.mp hf) huv
    · have hhigh : ∃ x, 2 * a < G.degree x := by
        by_contra! h
        have hsum : (∑ x, G.degree x) ≤ ∑ _ : V, 2 * a :=
          sum_le_sum (fun x _ => h x)
        rw [G.sum_degrees_eq_twice_card_edges] at hsum
        simp only [sum_const, card_univ, smul_eq_mul, hk] at hsum
        rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc, Nat.mul_comm k a] at hsum
        omega
      obtain ⟨x, hx⟩ := hhigh
      obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega : 0 < G.degree x)
      have hy : a < G.degree y := Nat.lt_of_not_ge (fun h => hlow ⟨y, h⟩)
      have hX := availableLeaves_card hxy
      have hY := availableLeaves_card hxy.symm
      have hU := card_le_card (subset_union_left (s₂ := availableLeaves G y x)
        (s₁ := availableLeaves G x y))
      exact doubleStar_embedding_at hxy (by omega) (by omega) (by omega)

private theorem omit_adj {V : Type} (χ : TopEdgeLabeling V (Fin 3))
    (c : Fin 3) {x y : V} (h : x ≠ y) :
    (χ.labelGraph c)ᶜ.Adj x y ↔ χ.get x y h ≠ c := by
  rw [SimpleGraph.compl_adj, TopEdgeLabeling.labelGraph_adj]
  exact ⟨fun hh hc => hh.2 ⟨h, hc⟩, fun hc => ⟨h, fun ⟨_, he⟩ => hc he⟩⟩

private theorem sum_omitted_degrees {n : Nat} (χ : TopEdgeLabeling (Fin n) (Fin 3))
    (x : Fin n) : (∑ c : Fin 3, ((χ.labelGraph c)ᶜ).degree x) = 2 * (n - 1) := by
  let U := univ.erase x
  have hdegree (c : Fin 3) :
      ((χ.labelGraph c)ᶜ).degree x = ∑ y ∈ U, if (χ.labelGraph c)ᶜ.Adj x y then 1 else 0 := by
    rw [sum_boole, ← card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext y
    simp only [mem_neighborFinset, mem_filter, U, mem_erase, mem_univ, and_true]
    exact ⟨fun h => ⟨h.ne.symm, h⟩, And.right⟩
  simp_rw [hdegree]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ U, 2 := by
      apply sum_congr rfl
      intro y hy
      have h : x ≠ y := (mem_erase.mp hy).1.symm
      simp only [omit_adj χ _ h]
      rw [sum_boole, filter_ne, card_erase_of_mem (mem_univ _)]
      rfl
    _ = 2 * (n - 1) := by simp [U, Nat.mul_comm]

private theorem forcing_at_linear_order (a : Nat) :
    ∀ χ : TopEdgeLabeling (Fin (3 * a + 2)) (Fin 3), HasCopy a χ := by
  intro χ
  let n := 3 * a + 2
  change TopEdgeLabeling (Fin n) (Fin 3) at χ
  have hG : ∃ c : Fin 3, a * n < #((χ.labelGraph c)ᶜ).edgeFinset := by
    by_contra! h
    have hb (c : Fin 3) : (∑ x, ((χ.labelGraph c)ᶜ).degree x) ≤ 2 * (a * n) := by
      rw [sum_degrees_eq_twice_card_edges]
      exact Nat.mul_le_mul_left _ (h c)
    have hs : (∑ (c : Fin 3), ∑ x, ((χ.labelGraph c)ᶜ).degree x) ≤
        ∑ _ : Fin 3, 2 * (a * n) := sum_le_sum (fun c _ => hb c)
    rw [sum_comm] at hs
    simp only [sum_omitted_degrees, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
    have hn : 0 < n := by dsimp [n]; omega
    have hineq : n * (2 * (n - 1)) ≤ n * (3 * (2 * a)) := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hs
    have hcancel := Nat.le_of_mul_le_mul_left hineq hn
    dsimp [n] at hcancel
    omega
  obtain ⟨c, hc⟩ := hG
  obtain ⟨f, hf⟩ := dense_contains_doubleStar a n (χ.labelGraph c)ᶜ (Fintype.card_fin n) hc
  exact ⟨c, f, hf⟩

open scoped Classical in
/-- The least complete host order forcing a balanced copy omitting a color. -/
noncomputable def ramsey (a : Nat) : Nat :=
  Nat.find (p := fun n => ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), HasCopy a χ)
    ⟨3 * a + 2, forcing_at_linear_order a⟩

private theorem ramsey_forces (a : Nat) :
    ∀ χ : TopEdgeLabeling (Fin (ramsey a)) (Fin 3), HasCopy a χ := by
  classical
  unfold ramsey
  exact Nat.find_spec (p := fun n => ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), HasCopy a χ) _

private theorem ramsey_le_of_forces {a n : Nat}
    (h : ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), HasCopy a χ) : ramsey a ≤ n := by
  classical
  unfold ramsey
  exact Nat.find_min' (p := fun n => ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), HasCopy a χ) _ h

/-- A linear upper bound obtained by pruning one dense omitted-color graph. -/
theorem ramsey_le_linear (a : Nat) : ramsey a ≤ 3 * a + 2 :=
  ramsey_le_of_forces (forcing_at_linear_order a)

private theorem copy_pullback {a n : Nat} {V : Type}
    {χ : TopEdgeLabeling V (Fin 3)} {g : Fin n ↪ V}
    (h : HasCopy a (χ.pullback g)) :
    ∃ (c : Fin 3) (f : DoubleStarVertices a ↪ V), (doubleStar a).map f ≤ (χ.labelGraph c)ᶜ := by
  obtain ⟨c, f, hf⟩ := h
  refine ⟨c, f.trans g, map_le_iff_le_comap.mpr ?_⟩
  intro u v huv
  have hadj : ((χ.pullback g).labelGraph c)ᶜ.Adj (f u) (f v) :=
    (map_le_iff_le_comap.mp hf) huv
  have hne := hadj.ne
  exact (omit_adj χ c (g.injective.ne hne)).mpr
    ((omit_adj (χ.pullback g) c hne).mp hadj)

private theorem forces_above_ramsey {a n : Nat} (h : ramsey a ≤ n)
    (χ : TopEdgeLabeling (Fin n) (Fin 3)) : HasCopy a χ :=
  copy_pullback (ramsey_forces a (χ.pullback (Fin.castLEEmb h)))

/-- A host order forces the copy in every coloring exactly when it reaches the threshold. -/
theorem ramsey_le_iff_forces {a n : Nat} :
    ramsey a ≤ n ↔ ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), HasCopy a χ :=
  ⟨forces_above_ramsey, ramsey_le_of_forces⟩

private theorem le_ramsey_of_avoiding {a n : Nat}
    {χ : TopEdgeLabeling (Fin n) (Fin 3)} (h : ¬ HasCopy a χ) : n + 1 ≤ ramsey a := by
  by_contra! hn
  exact h (ramsey_le_iff_forces.mp (by omega) χ)

/-- The threshold is at least the number of vertices in the tree. -/
theorem spanning_order_le_ramsey (a : Nat) : 2 * a + 2 ≤ ramsey a := by
  let χ : TopEdgeLabeling (Fin (2 * a + 1)) (Fin 3) := fun _ => 0
  apply le_ramsey_of_avoiding (χ := χ)
  rintro ⟨_, f, _⟩
  have hf := Fintype.card_le_of_embedding f
  simp [DoubleStarVertices] at hf
  omega

private theorem exists_maximum_avoiding (a : Nat) :
    ∃ χ : TopEdgeLabeling (Fin (ramsey a - 1)) (Fin 3), ¬ HasCopy a χ := by
  by_contra! h
  have := ramsey_le_of_forces h
  have := spanning_order_le_ramsey a
  omega

private theorem hasCopy_trim {a b n : Nat} (hab : a ≤ b)
    {χ : TopEdgeLabeling (Fin n) (Fin 3)} (hb : HasCopy b χ) : HasCopy a χ := by
  obtain ⟨c, x, y, hxy, hx, hy, hu⟩ := (hasCopy_iff_leaf_counts χ).mp hb
  exact (hasCopy_iff_leaf_counts χ).mpr
    ⟨c, x, y, hxy, hab.trans hx, hab.trans hy, (Nat.mul_le_mul_left 2 hab).trans hu⟩

/-- Increasing the leaf count cannot decrease the Ramsey threshold. -/
theorem ramsey_mono : Monotone ramsey := by
  intro a b hab
  exact ramsey_le_of_forces (fun χ => hasCopy_trim hab (ramsey_forces b χ))

private noncomputable def lowSet {n : Nat} (a : Nat)
    (χ : TopEdgeLabeling (Fin n) (Fin 3)) (c : Fin 3) : Finset (Fin n) :=
  univ.filter (fun x => ((χ.labelGraph c)ᶜ).degree x ≤ a)

private theorem high_neighbors_low {a n : Nat} {χ : TopEdgeLabeling (Fin n) (Fin 3)}
    (havoid : ¬ HasCopy a χ) {c : Fin 3} {x : Fin n}
    (hx : 2 * a < ((χ.labelGraph c)ᶜ).degree x) :
    ((χ.labelGraph c)ᶜ).neighborFinset x ⊆ lowSet a χ c := by
  intro y hy
  have hxy := (mem_neighborFinset _ _ _).mp hy
  simp only [lowSet, mem_filter, mem_univ, true_and]
  by_contra! hdeg
  have hX := availableLeaves_card hxy
  have hY := availableLeaves_card hxy.symm
  have hU := card_le_card (subset_union_left (s₁ := availableLeaves (χ.labelGraph c)ᶜ x y)
    (s₂ := availableLeaves (χ.labelGraph c)ᶜ y x))
  exact havoid ((hasCopy_iff_leaf_counts χ).mpr
    ⟨c, x, y, hxy, by omega, by omega, by omega⟩)

private theorem low_sets_disjoint {a n : Nat} {χ : TopEdgeLabeling (Fin n) (Fin 3)}
    (hn : 2 * a + 2 ≤ n) {c d : Fin 3} (hcd : c ≠ d) :
    Disjoint (lowSet a χ c) (lowSet a χ d) := by
  apply Finset.disjoint_left.mpr
  intro x hcx hdx
  simp only [lowSet, mem_filter, mem_univ, true_and] at hcx hdx
  rw [degree_compl, Fintype.card_fin] at hcx hdx
  let C := (χ.labelGraph c).neighborFinset x
  let D := (χ.labelGraph d).neighborFinset x
  have hdisj : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro y hc hd
    obtain ⟨hne, hc⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp
      ((mem_neighborFinset _ _ _).mp hc)
    obtain ⟨_, hd⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp
      ((mem_neighborFinset _ _ _).mp hd)
    exact hcd (hc.symm.trans hd)
  have hU : C ∪ D ⊆ univ.erase x := by
    intro y hy
    simp only [mem_union, C, D, mem_neighborFinset] at hy
    exact mem_erase.mpr ⟨hy.elim (fun h => h.ne.symm) (fun h => h.ne.symm), mem_univ _⟩
  have hcard := card_le_card hU
  rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at hcard
  change (χ.labelGraph c).degree x + (χ.labelGraph d).degree x ≤ n - 1 at hcard
  have hc := (χ.labelGraph c).degree_lt_card_verts x
  have hd := (χ.labelGraph d).degree_lt_card_verts x
  simp only [Fintype.card_fin] at hc hd
  omega

private theorem high_color_unique {a n : Nat} {χ : TopEdgeLabeling (Fin n) (Fin 3)}
    (havoid : ¬ HasCopy a χ) (hn : n < 4 * a + 2) {c d : Fin 3} {x y : Fin n}
    (hx : 2 * a < ((χ.labelGraph c)ᶜ).degree x)
    (hy : 2 * a < ((χ.labelGraph d)ᶜ).degree y) : c = d := by
  have hdeg := ((χ.labelGraph c)ᶜ).degree_lt_card_verts x
  simp only [Fintype.card_fin] at hdeg
  by_contra hcd
  have hdisj := low_sets_disjoint (χ := χ) (a := a) (by omega) hcd
  have hC := card_le_card (high_neighbors_low havoid hx)
  have hD := card_le_card (high_neighbors_low havoid hy)
  rw [card_neighborFinset_eq_degree] at hC hD
  have hU := card_le_univ (s := lowSet a χ c ∪ lowSet a χ d)
  rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hU
  omega

private noncomputable def cloneLabeling {n q : Nat}
    (χ : TopEdgeLabeling (Fin n) (Fin 3)) (inside : Fin 3) :
    TopEdgeLabeling (Fin n × Fin q) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ => if h : x.1 = y.1 then inside else χ.get x.1 y.1 h) (by
    intro x y _
    by_cases h : x.1 = y.1
    · simp only [dite_eq_left h, dite_eq_left h.symm]
    · simp only [dite_eq_right h, dite_eq_right (Ne.symm h)]
      exact EdgeLabeling.get_comm _ _ _)

private theorem clone_omit_same {n q : Nat} (χ : TopEdgeLabeling (Fin n) (Fin 3))
    {inside c : Fin 3} {x y : Fin n × Fin q}
    (h : x.1 = y.1) (hxy : ((cloneLabeling χ inside).labelGraph c)ᶜ.Adj x y) :
    inside ≠ c := by
  have hh := (omit_adj (cloneLabeling χ inside) c hxy.ne).mp hxy
  simpa [cloneLabeling, EdgeLabeling.get_mk, h] using hh

private theorem clone_omit_distinct {n q : Nat} (χ : TopEdgeLabeling (Fin n) (Fin 3))
    {inside c : Fin 3} {x y : Fin n × Fin q}
    (h : x.1 ≠ y.1) (hxy : ((cloneLabeling χ inside).labelGraph c)ᶜ.Adj x y) :
    (χ.labelGraph c)ᶜ.Adj x.1 y.1 := by
  have hh := (omit_adj (cloneLabeling χ inside) c hxy.ne).mp hxy
  apply (omit_adj χ c h).mpr
  simpa [cloneLabeling, EdgeLabeling.get_mk, h] using hh

private theorem clone_leaf_bound {n q : Nat} {x y : Fin n × Fin q}
    {T : Finset (Fin n × Fin q)} {S C : Finset (Fin n)}
    (hx : x.1 ∈ C) (hy : y.1 ∈ C) (hxy : x ≠ y)
    (h : ∀ z ∈ T, z ≠ x ∧ z ≠ y ∧ (z.1 ∈ S ∨ z.1 ∈ C)) :
    #T ≤ #S * q + (#C * q - 2) := by
  let F := C ×ˢ (univ : Finset (Fin q))
  have hxF : x ∈ F := mem_product.mpr ⟨hx, mem_univ _⟩
  have hyF : y ∈ F := mem_product.mpr ⟨hy, mem_univ _⟩
  have hT : T ⊆ (S ×ˢ univ) ∪ ((F.erase x).erase y) := by
    intro z hz
    obtain ⟨hzx, hzy, hS | hC⟩ := h z hz
    · exact mem_union_left _ (mem_product.mpr ⟨hS, mem_univ _⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hzy,
        mem_erase.mpr ⟨hzx, mem_product.mpr ⟨hC, mem_univ _⟩⟩⟩)
  have hcard := (card_le_card hT).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyF⟩), card_erase_of_mem hxF] at hcard
  simpa [F, card_product, Nat.sub_sub] using hcard

private theorem cloned_available {n q : Nat} (χ : TopEdgeLabeling (Fin n) (Fin 3))
    {inside c : Fin 3} {x y z : Fin n × Fin q}
    (hz : z ∈ availableLeaves ((cloneLabeling χ inside).labelGraph c)ᶜ x y) :
    z ≠ x ∧ z ≠ y ∧
      (z.1 ∈ availableLeaves (χ.labelGraph c)ᶜ x.1 y.1 ∨ z.1 ∈ ({x.1, y.1} : Finset _)) := by
  obtain ⟨hzy, hxz⟩ := mem_availableLeaves.mp hz
  refine ⟨hxz.ne.symm, hzy, ?_⟩
  by_cases h : z.1 ∈ ({x.1, y.1} : Finset _)
  · exact Or.inr h
  · simp only [mem_insert, mem_singleton, not_or] at h
    exact Or.inl (mem_availableLeaves.mpr ⟨h.2, clone_omit_distinct χ (Ne.symm h.1) hxz⟩)

private theorem cloned_avoids {a n q : Nat} (hq : 0 < q)
    {χ : TopEdgeLabeling (Fin n) (Fin 3)} (havoid : ¬ HasCopy a χ)
    (hn : n < 4 * a + 2) :
    ∃ χ' : TopEdgeLabeling (Fin n × Fin q) (Fin 3),
      ¬ ∃ (c : Fin 3) (f : DoubleStarVertices (q * (a + 1) - 1) ↪ Fin n × Fin q),
        (doubleStar (q * (a + 1) - 1)).map f ≤ (χ'.labelGraph c)ᶜ := by
  classical
  let P := fun c : Fin 3 => ∃ x, 2 * a < ((χ.labelGraph c)ᶜ).degree x
  let inside : Fin 3 := if h : ∃ c, P c then h.choose else 0
  have hchoice {c : Fin 3} (hc : P c) : inside = c := by
    have hex : ∃ d, P d := ⟨c, hc⟩
    simp only [inside, dite_eq_left hex]
    obtain ⟨x, hx⟩ := hex.choose_spec
    obtain ⟨y, hy⟩ := hc
    exact high_color_unique havoid hn hx hy
  refine ⟨cloneLabeling χ inside, ?_⟩
  rintro ⟨c, f, hf⟩
  let x := f (.inl false)
  let y := f (.inl true)
  let G := (χ.labelGraph c)ᶜ
  let T := availableLeaves ((cloneLabeling χ inside).labelGraph c)ᶜ x y
  let U := availableLeaves ((cloneLabeling χ inside).labelGraph c)ᶜ y x
  obtain ⟨hxy, hT, hU, hTU⟩ := leaf_counts_of_embedding hf
  change q * (a + 1) - 1 ≤ #T at hT
  change q * (a + 1) - 1 ≤ #U at hU
  change 2 * (q * (a + 1) - 1) ≤ #(T ∪ U) at hTU
  by_cases he : x.1 = y.1
  · have hc := clone_omit_same χ he hxy
    have hdeg : G.degree x.1 ≤ 2 * a := le_of_not_gt (fun h => hc (hchoice ⟨x.1, h⟩))
    have hcard := clone_leaf_bound (T := T ∪ U) (S := G.neighborFinset x.1)
      (C := {x.1}) (mem_singleton_self _) (mem_singleton.mpr he.symm) hxy.ne (by
        intro z hz
        rcases mem_union.mp hz with hz | hz
        · obtain ⟨hzx, hzy, h⟩ := cloned_available χ hz
          refine ⟨hzx, hzy, h.imp (fun h => (mem_neighborFinset _ _ _).mpr
            (mem_availableLeaves.mp h).2) ?_⟩
          simpa only [he, insert_eq_of_mem (mem_singleton_self _)] using id
        · obtain ⟨hzy, hzx, h⟩ := cloned_available χ hz
          refine ⟨hzx, hzy, h.imp (fun h => (mem_neighborFinset _ _ _).mpr
            (he ▸ (mem_availableLeaves.mp h).2)) ?_⟩
          simpa only [← he, insert_eq_of_mem (mem_singleton_self _)] using id)
    rw [card_neighborFinset_eq_degree, card_singleton, Nat.one_mul] at hcard
    have hscale : G.degree x.1 * q ≤ 2 * (a * q) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right q hdeg
    have hq' : 2 ≤ q := by
      by_contra! h
      exact hxy.ne (Prod.ext he (Fin.ext (by omega)))
    have hsplit : q * (a + 1) = a * q + q := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q a]
    rw [hsplit] at hTU
    omega
  · have hbase := clone_omit_distinct χ he hxy
    let A := availableLeaves G x.1 y.1
    let B := availableLeaves G y.1 x.1
    let C : Finset (Fin n) := {x.1, y.1}
    have hC : #C = 2 := by simp [C, he]
    have hxC : x.1 ∈ C := by simp [C]
    have hyC : y.1 ∈ C := by simp [C]
    have hta (z) (hz : z ∈ T) :
        z ≠ x ∧ z ≠ y ∧ (z.1 ∈ A ∨ z.1 ∈ C) := cloned_available χ hz
    have hub (z) (hz : z ∈ U) :
        z ≠ x ∧ z ≠ y ∧ (z.1 ∈ B ∨ z.1 ∈ C) := by
      obtain ⟨hzy, hzx, h⟩ := cloned_available χ hz
      exact ⟨hzx, hzy, by simpa only [C, pair_comm] using h⟩
    have hLeft := clone_leaf_bound hxC hyC hxy.ne hta
    have hRight := clone_leaf_bound hxC hyC hxy.ne hub
    have hUnion := clone_leaf_bound (T := T ∪ U) (S := A ∪ B) hxC hyC hxy.ne (by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨hzx, hzy, h⟩ := hta z hz
        exact ⟨hzx, hzy, h.imp (mem_union_left _) id⟩
      · obtain ⟨hzx, hzy, h⟩ := hub z hz
        exact ⟨hzx, hzy, h.imp (mem_union_right _) id⟩)
    rw [hC] at hLeft hRight hUnion
    apply havoid
    refine (hasCopy_iff_leaf_counts χ).mpr ⟨c, x.1, y.1, hbase, ?_, ?_, ?_⟩
    · change a ≤ #A
      by_contra! h
      have hs := Nat.mul_le_mul_right q (show #A + 1 ≤ a by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hs
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm q a] at hT
      omega
    · change a ≤ #B
      by_contra! h
      have hs := Nat.mul_le_mul_right q (show #B + 1 ≤ a by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hs
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm q a] at hU
      omega
    · change 2 * a ≤ #(A ∪ B)
      by_contra! h
      have hs := Nat.mul_le_mul_right q (show #(A ∪ B) + 1 ≤ 2 * a by omega)
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hs
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm q a] at hTU
      omega

/-- Cloning every vertex of a maximum avoiding coloring gives the scale bound. -/
theorem ramsey_clone (a q : Nat) (hq : 0 < q) :
    q * (ramsey a - 1) + 1 ≤ ramsey (q * (a + 1) - 1) := by
  let n := ramsey a - 1
  obtain ⟨χ, hχ⟩ := exists_maximum_avoiding a
  have hn : n < 4 * a + 2 := by
    have := ramsey_le_linear a
    dsimp [n]
    omega
  obtain ⟨χ', hχ'⟩ := cloned_avoids hq hχ hn
  let e : Fin (n * q) ≃ Fin n × Fin q :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have hav : ¬ HasCopy (q * (a + 1) - 1) (χ'.pullback e.toEmbedding) :=
    fun h => hχ' (copy_pullback h)
  simpa [n, Nat.mul_comm] using le_ramsey_of_avoiding hav

open Filter Topology

private noncomputable def shiftedRatio (m : Nat) : ℝ := (↑(ramsey (m - 1) - 1) : ℝ) / m

private theorem shiftedRatio_le_three (m : Nat) : shiftedRatio m ≤ 3 := by
  by_cases hm : m = 0
  · simp [shiftedRatio, hm]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hb := ramsey_le_linear (m - 1)
  have h : ramsey (m - 1) - 1 ≤ 3 * m := by omega
  exact (div_le_iff₀ hm').mpr (by exact_mod_cast h)

private theorem shiftedRatio_lower (m n : Nat) (hm : 0 < m) (hn : m ≤ n) :
    shiftedRatio m * (1 - (↑(n % m) : ℝ) / n) ≤ shiftedRatio n := by
  have hq : 0 < n / m := Nat.div_pos hn hm
  have hfac : n / m * m ≤ n := Nat.div_mul_le_self _ _
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hm.trans_le hn
  have hc := ramsey_clone (m - 1) (n / m) hq
  have hsucc : m - 1 + 1 = m := by omega
  rw [hsucc] at hc
  have hmono := ramsey_mono (Nat.sub_le_sub_right hfac 1)
  have hnum : n / m * (ramsey (m - 1) - 1) ≤ ramsey (n - 1) - 1 := by omega
  have hcast : (↑(n / m) : ℝ) * ↑(ramsey (m - 1) - 1) ≤ ↑(ramsey (n - 1) - 1) := by
    exact_mod_cast hnum
  have hdiv : (↑(n % m) : ℝ) + ↑(n / m) * m = n := by
    exact_mod_cast (show n % m + n / m * m = n by
      rw [Nat.mul_comm (n / m), Nat.mod_add_div])
  unfold shiftedRatio
  rw [← div_self hn₀.ne' , ← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hn₀,
    ← eq_sub_iff_add_eq'.mpr hdiv]
  calc
    _ = (↑(n / m) : ℝ) * ↑(ramsey (m - 1) - 1) := by field_simp
    _ ≤ _ := hcast

private theorem shiftedRatio_tendsto :
    Tendsto shiftedRatio atTop (𝓝 (sSup (shiftedRatio '' Set.Ici 2))) := by
  let S := shiftedRatio '' Set.Ici 2
  have hne : S.Nonempty := ⟨shiftedRatio 2, 2, by simp, rfl⟩
  have hbdd : BddAbove S := ⟨3, by rintro _ ⟨m, _, rfl⟩; exact shiftedRatio_le_three m⟩
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨_, ⟨m, hm, rfl⟩, hrm⟩ := exists_lt_of_lt_csSup hne hr
    have hm' : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (Set.mem_Ici.mp hm)
    have hlim : Tendsto (fun n : Nat => shiftedRatio m * (1 - (↑(n % m) : ℝ) / n))
        atTop (𝓝 (shiftedRatio m)) := by
      simpa only [sub_zero, mul_one] using
        (tendsto_const_nhds (x := shiftedRatio m)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hm'))
    filter_upwards [(tendsto_order.mp hlim).1 r hrm, eventually_ge_atTop m] with n hn hmn
    exact hn.trans_le (shiftedRatio_lower m n hm' hmn)
  · intro r hr
    filter_upwards [eventually_ge_atTop (2 : Nat)] with n hn
    exact (le_csSup hbdd ⟨n, hn, rfl⟩).trans_lt hr

/-- Existence in Khamseh–Safareh Problem 9.2, with the limit characterized
as the supremum of all shifted positive-leaf Ramsey ratios. -/
theorem ramsey_ratio_tendsto :
    Tendsto (fun a : Nat => (ramsey a : ℝ) / a) atTop
      (𝓝 (sSup ((fun m : Nat => (↑(ramsey (m - 1) - 1) : ℝ) / m) '' Set.Ici 2))) := by
  have hshift : Tendsto (fun a : Nat => shiftedRatio (a + 1))
      atTop (𝓝 (sSup (shiftedRatio '' Set.Ici 2))) :=
    (tendsto_add_atTop_iff_nat 1).mpr shiftedRatio_tendsto
  have hscale : Tendsto (fun a : Nat => (1 + (a : ℝ)) / a) atTop (𝓝 1) := by
    simpa using tendsto_add_mul_div_add_mul_atTop_nhds
      (𝕜 := ℝ) 1 0 1 (d := 1) one_ne_zero
  have hadd : Tendsto (fun a : Nat => (1 : ℝ) / a) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hlim := (hshift.mul hscale).add hadd
  simp only [mul_one, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : Nat)] with a ha
  have hR : 1 ≤ ramsey a := by have := spanning_order_le_ramsey a; omega
  have ha₀ : (a : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (zero_lt_one.trans_le ha)
  have ha₁ : (a : ℝ) + 1 ≠ 0 := by positivity
  simp only [shiftedRatio, Nat.add_sub_cancel, Nat.cast_sub hR, Nat.cast_one, Nat.cast_add]
  field_simp
  ring

end D5.S3.Combinatorics.Graph.BalancedDoubleStars
