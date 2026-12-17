/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.claim; result=D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.result; claim=D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.claim
   digest: A three-coloring of K14 avoids a spanning two-color double star. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum

/-!
# The balanced double star in a three-colored complete graph

The two centers of the double star are joined, and each has its own set of
leaves. The zero-slack criterion in Lemma 2.2 of Khamseh and Safareh,
arXiv:2612.18292v1, characterizes color omission for fixed centers.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars

open Finset SimpleGraph

abbrev Coloring (a : Nat) := TopEdgeLabeling (Fin (2 * a + 2)) (Fin 3)

private def remaining {a : Nat} (x y : Fin (2 * a + 2)) : Finset (Fin (2 * a + 2)) :=
  (univ.erase x).erase y

private theorem card_remaining {a : Nat} {x y : Fin (2 * a + 2)} (h : x ≠ y) :
    #(remaining x y) = 2 * a := by
  rw [remaining, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩),
    card_erase_of_mem (mem_univ _)]
  simp

def neighbors {a : Nat} (χ : Coloring a) (c : Fin 3) (x : Fin (2 * a + 2)) :
    Finset (Fin (2 * a + 2)) :=
  univ.filter ((χ.labelGraph c).Adj x)

private theorem mem_neighbors {a : Nat} (χ : Coloring a) (c : Fin 3) (x z : Fin (2 * a + 2)) :
    z ∈ neighbors χ c x ↔ (χ.labelGraph c).Adj x z := by
  simp [neighbors]

private def SpanningAt {a : Nat} (χ : Coloring a) (c : Fin 3) (x y : Fin (2 * a + 2)) : Prop :=
  x ≠ y ∧ ¬ (χ.labelGraph c).Adj x y ∧
    ∃ X : Finset (Fin (2 * a + 2)), X ⊆ remaining x y ∧ #X = a ∧
      (∀ z ∈ X, ¬ (χ.labelGraph c).Adj x z) ∧
      (∀ z ∈ remaining x y \ X, ¬ (χ.labelGraph c).Adj y z)

def CriterionAt {a : Nat} (χ : Coloring a) (c : Fin 3) (x y : Fin (2 * a + 2)) : Prop :=
  x ≠ y ∧ ¬ (χ.labelGraph c).Adj x y ∧
    #(neighbors χ c x) ≤ a ∧ #(neighbors χ c y) ≤ a ∧
    Disjoint (neighbors χ c x) (neighbors χ c y)

instance {a : Nat} (χ : Coloring a) (c : Fin 3) (x y : Fin (2 * a + 2)) :
    Decidable (CriterionAt χ c x y) := by
  unfold CriterionAt
  infer_instance

/-- The finite test for an omitted color and a pair of centers. -/
def hasSpanningCopyCheck {a : Nat} (χ : Coloring a) : Bool :=
  decide (∃ c x y, CriterionAt χ c x y)

private theorem spanning_iff_criterion {a : Nat} (χ : Coloring a) (c : Fin 3)
    (x y : Fin (2 * a + 2)) : SpanningAt χ c x y ↔ CriterionAt χ c x y := by
  let U := remaining x y
  let Nx := neighbors χ c x
  let Ny := neighbors χ c y
  have bounds (hxy : ¬ (χ.labelGraph c).Adj x y) : Nx ⊆ U ∧ Ny ⊆ U := by
    constructor
    · intro z hz
      have h := (mem_neighbors χ c x z).mp hz
      simp only [U, remaining, mem_erase, mem_univ, and_true]
      exact ⟨fun he => hxy (he ▸ h), h.ne.symm⟩
    · intro z hz
      have h := (mem_neighbors χ c y z).mp hz
      simp only [U, remaining, mem_erase, mem_univ, and_true]
      exact ⟨h.ne.symm, fun he => hxy (he ▸ h.symm)⟩
  constructor
  · rintro ⟨hne, hc, X, hXU, hcard, hx, hy⟩
    have hYcard : #(U \ X) = a := by
      rw [card_sdiff_of_subset hXU, card_remaining hne, hcard]
      omega
    have hNx : Nx ⊆ U \ X := by
      intro z hz
      exact mem_sdiff.mpr ⟨(bounds hc).1 hz, fun h => hx z h ((mem_neighbors χ c x z).mp hz)⟩
    have hNy : Ny ⊆ X := by
      intro z hz
      by_contra h
      exact hy z (mem_sdiff.mpr ⟨(bounds hc).2 hz, h⟩) ((mem_neighbors χ c y z).mp hz)
    have hx' : #Nx ≤ a := (card_le_card hNx).trans hYcard.le
    have hy' : #Ny ≤ a := (card_le_card hNy).trans hcard.le
    refine ⟨hne, hc, hx', hy', ?_⟩
    exact disjoint_left.mpr (fun z hz hz' => (mem_sdiff.mp (hNx hz)).2 (hNy hz'))
  · rintro ⟨hne, hc, hx, hy, hdisj⟩
    have hNy : Ny ⊆ U \ Nx := by
      intro z hz
      exact mem_sdiff.mpr ⟨(bounds hc).2 hz, fun hz' => disjoint_left.mp hdisj hz' hz⟩
    change #Nx ≤ a at hx
    have hroom : a ≤ #(U \ Nx) := by
      rw [card_sdiff_of_subset (bounds hc).1, card_remaining hne]
      omega
    obtain ⟨X, hYsub, hXsub, hXcard⟩ := exists_subsuperset_card_eq hNy hy hroom
    refine ⟨hne, hc, X, hXsub.trans sdiff_subset, hXcard, ?_, ?_⟩
    · intro z hz h
      exact (mem_sdiff.mp (hXsub hz)).2 ((mem_neighbors χ c x z).mpr h)
    · intro z hz h
      exact (mem_sdiff.mp hz).2 (hYsub ((mem_neighbors χ c y z).mpr h))

private theorem complement_card {a : Nat} {x y : Fin (2 * a + 2)} {X : Finset (Fin (2 * a + 2))}
    (h : x ≠ y) (hX : X ⊆ remaining x y) (hcard : #X = a) :
    #(remaining x y \ X) = a := by
  rw [card_sdiff_of_subset hX, card_remaining h, hcard]
  omega

abbrev DoubleStarVertices (a : Nat) := Bool ⊕ (Fin a ⊕ Fin a)

def SpanningEmbeddingAt {a : Nat} (χ : Coloring a) (c : Fin 3) (x y : Fin (2 * a + 2)) : Prop :=
  ∃ f : DoubleStarVertices a ↪ Fin (2 * a + 2),
    f (.inl false) = x ∧ f (.inl true) = y ∧
    ¬ (χ.labelGraph c).Adj x y ∧
    (∀ i, ¬ (χ.labelGraph c).Adj x (f (.inr (.inl i)))) ∧
    (∀ i, ¬ (χ.labelGraph c).Adj y (f (.inr (.inr i))))

private theorem embedding_iff_spanningAt {a : Nat} (χ : Coloring a) (c : Fin 3)
    (x y : Fin (2 * a + 2)) : SpanningEmbeddingAt χ c x y ↔ SpanningAt χ c x y := by
  classical
  constructor
  · rintro ⟨f, hleft, hright, hc, hx, hy⟩
    have hne : x ≠ y := by
      intro e
      have h := f.injective (hleft.trans (e.trans hright.symm))
      simp at h
    have hsurj : Function.Surjective f := by
      have hcard : Fintype.card (DoubleStarVertices a) = Fintype.card (Fin (2 * a + 2)) := by
        simp [DoubleStarVertices, two_mul, Nat.add_comm]
      exact ((Fintype.bijective_iff_injective_and_card (f : DoubleStarVertices a → _)).2
        ⟨f.injective, hcard⟩).surjective
    let L : Fin a → Fin (2 * a + 2) := fun i => f (.inr (.inl i))
    have hL : Function.Injective L := by
      intro i j h
      simpa using f.injective h
    refine ⟨hne, hc, univ.image L, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      simp only [remaining, mem_erase, mem_univ, and_true]
      constructor
      · intro h
        have absurd := f.injective (h.trans hright.symm)
        simp at absurd
      · intro h
        have absurd := f.injective (h.trans hleft.symm)
        simp at absurd
    · rw [card_image_of_injective _ hL]
      simp
    · intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact hx i
    · intro z hz
      obtain ⟨t, rfl⟩ := hsurj z
      obtain ⟨hrem, hnL⟩ := mem_sdiff.mp hz
      cases t with
      | inl b =>
        cases b <;> simp_all [remaining]
      | inr t =>
        cases t with
        | inl i =>
          exact (hnL (mem_image.mpr ⟨i, mem_univ _, rfl⟩)).elim
        | inr i => exact hy i
  · rintro ⟨hne, hc, X, hX, hXa, hx, hy⟩
    let U := remaining x y
    let Y := U \ X
    let eX := (Finset.equivFinOfCardEq hXa).symm
    let eY := (Finset.equivFinOfCardEq (complement_card hne hX hXa)).symm
    let f : DoubleStarVertices a → Fin (2 * a + 2) :=
      Sum.elim (fun b => if b then y else x) (Sum.elim (fun i => eX i) (fun i => eY i))
    have hXmem (i) : (eX i : Fin (2 * a + 2)) ∈ X := (eX i).property
    have hYmem (i) : (eY i : Fin (2 * a + 2)) ∈ Y := (eY i).property
    have hub (z) (hz : z ∈ U) : z ≠ y ∧ z ≠ x := by
      simpa [U, remaining] using hz
    have hXne (i) := hub _ (hX (hXmem i))
    have hYne (i) := hub _ (mem_sdiff.mp (hYmem i)).1
    have hsep (i j) : (eX i : Fin (2 * a + 2)) ≠ eY j := by
      intro he
      exact (mem_sdiff.mp (hYmem j)).2 (he ▸ hXmem i)
    have hinj : Function.Injective f := by
      intro p q hpq
      rcases p with (p | (p | p)) <;> rcases q with (q | (q | q))
      · cases p <;> cases q <;> simp_all [f, Ne.symm hne]
      · cases p
        · exact ((hXne q).2 hpq.symm).elim
        · exact ((hXne q).1 hpq.symm).elim
      · cases p
        · exact ((hYne q).2 hpq.symm).elim
        · exact ((hYne q).1 hpq.symm).elim
      · cases q
        · exact ((hXne p).2 hpq).elim
        · exact ((hXne p).1 hpq).elim
      · have hpq' := eX.injective (Subtype.ext hpq)
        subst q
        rfl
      · exact (hsep p q hpq).elim
      · cases q
        · exact ((hYne p).2 hpq).elim
        · exact ((hYne p).1 hpq).elim
      · exact (hsep q p hpq.symm).elim
      · have hpq' := eY.injective (Subtype.ext hpq)
        subst q
        rfl
    exact ⟨⟨f, hinj⟩, rfl, rfl, hc, fun i => hx _ (hXmem i), fun i => hy _ (hYmem i)⟩

private theorem embedding_iff_criterion {a : Nat} (χ : Coloring a) (c : Fin 3)
    (x y : Fin (2 * a + 2)) : SpanningEmbeddingAt χ c x y ↔ CriterionAt χ c x y :=
  (embedding_iff_spanningAt χ c x y).trans (spanning_iff_criterion χ c x y)

/-- The central edge and the two disjoint sets of pendant edges. -/
def doubleStar (a : Nat) : SimpleGraph (DoubleStarVertices a) where
  Adj u v :=
    match u, v with
    | .inl b, .inl d => b ≠ d
    | .inl b, .inr (.inl _) | .inr (.inl _), .inl b => b = false
    | .inl b, .inr (.inr _) | .inr (.inr _), .inl b => b = true
    | .inr _, .inr _ => False
  symm := ⟨by
    intro u v
    rcases u with (u | (u | u)) <;> rcases v with (v | (v | v))
    all_goals first | exact Ne.symm | exact id⟩
  loopless := ⟨by rintro (b | (i | i)) <;> simp⟩

/-- A spanning ordinary copy using at most two colors. -/
def HasSpanningCopy {a : Nat} (χ : Coloring a) : Prop :=
  ∃ (c : Fin 3) (f : DoubleStarVertices a ≃ Fin (2 * a + 2)),
    (doubleStar a).map f.toEmbedding ≤ (χ.labelGraph c)ᶜ

private theorem hasSpanningCopy_iff_embeddingAt {a : Nat} (χ : Coloring a) :
    HasSpanningCopy χ ↔ ∃ c x y, SpanningEmbeddingAt χ c x y := by
  constructor
  · rintro ⟨c, f, hf⟩
    have hf' := map_le_iff_le_comap.mp hf
    refine ⟨c, f (.inl false), f (.inl true), f.toEmbedding, rfl, rfl, ?_, ?_, ?_⟩
    · have hc : (doubleStar a).Adj (.inl false) (.inl true) := Bool.false_ne_true
      exact ((χ.labelGraph c).compl_adj _ _).mp (hf' hc) |>.2
    · intro i
      exact ((χ.labelGraph c).compl_adj _ _).mp (hf' (by rfl)) |>.2
    · intro i
      exact ((χ.labelGraph c).compl_adj _ _).mp (hf' (by rfl)) |>.2
  · rintro ⟨c, x, y, f, rfl, rfl, hc, hx, hy⟩
    have hcard : Fintype.card (DoubleStarVertices a) = Fintype.card (Fin (2 * a + 2)) := by
      simp [DoubleStarVertices, two_mul, Nat.add_comm]
    have hf : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card (f : DoubleStarVertices a → _)).2
        ⟨f.injective, hcard⟩
    let e := Equiv.ofBijective f hf
    refine ⟨c, e, map_le_iff_le_comap.mpr ?_⟩
    intro u v huv
    change (χ.labelGraph c)ᶜ.Adj (f u) (f v)
    refine ((χ.labelGraph c).compl_adj _ _).mpr ⟨fun h => huv.ne (f.injective h), ?_⟩
    rcases u with (u | (u | u)) <;> rcases v with (v | (v | v))
    · cases u <;> cases v
      · exact (huv (by rfl)).elim
      · exact hc
      · exact fun h => hc h.symm
      · exact (huv (by rfl)).elim
    · have h : u = false := huv
      subst u
      exact hx v
    · have h : u = true := huv
      subst u
      exact hy v
    · have h : v = false := huv
      subst v
      exact fun h => hx u h.symm
    · exact huv.elim
    · exact huv.elim
    · have h : v = true := huv
      subst v
      exact fun h => hy u h.symm
    · exact huv.elim
    · exact huv.elim

/-- The zero-slack embedding criterion for the balanced double star. -/
theorem hasSpanningCopy_iff_criterion {a : Nat} (χ : Coloring a) :
    HasSpanningCopy χ ↔ hasSpanningCopyCheck χ = true := by
  rw [hasSpanningCopy_iff_embeddingAt, hasSpanningCopyCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨c, x, y, h⟩
    exact ⟨c, x, y, (embedding_iff_criterion χ c x y).mp h⟩
  · rintro ⟨c, x, y, h⟩
    exact ⟨c, x, y, (embedding_iff_criterion χ c x y).mpr h⟩

/-- Every pair is equal, adjacent, or has a common neighbor in each color. -/
def allPairsTwoSteps (χ : Coloring 6) : Bool :=
  decide (∀ (c : Fin 3) (x y : Fin 14), x = y ∨ (χ.labelGraph c).Adj x y ∨
    ∃ w, (χ.labelGraph c).Adj x w ∧ (χ.labelGraph c).Adj y w)

/-- A coloring with all three color graphs at pair distance at most two and no
spanning copy of the double star with six leaves at each center. -/
def SixWitness (χ : Coloring 6) : Prop :=
  (∀ (c : Fin 3) (x y : Fin 14), (χ.labelGraph c).edist x y ≤ 2) ∧ ¬ HasSpanningCopy χ

/-- The table of edge colors, with unused diagonal entries. -/
private def witnessTable : Array (Array (Fin 3)) := #[
  #[0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2],
  #[0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 1, 1, 1, 2],
  #[0, 0, 0, 2, 2, 0, 1, 1, 2, 1, 0, 1, 2, 0],
  #[0, 0, 2, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 1],
  #[0, 0, 2, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 2],
  #[1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 2, 2, 2],
  #[1, 2, 1, 1, 0, 0, 0, 2, 2, 0, 1, 0, 2, 2],
  #[1, 2, 1, 2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 1],
  #[1, 2, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0, 1],
  #[2, 0, 1, 1, 1, 1, 0, 0, 2, 0, 2, 2, 1, 0],
  #[2, 1, 0, 2, 1, 2, 1, 0, 2, 2, 0, 0, 0, 1],
  #[2, 1, 1, 0, 2, 2, 0, 2, 1, 2, 0, 0, 1, 0],
  #[2, 1, 2, 1, 0, 2, 2, 1, 0, 1, 0, 1, 0, 0],
  #[2, 2, 0, 1, 2, 2, 2, 1, 1, 0, 1, 0, 0, 0]
]

private def witnessColor (x y : Fin 14) : Fin 3 := witnessTable[x.val]![y.val]!

private theorem witnessColor_comm : ∀ x y, witnessColor x y = witnessColor y x := by
  decide +kernel

private def witnessColoring : Coloring 6 :=
  EdgeLabeling.mk (fun x y _ => witnessColor x y)
    (fun x y _ => witnessColor_comm y x)

private theorem witness_adj (c : Fin 3) (x y : Fin 14) (h : x ≠ y) :
    (witnessColoring.labelGraph c).Adj x y ↔ witnessColor x y = c := by
  rw [TopEdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨h, he⟩⟩

private theorem witness_two_steps : ∀ (c : Fin 3) (x y : Fin 14), x ≠ y →
    witnessColor x y = c ∨
      ∃ w : Fin 14, w ≠ x ∧ w ≠ y ∧ witnessColor x w = c ∧ witnessColor y w = c := by
  decide +kernel

/-- One three-coloring of K14 supplies the distance-two certificate and avoids
every spanning D(6,6) that omits a color. -/
theorem exists_six_witness : ∃ χ : Coloring 6, allPairsTwoSteps χ = true ∧ SixWitness χ := by
  have hcheck : allPairsTwoSteps witnessColoring = true := by
    apply decide_eq_true
    intro c x y
    by_cases hxy : x = y
    · exact Or.inl hxy
    rcases witness_two_steps c x y hxy with he | ⟨w, hwx, hwy, hxw, hyw⟩
    · exact Or.inr (Or.inl ((witness_adj c x y hxy).mpr he))
    · exact Or.inr (Or.inr ⟨w, (witness_adj c x w hwx.symm).mpr hxw,
        (witness_adj c y w hwy.symm).mpr hyw⟩)
  have hpair := of_decide_eq_true hcheck
  refine ⟨witnessColoring, hcheck, ?_, ?_⟩
  · intro c x y
    rcases hpair c x y with rfl | he | ⟨w, hxw, hyw⟩
    · simp
    · exact (Walk.cons he Walk.nil).edist_le.trans (show (1 : ℕ∞) ≤ 2 by decide)
    · exact edist_le (Walk.cons hxw (Walk.cons hyw.symm Walk.nil))
  · intro h
    have hcopy := (hasSpanningCopy_iff_criterion witnessColoring).mp h
    obtain ⟨c, x, y, hne, hc, _, _, hd⟩ := of_decide_eq_true hcopy
    rcases (hpair c x y).resolve_left hne with he | ⟨w, hxw, hyw⟩
    · exact hc he
    · exact Finset.disjoint_left.mp hd
        ((mem_neighbors witnessColoring c x w).mpr hxw)
        ((mem_neighbors witnessColoring c y w).mpr hyw)

/-- The universal coloring property at order fourteen. -/
def claim : Prop := ∀ χ : Coloring 6, HasSpanningCopy χ

/-- The witness refutes the universal property at order fourteen. -/
theorem result : ¬ claim := by
  obtain ⟨χ, hχ⟩ := exists_six_witness
  exact fun h => hχ.2.2 (h χ)

end D5.S3.Combinatorics.Graph.BalancedDoubleStars
