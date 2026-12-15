/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.claim; result=D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.result; claim=D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.claim
   digest: A three-color star threshold and a double-star obstruction with one spare vertex. -/

module

public import D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise

/-!
# Three-color counterexamples above the double-star order

For `a ≥ 4` and `b = 2 * a + 2`, the star with `b + 1` leaves has
three-color forcing threshold `3 * a + 5`. At that order a Greenwood–Gleason
blow-up avoids the double star. This refutes the proposed equality in the
three-color regime of the final sentence of Khamseh and Safareh,
arXiv:2612.18292v1, Problem 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.ThreeColorStarThreshold

open Finset SimpleGraph
open AffinePalette (DoubleStarVertices HasCopy Forces star)

/-- Question 1.2 for three colors when the star threshold is at least the
double-star order, the three-color regime in Problem 9.2. -/
def claim : Prop :=
  ∀ (a b r : Nat), 1 ≤ a → a ≤ b →
    IsLeast {n | Forces 3 (star (b + 1)) n} r →
    a + b + 2 ≤ r →
    IsLeast {n | Forces 3 (AffinePalette.doubleStar a b) n} (max r (a + b + 2))

private theorem star_embedding_iff_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : Nat} :
    (∃ f : Option (Fin k) ↪ V, (starGraph (none : Option (Fin k))).map f ≤ G) ↔
      ∃ x, k ≤ G.degree x := by
  constructor
  · rintro ⟨f, hf⟩
    let leaves : Fin k ↪ V :=
      ⟨fun i => f (some i), fun _ _ h => Option.some.inj (f.injective h)⟩
    have hsubset : univ.map leaves ⊆ G.neighborFinset (f none) := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_map.mp hy
      exact (G.mem_neighborFinset _ _).mpr
        ((map_le_iff_le_comap.mp hf) (starGraph_center_adj (by simp : none ≠ some i)))
    exact ⟨f none, by
      simpa only [card_map, card_univ, Fintype.card_fin, card_neighborFinset_eq_degree]
        using card_le_card hsubset⟩
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq
      (show k ≤ (G.neighborFinset x).card from hx)
    let toLeaves := (Finset.equivFinOfCardEq hcard).symm
    let leaves : Fin k ↪ V := toLeaves.toEmbedding.trans (Function.Embedding.subtype _)
    have hadj (i : Fin k) : G.Adj x (leaves i) :=
      (G.mem_neighborFinset _ _).mp (hs (toLeaves i).property)
    let f : Option (Fin k) ↪ V := ⟨fun u => u.elim x leaves, by
      intro u v huv
      cases u with
      | none =>
        cases v with
        | none => rfl
        | some j => exact ((hadj j).ne huv).elim
      | some i =>
        cases v with
        | none => exact ((hadj i).ne huv.symm).elim
        | some j => exact congrArg some (leaves.injective huv)⟩
    refine ⟨f, map_le_iff_le_comap.mpr ?_⟩
    intro u v huv
    change G.Adj (f u) (f v)
    rcases (starGraph_adj.mp huv).2 with hu | hv
    · subst u
      cases v with
      | none => exact (huv.ne rfl).elim
      | some j => exact hadj j
    · subst v
      cases u with
      | none => exact (huv.ne rfl).elim
      | some i => exact (hadj i).symm

/-- Degree form of the copy predicate, for use with the omitted-color graphs. -/
private theorem hasStarCopy_iff_degree {V : Type} [Fintype V] [DecidableEq V]
    {k : Nat} {χ : TopEdgeLabeling V (Fin 3)} :
    HasCopy (star k) χ ↔ ∃ (c : Fin 3) (x : V), k ≤ ((χ.labelGraph c)ᶜ).degree x := by
  unfold HasCopy
  exact exists_congr (fun _ => star_embedding_iff_degree)

/-- Three parts of size `a + 1`, and one extra vertex `none`. -/
private abbrev ThreePartVertices (a : Nat) := Option (Fin 3 × Fin (a + 1))

private theorem card_threePartVertices (a : Nat) : Fintype.card (ThreePartVertices a) = 3 * a + 4 := by
  simp only [ThreePartVertices, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Within a part use its color. Between two parts use the third color. -/
private def partColor (i j : Fin 3) : Fin 3 :=
  if i = j then i else if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

private theorem partColor_comm : ∀ i j : Fin 3, partColor j i = partColor i j := by decide

private theorem partColor_self (i : Fin 3) : partColor i i = i := by simp [partColor]

/-- In each row of the color table, the matching part and the color determine each other. -/
private theorem partColor_eq_iff : ∀ i j c : Fin 3, partColor i j = c ↔ j = partColor i c :=
  by decide

private def vertexColor {a : Nat} : ThreePartVertices a → ThreePartVertices a → Fin 3
  | some (i, _), some (j, _) => partColor i j
  | none, some (j, _) => j
  | some (i, _), none => i
  | none, none => 0

/-- The extra vertex joins each part in that part's color. -/
private def threePartColoring (a : Nat) : TopEdgeLabeling (ThreePartVertices a) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ => vertexColor x y) (by
    intro x y _
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        rcases y with ⟨j, v⟩
        rfl
    | some x =>
      rcases x with ⟨i, u⟩
      cases y with
      | none => rfl
      | some y =>
        rcases y with ⟨j, v⟩
        exact partColor_comm i j)

private theorem threePartColoring_adj {a : Nat} {c : Fin 3} {x y : ThreePartVertices a} :
    ((threePartColoring a).labelGraph c).Adj x y ↔ x ≠ y ∧ vertexColor x y = c := by
  rw [TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨h, hc⟩

private def part (a : Nat) (i : Fin 3) : Finset (ThreePartVertices a) :=
  univ.map ⟨fun u => some (i, u), fun _ _ h => congrArg Prod.snd (Option.some.inj h)⟩

@[simp] private theorem some_mem_part {a : Nat} {i j : Fin 3} {v : Fin (a + 1)} :
    some (j, v) ∈ part a i ↔ j = i := by
  constructor
  · intro h
    obtain ⟨u, _, he⟩ := mem_map.mp h
    exact (congrArg Prod.fst (Option.some.inj he)).symm
  · rintro rfl
    exact mem_map.mpr ⟨v, mem_univ _, rfl⟩

@[simp] private theorem none_notMem_part (a : Nat) (i : Fin 3) : none ∉ part a i := by
  intro h
  obtain ⟨u, _, he⟩ := mem_map.mp h
  change some (i, u) = none at he
  cases he

private theorem card_part (a : Nat) (i : Fin 3) : (part a i).card = a + 1 := by
  simp only [part, card_map, card_univ, Fintype.card_fin]

/-- Every vertex has exactly `a + 1` edges of each color, including the extra vertex. -/
private theorem threePartColoring_degree (a : Nat) (c : Fin 3) (x : ThreePartVertices a) :
    ((threePartColoring a).labelGraph c).degree x = a + 1 := by
  rw [← card_neighborFinset_eq_degree]
  cases x with
  | none =>
    have hset : ((threePartColoring a).labelGraph c).neighborFinset none = part a c := by
      ext y
      cases y with
      | none => simp
      | some y =>
        rcases y with ⟨j, v⟩
        rw [mem_neighborFinset, threePartColoring_adj]
        simp [vertexColor]
    rw [hset, card_part]
  | some x =>
    rcases x with ⟨i, u⟩
    by_cases hic : i = c
    · subst c
      have hset : ((threePartColoring a).labelGraph i).neighborFinset (some (i, u)) =
          insert none ((part a i).erase (some (i, u))) := by
        ext y
        cases y with
        | none =>
          rw [mem_neighborFinset, threePartColoring_adj]
          simp [vertexColor]
        | some y =>
          rcases y with ⟨j, v⟩
          simp only [mem_neighborFinset, threePartColoring_adj, vertexColor, partColor_eq_iff,
            partColor_self, mem_insert, Option.some_ne_none, false_or, mem_erase, some_mem_part]
          exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
      have hmem : some (i, u) ∈ part a i := some_mem_part.mpr rfl
      have hfresh : none ∉ (part a i).erase (some (i, u)) :=
        fun h => none_notMem_part a i (mem_erase.mp h).2
      rw [hset, card_insert_of_notMem hfresh, card_erase_of_mem hmem, card_part]
      omega
    · have hpart : partColor i c ≠ i := by
        intro h
        exact hic ((partColor_self i).symm.trans ((partColor_eq_iff i i c).mpr h.symm))
      have hset : ((threePartColoring a).labelGraph c).neighborFinset (some (i, u)) =
          part a (partColor i c) := by
        ext y
        cases y with
        | none =>
          rw [mem_neighborFinset, threePartColoring_adj]
          simp [vertexColor, hic]
        | some y =>
          rcases y with ⟨j, v⟩
          simp only [mem_neighborFinset, threePartColoring_adj, vertexColor, partColor_eq_iff,
            some_mem_part]
          refine ⟨And.right, fun h => ⟨?_, h⟩⟩
          intro he
          exact (hpart (h.symm.trans (congrArg Prod.fst (Option.some.inj he)).symm))
      rw [hset, card_part]

/-- Every omitted-color degree is exactly `b = 2 * a + 2` on the lower-bound host. -/
private theorem threePartColoring_omit_degree (a : Nat) (c : Fin 3) (x : ThreePartVertices a)
    [Fintype (((threePartColoring a).labelGraph c)ᶜ.neighborSet x)] :
    ((threePartColoring a).labelGraph c)ᶜ.degree x = 2 * a + 2 := by
  rw [degree_compl, card_threePartVertices, threePartColoring_degree]
  omega

private theorem threePartColoring_avoids (a : Nat) :
    ¬ HasCopy (star (2 * a + 2 + 1)) (threePartColoring a) := by
  intro h
  obtain ⟨c, x, hx⟩ := hasStarCopy_iff_degree.mp h
  rw [threePartColoring_omit_degree] at hx
  omega

private theorem sum_color_degrees {V : Type*} [Fintype V] [DecidableEq V]
    (χ : TopEdgeLabeling V (Fin 3)) (x : V) :
    (∑ c : Fin 3, (χ.labelGraph c).degree x) = Fintype.card V - 1 := by
  let others := univ.erase x
  have hdegree (c : Fin 3) :
      (χ.labelGraph c).degree x = ∑ y ∈ others, if (χ.labelGraph c).Adj x y then 1 else 0 := by
    rw [sum_boole, ← card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext y
    simp only [mem_neighborFinset, mem_filter, others, mem_erase, mem_univ, and_true]
    exact ⟨fun h => ⟨h.ne.symm, h⟩, And.right⟩
  simp_rw [hdegree]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ others, 1 := by
      apply sum_congr rfl
      intro y hy
      have hxy : x ≠ y := (mem_erase.mp hy).1.symm
      have hcolor (c : Fin 3) : (χ.labelGraph c).Adj x y ↔ χ.get x y hxy = c := by
        rw [TopEdgeLabeling.labelGraph_adj]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hxy, h⟩⟩
      simp only [hcolor, sum_ite_eq, mem_univ, ite_true]
    _ = Fintype.card V - 1 := by simp [others]

/-- The upper bound holds on every complete host of at least `3 * a + 5` vertices. -/
private theorem starForces_of_le {a n : Nat} (hn : 3 * a + 5 ≤ n) :
    Forces 3 (star (2 * a + 2 + 1)) n := by
  intro χ
  let x : Fin n := ⟨0, by omega⟩
  have hsum : (∑ c : Fin 3, (χ.labelGraph c).degree x) = n - 1 := by
    simpa only [Fintype.card_fin] using sum_color_degrees χ x
  have hsmall : ∃ c : Fin 3, 2 * a + 2 + 1 ≤ ((χ.labelGraph c)ᶜ).degree x := by
    by_contra h
    have hlarge (c : Fin 3) : n - (2 * a + 3) ≤ (χ.labelGraph c).degree x := by
      have hc := Nat.lt_of_not_ge (fun hc => h ⟨c, hc⟩)
      rw [degree_compl, Fintype.card_fin] at hc
      omega
    have hlower : (∑ _ : Fin 3, (n - (2 * a + 3))) ≤ ∑ c : Fin 3, (χ.labelGraph c).degree x :=
      sum_le_sum (fun c _ => hlarge c)
    rw [hsum] at hlower
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlower
    omega
  obtain ⟨c, hc⟩ := hsmall
  exact hasStarCopy_iff_degree.mpr ⟨c, x, hc⟩

private theorem omit_adj {V : Type*} (χ : TopEdgeLabeling V (Fin 3))
    (c : Fin 3) {x y : V} (hxy : x ≠ y) :
    (χ.labelGraph c)ᶜ.Adj x y ↔ χ.get x y hxy ≠ c := by
  rw [SimpleGraph.compl_adj, TopEdgeLabeling.labelGraph_adj]
  exact ⟨fun h hc => h.2 ⟨hxy, hc⟩, fun hc => ⟨hxy, fun ⟨_, he⟩ => hc he⟩⟩

private theorem hasCopy_of_pullback {U V W : Type} {G : SimpleGraph U}
    {χ : TopEdgeLabeling V (Fin 3)} {g : W ↪ V} (h : HasCopy G (χ.pullback g)) :
    HasCopy G χ := by
  obtain ⟨c, f, hf⟩ := h
  refine ⟨c, f.trans g, map_le_iff_le_comap.mpr ?_⟩
  intro u v huv
  have hadj : ((χ.pullback g).labelGraph c)ᶜ.Adj (f u) (f v) :=
    (map_le_iff_le_comap.mp hf) huv
  exact (omit_adj χ c (g.injective.ne hadj.ne)).mpr
    ((omit_adj (χ.pullback g) c hadj.ne).mp hadj)

/-- For `b = 2 * a + 2`, the star with `b + 1` leaves has threshold `3 * a + 5`. -/
private theorem starForces_iff (a n : Nat) :
    Forces 3 (star (2 * a + 2 + 1)) n ↔ 3 * a + 5 ≤ n := by
  refine ⟨?_, starForces_of_le⟩
  intro h
  by_contra horder
  have hle : n ≤ 3 * a + 4 := by omega
  let e := (Fintype.equivFinOfCardEq (card_threePartVertices a)).symm.toEmbedding
  let g := (Fin.castLEEmb hle).trans e
  exact threePartColoring_avoids a
    (hasCopy_of_pullback (g := g) (h ((threePartColoring a).pullback g)))

/-- The nonzero differences are partitioned into the three cosets of the order-five
subgroup of the multiplicative group of the field with 16 elements. The field
is represented in the polynomial basis for `X^4 + X + 1`, so subtraction is XOR. -/
private def ggDifferenceColor (d : Nat) : Fin 3 :=
  if d ∈ ({1, 8, 12, 10, 15} : Finset Nat) then 0
  else if d ∈ ({2, 3, 11, 7, 13} : Finset Nat) then 1
  else 2

private def greenwoodGleason : TopEdgeLabeling (Fin 16) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ => ggDifferenceColor (x.val ^^^ y.val))
    (fun x y _ => congrArg ggDifferenceColor (Nat.xor_comm y.val x.val))

set_option maxHeartbeats 0 in
private theorem ggCommonNeighborCount :
    ∀ (c : Fin 3) (x y : Fin 16), ¬ (greenwoodGleason.labelGraph c).Adj x y →
      1 < (Finset.univ.filter fun z =>
        (greenwoodGleason.labelGraph c).Adj x z ∧
        (greenwoodGleason.labelGraph c).Adj y z).card := by
  decide +kernel

/-- Edges between fibers inherit their base color. Edges within a fiber have
color zero. -/
private def liftColor {n : Nat} (π : Fin n → Fin 16) (x y : Fin n) : Fin 3 :=
  if h : π x ≠ π y then greenwoodGleason.get (π x) (π y) h else 0

private def greenwoodGleasonBlowup {n : Nat} (π : Fin n → Fin 16) :
    TopEdgeLabeling (Fin n) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ => liftColor π x y) (by
    intro x y _
    by_cases h : π x = π y
    · simp [liftColor, h]
    · simp only [liftColor, dite_eq_left h, dite_eq_left (Ne.symm h)]
      exact EdgeLabeling.get_comm _ _ _)

private theorem liftAdj {n : Nat} {π : Fin n → Fin 16} {c : Fin 3} {x y : Fin n}
    (h : (greenwoodGleason.labelGraph c).Adj (π x) (π y)) :
    ((greenwoodGleasonBlowup π).labelGraph c).Adj x y := by
  obtain ⟨hne, hc⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp h
  apply (TopEdgeLabeling.labelGraph_adj _ _).mpr
  refine ⟨fun he => hne (congrArg π he), ?_⟩
  change liftColor π x y = c
  simpa [liftColor, hne] using hc

/-- Each eligible pair of centers has two distinct common neighbors in the
omitted color, even when the centers project to the same base vertex. -/
private theorem blowup_two_common_neighbors {n : Nat} {π : Fin n → Fin 16}
    (hπ : Function.Surjective π) {c : Fin 3} {x y : Fin n}
    (hxy : ¬ ((greenwoodGleasonBlowup π).labelGraph c).Adj x y) :
    ∃ u v : Fin n, u ≠ v ∧
      ((greenwoodGleasonBlowup π).labelGraph c).Adj x u ∧
      ((greenwoodGleasonBlowup π).labelGraph c).Adj y u ∧
      ((greenwoodGleasonBlowup π).labelGraph c).Adj x v ∧
      ((greenwoodGleasonBlowup π).labelGraph c).Adj y v := by
  have hc := ggCommonNeighborCount c (π x) (π y) (fun h => hxy (liftAdj h))
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  obtain ⟨u, hu⟩ := hπ p
  obtain ⟨v, hv⟩ := hπ q
  refine ⟨u, v, fun h => hpq (hu.symm.trans ((congrArg π h).trans hv)), ?_, ?_, ?_, ?_⟩
  · exact liftAdj (by simpa only [hu] using hp.1)
  · exact liftAdj (by simpa only [hu] using hp.2)
  · exact liftAdj (by simpa only [hv] using hq.1)
  · exact liftAdj (by simpa only [hv] using hq.2)

/-- With one spare host vertex, two common neighbors in the omitted color
preclude an embedding at the given centers. -/
private theorem blowup_no_embedding_at {a b : Nat} {π : Fin (a + b + 3) → Fin 16}
    (hπ : Function.Surjective π) {c : Fin 3} {x y : Fin (a + b + 3)}
    (hxy : ¬ ((greenwoodGleasonBlowup π).labelGraph c).Adj x y)
    (f : DoubleStarVertices a b ↪ Fin (a + b + 3))
    (hleft : f (.inl false) = x) (hright : f (.inl true) = y) :
    ¬ (AffinePalette.doubleStar a b).map f ≤ ((greenwoodGleasonBlowup π).labelGraph c)ᶜ := by
  intro hf
  let G := (greenwoodGleasonBlowup π).labelGraph c
  have hom := map_le_iff_le_comap.mp hf
  have omits {s t : DoubleStarVertices a b} (h : (AffinePalette.doubleStar a b).Adj s t) :
      ¬ G.Adj (f s) (f t) :=
    ((G.compl_adj _ _).mp (hom h)).2
  obtain ⟨u, v, huv, hxu, hyu, hxv, hyv⟩ := blowup_two_common_neighbors hπ hxy
  have unavailable {z : Fin (a + b + 3)} (hxz : G.Adj x z) (hyz : G.Adj y z)
      (s : DoubleStarVertices a b) : f s ≠ z := by
    intro he
    rcases s with (center | (i | j))
    · cases center
      · exact hxz.ne (hleft.symm.trans he)
      · exact hyz.ne (hright.symm.trans he)
    · exact omits (show (AffinePalette.doubleStar a b).Adj (.inl false) (.inr (.inl i)) from rfl)
        (by simpa only [hleft, he] using hxz)
    · exact omits (show (AffinePalette.doubleStar a b).Adj (.inl true) (.inr (.inr j)) from rfl)
        (by simpa only [hright, he] using hyz)
  let extra : Bool → Fin (a + b + 3) := fun i => if i then v else u
  have hextra : Function.Injective extra := by
    intro i j h
    cases i <;> cases j <;> simp_all [extra, Ne.symm huv]
  have hdisjoint (s : DoubleStarVertices a b) (i : Bool) : f s ≠ extra i := by
    cases i
    · exact unavailable hxu hyu s
    · exact unavailable hxv hyv s
  have hcard :=
    Fintype.card_le_of_injective (Sum.elim f extra) (f.injective.sumElim hextra hdisjoint)
  simp only [DoubleStarVertices, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_fin] at hcard
  omega

/-- For `a ≥ 4`, the host on `3 * a + 5` vertices admits a three-coloring
avoiding every copy of the double star with leaf counts `a` and `2 * a + 2`
that omits a color. -/
private theorem exists_blowup_avoiding_unequal (a : Nat) (ha : 4 ≤ a) :
    ∃ χ : TopEdgeLabeling (Fin (3 * a + 5)) (Fin 3),
      ¬ HasCopy (AffinePalette.doubleStar a (2 * a + 2)) χ := by
  have horder : 3 * a + 5 = a + (2 * a + 2) + 3 := by omega
  rw [horder]
  have hroom : 16 ≤ a + (2 * a + 2) + 3 := by omega
  let π : Fin (a + (2 * a + 2) + 3) → Fin 16 :=
    fun z => ⟨z.val % 16, Nat.mod_lt _ (by decide)⟩
  have hπ : Function.Surjective π := by
    intro z
    refine ⟨Fin.castLE hroom z, Fin.ext ?_⟩
    change z.val % 16 = z.val
    exact Nat.mod_eq_of_lt z.isLt
  refine ⟨greenwoodGleasonBlowup π, ?_⟩
  rintro ⟨c, f, hf⟩
  have hcenter : (AffinePalette.doubleStar a (2 * a + 2)).Adj (.inl false) (.inl true) :=
    Bool.false_ne_true
  have hxy := (((greenwoodGleasonBlowup π).labelGraph c).compl_adj _ _).mp
    ((map_le_iff_le_comap.mp hf) hcenter) |>.2
  exact blowup_no_embedding_at hπ hxy f rfl rfl hf

/-- In this family the star threshold exists and every forcing order for
the double star exceeds both the star threshold and the tree order. -/
private theorem family_counterexamples (a : Nat) (ha : 4 ≤ a) :
    IsLeast {n | Forces 3 (star (2 * a + 2 + 1)) n} (3 * a + 5) ∧
      ∀ n, Forces 3 (AffinePalette.doubleStar a (2 * a + 2)) n →
        max (3 * a + 5) (a + (2 * a + 2) + 2) < n := by
  refine ⟨⟨(starForces_iff a _).mpr le_rfl, ?_⟩, ?_⟩
  · intro n hn
    exact (starForces_iff a n).mp hn
  · intro n hn
    have horder : max (3 * a + 5) (a + (2 * a + 2) + 2) = 3 * a + 5 :=
      max_eq_left (by omega)
    rw [horder]
    by_contra! hle
    obtain ⟨χ, havoid⟩ := exists_blowup_avoiding_unequal a ha
    exact havoid (hasCopy_of_pullback (g := Fin.castLEEmb hle)
      (hn (χ.pullback (Fin.castLEEmb hle))))

/-- The three-color formula fails even with the star threshold above the tree order. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨hstar, hstrict⟩ := family_counterexamples 4 (by decide)
  have htree := h 4 (2 * 4 + 2) (3 * 4 + 5) (by decide) (by decide) hstar (by decide)
  exact (Nat.lt_irrefl _) (hstrict _ htree.1)

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.ThreeColorStarThreshold
