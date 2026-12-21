/- GID: D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Finite-set repairs give the join adjacency-dimension bounds at k = 4 and k = 5. -/

module

public import D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ENat.Monoid
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Logic.Equiv.Option

/-!
# Adjacency dimension under a single-vertex join

The two scaled inequalities answer the slope question in Remark 7.4 of
Khan, Hayat and Haidar, arXiv:2612.29991v1. The size bound at k = 4 also
excludes counterexamples to the additive four bound through order eleven.
-/

@[expose] public section

set_option autoImplicit false

open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The source's adjacency distance, including on disconnected graphs. -/
def adjDistance (z x : V) : ℕ :=
  if z = x then 0 else if H.Adj z x then 1 else 2

def distinguishers (S : Finset V) (x y : V) : Finset V :=
  S.filter fun z => adjDistance H z x ≠ adjDistance H z y

def Generator (k : ℕ) (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ y → k ≤ (distinguishers H S x y).card

/-- Basis vertices outside the open neighborhood of x. -/
def outside (S : Finset V) (x : V) : Finset V :=
  S.filter fun z => ¬ H.Adj z x

/-- The source's equivalent open-neighborhood description of its distinguishers. -/
theorem mem_distinguishers_iff {S : Finset V} {x y z : V} (hxy : x ≠ y) :
    z ∈ distinguishers H S x y ↔
      z ∈ S ∧ z ∈ ({x, y} : Set V) ∪ (H.neighborSet x ∆ H.neighborSet y) := by
  simp only [distinguishers, Finset.mem_filter, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_symmDiff]
  refine and_congr_right fun _ => ?_
  by_cases hx : z = x
  · subst z
    by_cases h : H.Adj x y <;> simp [adjDistance, hxy, h]
  · by_cases hy : z = y
    · subst z
      by_cases h : H.Adj y x <;> simp [adjDistance, hxy.symm, h]
    · have hsx : H.Adj x z ↔ H.Adj z x := ⟨H.adj_symm, H.adj_symm⟩
      have hsy : H.Adj y z ↔ H.Adj z y := ⟨H.adj_symm, H.adj_symm⟩
      by_cases hax : H.Adj z x <;> by_cases hay : H.Adj z y <;>
        simp [adjDistance, hx, hy, hax, hay, SimpleGraph.neighborSet, hsx, hsy]

private theorem distinguishers_subset_outside_union (S : Finset V) (x y : V) :
    distinguishers H S x y ⊆ outside H S x ∪ outside H S y := by
  intro z hz
  obtain ⟨hzS, hd⟩ := Finset.mem_filter.mp hz
  simp only [Finset.mem_union, outside, Finset.mem_filter]
  by_cases hx : H.Adj z x
  · by_cases hy : H.Adj z y
    · exact False.elim (hd (by simp [adjDistance, hx.ne, hy.ne, hx, hy]))
    · exact Or.inr ⟨hzS, hy⟩
  · exact Or.inl ⟨hzS, hx⟩

private theorem deficient_pair_four {S : Finset V} (hS : Generator H 4 S)
    {x y : V} (hxy : x ≠ y) (hx : (outside H S x).card ≤ 2)
    (hy : (outside H S y).card ≤ 2) :
    (outside H S x).card = 2 ∧ (outside H S y).card = 2 ∧
      Disjoint (outside H S x) (outside H S y) := by
  have hu := (hS x y hxy).trans
    (Finset.card_le_card (distinguishers_subset_outside_union H S x y))
  have hc := Finset.card_union_add_card_inter (outside H S x) (outside H S y)
  refine ⟨by omega, by omega, ?_⟩
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  omega

/-- The join with one vertex, represented by none. -/
def joinOne : SimpleGraph (Option V) :=
  (D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin.completeJoin
    H (⊥ : SimpleGraph PUnit.{1})).comap (Equiv.optionEquivSumPUnit V)

open D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin (completeJoin)

omit [DecidableEq V] [DecidableRel H.Adj] in
@[simp] private theorem joinOne_adj_some_some (z x : V) :
    (joinOne H).Adj (some z) (some x) ↔ H.Adj z x := by
  simp [joinOne, completeJoin, completeBipartiteGraph]

omit [DecidableEq V] [DecidableRel H.Adj] in
@[simp] private theorem joinOne_adj_none_some (x : V) : (joinOne H).Adj none (some x) := by
  simp [joinOne, completeJoin, completeBipartiteGraph]

instance joinOneDecidable : DecidableRel (joinOne H).Adj
  | none, none => isFalse (joinOne H).irrefl
  | none, some _ => isTrue (by simp only [joinOne, SimpleGraph.comap_adj,
      Equiv.optionEquivSumPUnit_none, Equiv.optionEquivSumPUnit_some, completeJoin,
      SimpleGraph.sup_adj, completeBipartiteGraph]; exact Or.inr (Or.inr ⟨rfl, rfl⟩))
  | some _, none => isTrue (by simp only [joinOne, SimpleGraph.comap_adj,
      Equiv.optionEquivSumPUnit_none, Equiv.optionEquivSumPUnit_some, completeJoin,
      SimpleGraph.sup_adj, completeBipartiteGraph]; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
  | some z, some x => decidable_of_iff (H.Adj z x)
      (by simp [joinOne, completeJoin, completeBipartiteGraph])

@[simp] private theorem adjDistance_join_old (z x : V) :
    adjDistance (joinOne H) (some z) (some x) = adjDistance H z x := by
  simp [adjDistance]

@[simp] private theorem adjDistance_join_none_old (x : V) :
    adjDistance (joinOne H) none (some x) = 1 := by
  simp [adjDistance]

omit [DecidableEq V] in
private theorem outside_subset (S : Finset V) (x : V) : outside H S x ⊆ S :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
private theorem outside_mono {S T : Finset V} (h : S ⊆ T) (x : V) :
    outside H S x ⊆ outside H T x :=
  Finset.filter_subset_filter _ h

private theorem generator_mono {k : ℕ} {S T : Finset V} (h : S ⊆ T)
    (hS : Generator H k S) : Generator H k T := by
  intro x y hxy
  exact (hS x y hxy).trans (Finset.card_le_card (Finset.filter_subset_filter _ h))

private theorem join_distinguishers_old (T : Finset (Option V)) (x y : V) :
    distinguishers (joinOne H) T (some x) (some y) =
      (distinguishers H T.eraseNone x y).map Function.Embedding.some := by
  ext z
  cases z <;> simp [distinguishers, Finset.mem_eraseNone]

private theorem join_distinguishers_new (S : Finset V) (x : V) :
    distinguishers (joinOne H) S.insertNone none (some x) = (outside H S x).insertNone := by
  ext z
  cases z with
  | none =>
    have hd : adjDistance (joinOne H) none none = 0 := by simp [adjDistance]
    simp [distinguishers, hd]
  | some z =>
    simp only [distinguishers, outside, Finset.mem_filter, Finset.some_mem_insertNone,
      adjDistance_join_old]
    have h : adjDistance (joinOne H) (some z) none = 1 := by
      simp [adjDistance, (joinOne H).adj_symm (joinOne_adj_none_some H z)]
    rw [h]
    by_cases hzx : z = x
    · subst z
      simp [adjDistance]
    · by_cases hz : H.Adj z x <;> simp [adjDistance, hzx, hz]

private theorem distinguishers_symm (T : Finset V) (x y : V) :
    distinguishers H T x y = distinguishers H T y x := by
  ext z
  simp only [distinguishers, Finset.mem_filter]
  exact and_congr_right fun _ => ne_comm

theorem generator_join_iff {k : ℕ} {S : Finset V} :
    Generator (joinOne H) k S.insertNone ↔
      Generator H k S ∧ ∀ x, k ≤ (outside H S x).card + 1 := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      simpa [join_distinguishers_old] using h (some x) (some y) (by simpa using hxy)
    · intro x
      simpa [join_distinguishers_new] using h none (some x) (by simp)
  · rintro ⟨hold, hnew⟩ x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact (hxy rfl).elim
      | some y => simpa [join_distinguishers_new] using hnew y
    | some x =>
      cases y with
      | none =>
        rw [distinguishers_symm, join_distinguishers_new, Finset.card_insertNone]
        exact hnew x
      | some y =>
        simpa [join_distinguishers_old] using hold x y (by simpa using hxy)

private theorem generator_of_join {k : ℕ} {T : Finset (Option V)}
    (h : Generator (joinOne H) k T) : Generator H k T.eraseNone := by
  intro x y hxy
  simpa [join_distinguishers_old] using h (some x) (some y) (by simpa using hxy)

omit [DecidableEq V] in
private theorem univ_join_eq [Fintype V] : (Finset.univ : Finset (Option V)) =
    (Finset.univ : Finset V).insertNone := by
  ext x
  cases x <;> simp

private theorem outside_full_from_feasibility [Fintype V] {k : ℕ}
    (h : ∃ T, Generator (joinOne H) k T) (x : V) :
    k ≤ (outside H Finset.univ x).card + 1 := by
  obtain ⟨T, hT⟩ := h
  have hall := generator_mono (joinOne H) (Finset.subset_univ T) hT
  rw [univ_join_eq] at hall
  exact ((generator_join_iff H).mp hall).2 x

omit [DecidableEq V] in
private theorem exists_outside_extension [Fintype V] {S : Finset V} {x : V}
    (h : (outside H S x).card < (outside H Finset.univ x).card) :
    ∃ z, z ∉ S ∧ ¬ H.Adj z x := by
  by_contra! hn
  exact (not_le_of_gt h) (Finset.card_le_card fun z hz => by
    have hza := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨by_contra fun hnS => hza (hn z hnS), hza⟩)

omit [DecidableEq V] in
private theorem card_outside_increases {S T : Finset V} (hST : S ⊆ T) {z x : V}
    (hzS : z ∉ S) (hzT : z ∈ T) (hzx : ¬ H.Adj z x) :
    (outside H S x).card + 1 ≤ (outside H T x).card := by
  classical
  rw [← Finset.card_insert_of_notMem (fun h => hzS (outside_subset H S x h))]
  exact Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_filter.mpr ⟨hzT, hzx⟩, outside_mono H hST x⟩)

/-- Repair a 4-generator by packing the two-element outside sets of deficient vertices. -/
theorem repair_four [Finite V] {S : Finset V} (hS : Generator H 4 S)
    (h : ∃ T, Generator (joinOne H) 4 T) :
    ∃ T, Generator (joinOne H) 4 T ∧
      T.card ≤ S.card + max 4 (1 + S.card / 2) := by
  let _ := Fintype.ofFinite V
  let D : Finset V := Finset.univ.filter fun x => (outside H S x).card ≤ 2
  have hD (x : V) : x ∈ D ↔ (outside H S x).card ≤ 2 := by simp [D]
  have hfull (x : V) : 3 ≤ (outside H Finset.univ x).card := by
    have := outside_full_from_feasibility H h x
    omega
  by_cases hm : 1 < D.card
  · have hp {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) :=
      deficient_pair_four H hS hne ((hD x).mp hx) ((hD y).mp hy)
    have hc (x : V) (hx : x ∈ D) : (outside H S x).card = 2 := by
      have he : 0 < (D.erase x).card := by
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp he
      obtain ⟨hyx, hyD⟩ := Finset.mem_erase.mp hy
      exact (hp hx hyD hyx.symm).1
    have hdisj : (D : Set V).PairwiseDisjoint (outside H S) := by
      intro x hx y hy hxy
      exact (hp hx hy hxy).2.2
    have hsize : D.card * 2 ≤ S.card := by
      have hb : D.biUnion (outside H S) ⊆ S := by
        intro z hz
        obtain ⟨x, _, hz⟩ := Finset.mem_biUnion.mp hz
        exact outside_subset H S x hz
      have hcard := Finset.card_le_card hb
      rwa [Finset.card_biUnion hdisj, Finset.sum_const_nat hc] at hcard
    have hex (x : V) (hx : x ∈ D) : ∃ z, z ∉ S ∧ ¬ H.Adj z x :=
      exists_outside_extension H (lt_of_lt_of_le (by rw [hc x hx]; decide) (hfull x))
    choose f hf using hex
    let R := D.attach.image fun x => f x.val x.property
    have hR : R.card ≤ D.card := Finset.card_image_le.trans (Finset.card_attach (s := D)).le
    have hsub : S ⊆ S ∪ R := Finset.subset_union_left
    refine ⟨(S ∪ R).insertNone, (generator_join_iff H).mpr
      ⟨generator_mono H hsub hS, ?_⟩, ?_⟩
    · intro x
      by_cases hx : x ∈ D
      · have hz : f x hx ∈ R :=
          Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
        have hi := card_outside_increases H hsub (hf x hx).1
          (Finset.mem_union_right S hz) (hf x hx).2
        rw [hc x hx] at hi
        omega
      · have hi := Finset.card_le_card (outside_mono H hsub x)
        rw [hD] at hx
        omega
    · have hu := Finset.card_union_le S R
      have hmax := le_max_right 4 (1 + S.card / 2)
      rw [Finset.card_insertNone]
      omega
  · by_cases hne : D.Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨R, hRx, hR⟩ := Finset.exists_subset_card_eq (hfull x)
      have hsub : S ⊆ S ∪ R := Finset.subset_union_left
      refine ⟨(S ∪ R).insertNone, (generator_join_iff H).mpr
        ⟨generator_mono H hsub hS, ?_⟩, ?_⟩
      · intro y
        by_cases hy : y = x
        · subst y
          have hRsub : R ⊆ outside H (S ∪ R) x := by
            intro z hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_right S hz,
              (Finset.mem_filter.mp (hRx hz)).2⟩
          have := Finset.card_le_card hRsub
          omega
        · have hyD : y ∉ D := fun hyD => hm (Finset.one_lt_card.mpr ⟨y, hyD, x, hx, hy⟩)
          rw [hD] at hyD
          have := Finset.card_le_card (outside_mono H hsub y)
          omega
      · have hu := Finset.card_union_le S R
        have hmax := le_max_left 4 (1 + S.card / 2)
        rw [Finset.card_insertNone]
        omega
    · refine ⟨S.insertNone, (generator_join_iff H).mpr ⟨hS, ?_⟩, ?_⟩
      · intro x
        have hx : x ∉ D := fun hx => hne ⟨x, hx⟩
        rw [hD] at hx
        omega
      · have hmax := le_max_left 4 (1 + S.card / 2)
        rw [Finset.card_insertNone]
        omega

/-- The minimum generator cardinality, with infinity when there is no generator. -/
noncomputable def adim (k : ℕ) : ℕ∞ :=
  ⨅ S : { S : Finset V // Generator H k S }, (S.val.card : ℕ∞)

theorem adim_le_card {k : ℕ} {S : Finset V} (hS : Generator H k S) :
    adim H k ≤ (S.card : ℕ∞) := by
  unfold adim
  let T : { T : Finset V // Generator H k T } := ⟨S, hS⟩
  exact iInf_le (fun U : { U : Finset V // Generator H k U } => (U.val.card : ℕ∞)) T

theorem adim_eq_card {k : ℕ} {S : Finset V} (hS : Generator H k S)
    (hmin : ∀ T, Generator H k T → S.card ≤ T.card) :
    adim H k = (S.card : ℕ∞) := by
  refine le_antisymm (adim_le_card H hS) (le_iInf fun T => ?_)
  exact_mod_cast hmin T.val T.property

theorem exists_basis {k : ℕ} (h : ∃ S, Generator H k S) :
    ∃ S, Generator H k S ∧ adim H k = (S.card : ℕ∞) := by
  classical
  let P (n : ℕ) := ∃ S, Generator H k S ∧ S.card = n
  have hex : ∃ n, P n := by
    obtain ⟨S, hS⟩ := h
    exact ⟨S.card, S, hS, rfl⟩
  obtain ⟨S, hS, hs⟩ := Nat.find_spec hex
  refine ⟨S, hS, adim_eq_card H hS ?_⟩
  intro T hT
  rw [hs]
  exact Nat.find_min' hex (show P T.card from ⟨T, hT, rfl⟩)

/-- Infeasibility is represented by the top extended natural. -/
theorem adim_eq_top_of_infeasible {k : ℕ} (h : ¬ ∃ S, Generator H k S) :
    adim H k = ⊤ := by
  have : IsEmpty { S : Finset V // Generator H k S } :=
    ⟨fun S => h ⟨S.val, S.property⟩⟩
  exact iInf_of_empty _

private theorem adim_eq_zero_of_isEmpty [IsEmpty V] (k : ℕ) : adim H k = 0 := by
  simpa only [Finset.card_empty, Nat.cast_zero] using
    adim_eq_card H (S := ∅) (k := k) (fun x => isEmptyElim x) (by simp)

private theorem adim_join_eq_zero_of_isEmpty [IsEmpty V] (k : ℕ) : adim (joinOne H) k = 0 := by
  have h : Generator (joinOne H) k ∅ := by
    intro x y hxy
    cases x with
    | some x => exact isEmptyElim x
    | none =>
      cases y with
      | some y => exact isEmptyElim y
      | none => exact (hxy rfl).elim
  simpa only [Finset.card_empty, Nat.cast_zero] using adim_eq_card (joinOne H) h (by simp)

/-- The repair bound at k = 4 before removing the maximum. -/
theorem adim_join_four_size [Finite V] (h : ∃ T, Generator (joinOne H) 4 T) :
    ∃ s u : ℕ, adim H 4 = s ∧ adim (joinOne H) 4 = u ∧
      u ≤ s + max 4 (1 + s / 2) := by
  have hold : ∃ S, Generator H 4 S := by
    obtain ⟨T, hT⟩ := h
    exact ⟨T.eraseNone, generator_of_join H hT⟩
  obtain ⟨S, hS, hs⟩ := exists_basis H hold
  obtain ⟨U, _, hu⟩ := exists_basis (joinOne H) h
  obtain ⟨T, hT, hcard⟩ := repair_four H hS h
  have hut := adim_le_card (joinOne H) hT
  rw [hu] at hut
  exact ⟨S.card, U.card, hs, hu, (by exact_mod_cast hut : U.card ≤ T.card).trans hcard⟩

private theorem basis_card_ge_of_nonempty [Finite V] [Nonempty V] {k : ℕ} (hk : 3 ≤ k)
    {S : Finset V} (hS : Generator H k S) (h : ∃ T, Generator (joinOne H) k T) :
    k ≤ S.card := by
  let _ := Fintype.ofFinite V
  obtain ⟨x⟩ := ‹Nonempty V›
  have hx := outside_full_from_feasibility H h x
  have hc := Finset.card_le_card (outside_subset H Finset.univ x)
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ : Finset V).card)
  exact (hS a b hab).trans (Finset.card_le_card (Finset.filter_subset _ _))

private theorem adim_join_four_scaled [Finite V] (h : ∃ T, Generator (joinOne H) 4 T) :
    2 * adim (joinOne H) 4 ≤ 3 * adim H 4 + 4 := by
  rcases isEmpty_or_nonempty V with he | hn
  · rw [adim_eq_zero_of_isEmpty H, adim_join_eq_zero_of_isEmpty H]
    decide
  · have hold : ∃ S, Generator H 4 S := by
      obtain ⟨T, hT⟩ := h
      exact ⟨T.eraseNone, generator_of_join H hT⟩
    obtain ⟨S, hS, hs⟩ := exists_basis H hold
    have hge := basis_card_ge_of_nonempty H (k := 4) (by decide) hS h
    obtain ⟨s, u, hs', hu, hsize⟩ := adim_join_four_size H h
    rw [hs'] at hs
    have heq : s = S.card := by exact_mod_cast hs
    have hnat : 2 * u ≤ 3 * s + 4 := by
      rw [max_def] at hsize
      split at hsize <;> omega
    rw [hs', hu]
    exact_mod_cast hnat

/-- The additive four bound holds through order eleven. -/
theorem adim_join_four_additive_of_card_le_eleven [Fintype V]
    (hn : Fintype.card V ≤ 11)
    (h : ∃ T, Generator (joinOne H) 4 T) :
    adim (joinOne H) 4 ≤ adim H 4 + 4 := by
  obtain ⟨s, u, hs, hu, hsize⟩ := adim_join_four_size H h
  obtain ⟨T, hT⟩ := h
  have hfull := adim_le_card (joinOne H) (generator_mono (joinOne H) (Finset.subset_univ T) hT)
  rw [hu, univ_join_eq, Finset.card_insertNone, Finset.card_univ] at hfull
  have huniv : u ≤ Fintype.card V + 1 := by exact_mod_cast hfull
  have hnat : u ≤ s + 4 := by
    rw [max_def] at hsize
    split at hsize <;> omega
  rw [hs, hu]
  exact_mod_cast hnat

private theorem outside_union_card_lower {k : ℕ} {S : Finset V} (hS : Generator H k S)
    {x y : V} (hxy : x ≠ y) :
    k ≤ (outside H S x ∪ outside H S y).card :=
  (hS x y hxy).trans (Finset.card_le_card (distinguishers_subset_outside_union H S x y))

/-- An overlap forces one endpoint in S and the other outside S, with no edge between them. -/
private theorem three_outside_overlap {S : Finset V} (hS : Generator H 5 S)
    {x y : V} (hxy : x ≠ y) (hx : (outside H S x).card = 3)
    (hy : (outside H S y).card = 3)
    (hoverlap : ¬ Disjoint (outside H S x) (outside H S y)) :
    ((x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)) ∧ ¬ H.Adj x y := by
  obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.mp hoverlap
  have hcount := Finset.card_union_add_card_inter (outside H S x) (outside H S y)
  have hlower := outside_union_card_lower H hS hxy
  have hzinter := Finset.mem_inter.mpr ⟨hzx, hzy⟩
  have hpos := Finset.card_pos.mpr ⟨z, hzinter⟩
  have hunion : (outside H S x ∪ outside H S y).card = 5 := by omega
  have hinter : (outside H S x ∩ outside H S y).card = 1 := by omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hinter
  have hsole {a : V} (ha : a ∈ outside H S x ∩ outside H S y) : a = z := by
    rw [hw] at ha hzinter
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hzinter).symm
  have heq := Finset.eq_of_subset_of_card_le (distinguishers_subset_outside_union H S x y)
    (hunion.le.trans (hS x y hxy))
  have hzdist : z ∈ distinguishers H S x y := by
    rw [heq]
    exact Finset.mem_union_left _ hzx
  obtain ⟨hzS, hzclass⟩ := (mem_distinguishers_iff H hxy).mp hzdist
  have hnzx := (Finset.mem_filter.mp hzx).2
  have hnzy := (Finset.mem_filter.mp hzy).2
  by_cases hzx' : z = x
  · subst z
    refine ⟨Or.inl ⟨hzS, ?_⟩, hnzy⟩
    intro hyS
    have hyx : y ∈ outside H S x := Finset.mem_filter.mpr ⟨hyS, fun h => hnzy (H.adj_symm h)⟩
    have hyy : y ∈ outside H S y := Finset.mem_filter.mpr ⟨hyS, H.irrefl⟩
    exact hxy (hsole (Finset.mem_inter.mpr ⟨hyx, hyy⟩)).symm
  · have hzy' : z = y := by
      have hnx : z ∉ H.neighborSet x := fun ha => hnzx (H.adj_symm ha)
      have hny : z ∉ H.neighborSet y := fun ha => hnzy (H.adj_symm ha)
      simpa [Set.mem_symmDiff, hzx', hnx, hny] using hzclass
    subst z
    have hxy' : ¬ H.Adj x y := fun h => hnzx (H.adj_symm h)
    refine ⟨Or.inr ⟨hzS, ?_⟩, hxy'⟩
    intro hxS
    have hxx : x ∈ outside H S x := Finset.mem_filter.mpr ⟨hxS, H.irrefl⟩
    have hxyMem : x ∈ outside H S y := Finset.mem_filter.mpr ⟨hxS, hxy'⟩
    exact hxy (hsole (Finset.mem_inter.mpr ⟨hxx, hxyMem⟩))


private theorem exists_outside_repair [Fintype V] {S : Finset V} {x : V} {m : ℕ}
    (hm : m ≤ (outside H Finset.univ x).card) :
    ∃ W : Finset V, W.card = m - (outside H S x).card ∧
      m ≤ (outside H (S ∪ W) x).card := by
  have hinter : S ∩ outside H Finset.univ x = outside H S x := by
    ext z
    simp [outside]
  have hcard : m - (outside H S x).card ≤ (outside H Finset.univ x \ S).card := by
    rw [Finset.card_sdiff, hinter]
    omega
  obtain ⟨W, hWsub, hW⟩ := Finset.exists_subset_card_eq hcard
  have hdisj : Disjoint (outside H S x) W := Finset.disjoint_left.mpr fun z hz hzW =>
    (Finset.mem_sdiff.mp (hWsub hzW)).2 (outside_subset H S x hz)
  have hsub : outside H S x ∪ W ⊆ outside H (S ∪ W) x := by
    apply Finset.union_subset (outside_mono H Finset.subset_union_left x)
    intro z hz
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_right S hz, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hWsub hz)).1).2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hW] at hle
  exact ⟨W, hW, by omega⟩

/-- Repair a 5-generator by charging disjoint size-three sets and repairing one smaller set. -/
theorem repair_five [Finite V] [Nonempty V] {S : Finset V} (hS : Generator H 5 S)
    (h : ∃ T, Generator (joinOne H) 5 T) :
    ∃ T, Generator (joinOne H) 5 T ∧ 3 * T.card ≤ 4 * S.card + 12 := by
  classical
  let _ := Fintype.ofFinite V
  let C : Finset V := Finset.univ.filter fun x =>
    (outside H S x).card = 3 ∧
      (x ∉ S ∨ ∀ y, (outside H S y).card = 3 → y ∉ S →
        Disjoint (outside H S x) (outside H S y))
  have hC (x : V) : x ∈ C ↔ (outside H S x).card = 3 ∧
      (x ∉ S ∨ ∀ y, (outside H S y).card = 3 → y ∉ S →
        Disjoint (outside H S x) (outside H S y)) := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpacking : 3 * C.card ≤ S.card := by
    have hd : (C : Set V).PairwiseDisjoint (outside H S) := by
      intro x hx y hy hxy
      obtain ⟨hxc, hxC⟩ := (hC x).mp hx
      obtain ⟨hyc, hyC⟩ := (hC y).mp hy
      by_contra hn
      rcases (three_outside_overlap H hS hxy hxc hyc hn).1 with ⟨hxS, hyS⟩ | ⟨hyS, hxS⟩
      · exact hn ((hxC.resolve_left (not_not_intro hxS)) y hyc hyS)
      · exact hn ((hyC.resolve_left (not_not_intro hyS)) x hxc hxS).symm
    have hsub : C.biUnion (outside H S) ⊆ S := by
      intro z hz
      obtain ⟨x, _, hzx⟩ := Finset.mem_biUnion.mp hz
      exact outside_subset H S x hzx
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hd, Finset.sum_const_nat fun x hx => ((hC x).mp hx).1] at hcard
    omega
  have hfull (x : V) : 4 ≤ (outside H Finset.univ x).card := by
    have := outside_full_from_feasibility H h x
    omega
  have hex (x : V) (hx : x ∈ C) : ∃ r, r ∉ S ∧ ¬ H.Adj r x ∧ (x ∉ S → r = x) := by
    by_cases hxS : x ∈ S
    · have hx3 := ((hC x).mp hx).1
      obtain ⟨r, hrS, hrx⟩ := exists_outside_extension H (S := S) (x := x) (by
        have := hfull x
        omega)
      exact ⟨r, hrS, hrx, fun hn => (hn hxS).elim⟩
    · exact ⟨x, hxS, H.irrefl, fun _ => rfl⟩
  choose f hf using hex
  let R := C.attach.image fun x => f x.val x.property
  have hRcard : R.card ≤ C.card := Finset.card_image_le.trans (Finset.card_attach (s := C)).le
  have hRep (x : V) (hx : x ∈ C) : f x hx ∈ R :=
    Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  have hRrepair (x : V) (hx : (outside H S x).card = 3) :
      4 ≤ (outside H (S ∪ R) x).card := by
    have hsub : S ⊆ S ∪ R := Finset.subset_union_left
    by_cases hxC : x ∈ C
    · have hinc := card_outside_increases H hsub (hf x hxC).1
        (Finset.mem_union_right S (hRep x hxC)) (hf x hxC).2.1
      omega
    · have hxS : x ∈ S := Classical.byContradiction fun hn => hxC ((hC x).mpr ⟨hx, Or.inl hn⟩)
      have hn : ¬ ∀ y, (outside H S y).card = 3 → y ∉ S →
          Disjoint (outside H S x) (outside H S y) :=
        fun hall => hxC ((hC x).mpr ⟨hx, Or.inr hall⟩)
      push Not at hn
      obtain ⟨y, hy, hyS, hnd⟩ := hn
      have hyC := (hC y).mpr ⟨hy, Or.inl hyS⟩
      have hxy : x ≠ y := fun heq => hyS (heq ▸ hxS)
      have hyx : ¬ H.Adj y x := fun hA =>
        (three_outside_overlap H hS hxy hx hy hnd).2 (H.adj_symm hA)
      have hyR : y ∈ R := (hf y hyC).2.2 hyS ▸ hRep y hyC
      have hinc := card_outside_increases H hsub hyS (Finset.mem_union_right S hyR) hyx
      omega
  have hW : ∃ W : Finset V,
      (∀ x, (outside H S x).card ≤ 2 → 4 ≤ (outside H (S ∪ W) x).card) ∧
      3 * (R.card + W.card + 1) ≤ S.card + 12 := by
    by_cases hsmall : ∃ x, (outside H S x).card ≤ 2
    · obtain ⟨x, hx⟩ := hsmall
      obtain ⟨W, hWcard, hWrepair⟩ := exists_outside_repair H (S := S) (hfull x)
      refine ⟨W, ?_, ?_⟩
      · intro y hy
        by_cases hxy : x = y
        · subst y
          exact hWrepair
        · have hl := outside_union_card_lower H hS hxy
          have hu := Finset.card_union_le (outside H S x) (outside H S y)
          omega
      · by_cases hx2 : (outside H S x).card = 2
        · omega
        · have hCempty : C = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro y hy
            have hy3 := ((hC y).mp hy).1
            have hxy : x ≠ y := by
              intro heq
              subst y
              omega
            have hl := outside_union_card_lower H hS hxy
            have hu := Finset.card_union_le (outside H S x) (outside H S y)
            omega
          rw [hCempty, Finset.card_empty] at hRcard
          have hs := basis_card_ge_of_nonempty H (k := 5) (by decide) hS h
          omega
    · exact ⟨∅, fun x hx => (hsmall ⟨x, hx⟩).elim, by simp; omega⟩
  obtain ⟨W, hWrepair, hbudget⟩ := hW
  let U := (S ∪ R) ∪ W
  have hSR : S ∪ R ⊆ U := Finset.subset_union_left
  have hSW : S ∪ W ⊆ U :=
    Finset.union_subset (Finset.subset_union_left.trans hSR) Finset.subset_union_right
  have hSU : S ⊆ U := Finset.subset_union_left.trans hSR
  refine ⟨U.insertNone, (generator_join_iff H).mpr ⟨generator_mono H hSU hS, ?_⟩, ?_⟩
  · intro x
    by_cases hx2 : (outside H S x).card ≤ 2
    · have hi := (hWrepair x hx2).trans (Finset.card_le_card (outside_mono H hSW x))
      omega
    · by_cases hx3 : (outside H S x).card = 3
      · have hi := (hRrepair x hx3).trans (Finset.card_le_card (outside_mono H hSR x))
        omega
      · have hi := Finset.card_le_card (outside_mono H hSU x)
        omega
  · have hu : U.card ≤ S.card + R.card + W.card :=
      (Finset.card_union_le (S ∪ R) W).trans
        (Nat.add_le_add_right (Finset.card_union_le S R) W.card)
    rw [Finset.card_insertNone]
    omega

private theorem adim_join_five_scaled [Finite V] (h : ∃ T, Generator (joinOne H) 5 T) :
    3 * adim (joinOne H) 5 ≤ 4 * adim H 5 + 12 := by
  rcases isEmpty_or_nonempty V with he | hn
  · rw [adim_eq_zero_of_isEmpty H, adim_join_eq_zero_of_isEmpty H]
    decide
  · have hold : ∃ S, Generator H 5 S := by
      obtain ⟨T, hT⟩ := h
      exact ⟨T.eraseNone, generator_of_join H hT⟩
    obtain ⟨S, hS, hs⟩ := exists_basis H hold
    obtain ⟨T, hT, hcard⟩ := repair_five H hS h
    obtain ⟨U, _, hu⟩ := exists_basis (joinOne H) h
    have hut := adim_le_card (joinOne H) hT
    rw [hu] at hut
    have hUT : U.card ≤ T.card := by exact_mod_cast hut
    have hnat : 3 * U.card ≤ 4 * S.card + 12 := by omega
    rw [hs, hu]
    exact_mod_cast hnat

/-- The two slope bounds in Remark 7.4, each under feasibility for its own value of k. -/
theorem adim_join_scaled [Finite V] :
    ((∃ T, Generator (joinOne H) 4 T) → 2 * adim (joinOne H) 4 ≤ 3 * adim H 4 + 4) ∧
    ((∃ T, Generator (joinOne H) 5 T) → 3 * adim (joinOne H) 5 ≤ 4 * adim H 5 + 12) :=
  ⟨adim_join_four_scaled H, adim_join_five_scaled H⟩

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
