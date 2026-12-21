/- GID: D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The seven-adjacency join excess has leading coefficient one twentieth with explicit finite bounds. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionSeven.Packing
public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionSeven.Realization
import all D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- For two off-basis vertices the common nonneighbors do not distinguish the pair. -/
private theorem off_basis_inter_bound {S : Finset V} (hS : Generator H 7 S)
    {x y : V} (hxy : x ≠ y) (hx : x ∉ S) (hy : y ∉ S) :
    7 + 2 * (outside H S x ∩ outside H S y).card ≤
      (outside H S x).card + (outside H S y).card := by
  have hdisj : Disjoint (distinguishers H S x y) (outside H S x ∩ outside H S y) := by
    refine Finset.disjoint_left.mpr fun z hz hd => ?_
    obtain ⟨hzS, hzdist⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzx, hzy⟩ := Finset.mem_inter.mp hd
    have hzx' : z ≠ x := fun h => hx (h ▸ hzS)
    have hzy' : z ≠ y := fun h => hy (h ▸ hzS)
    exact hzdist (by simp [adjDistance, hzx', hzy',
      (Finset.mem_filter.mp hzx).2, (Finset.mem_filter.mp hzy).2])
  have hsub : distinguishers H S x y ∪ (outside H S x ∩ outside H S y) ⊆
      outside H S x ∪ outside H S y :=
    Finset.union_subset (distinguishers_subset_outside_union H S x y)
      (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have hcount := Finset.card_union_add_card_inter (outside H S x) (outside H S y)
  have hsep := hS x y hxy
  omega

private theorem card_five_outside_le {S C : Finset V} (hS : Generator H 7 S)
    (hC : ∀ x ∈ C, x ∉ S ∧ (outside H S x).card = 5) :
    C.card ≤ S.card.choose 2 / 10 := by
  let pairs (x : V) := (outside H S x).powersetCard 2
  have hdisj : (C : Set V).PairwiseDisjoint pairs := by
    intro x hx y hy hxy
    obtain ⟨hxS, hx5⟩ := hC x hx
    obtain ⟨hyS, hy5⟩ := hC y hy
    have hinter : (outside H S x ∩ outside H S y).card ≤ 1 := by
      have := off_basis_inter_bound H hS hxy hxS hyS
      omega
    refine Finset.disjoint_left.mpr fun P hxP hyP => ?_
    obtain ⟨hxsub, hP⟩ := Finset.mem_powersetCard.mp hxP
    have hysub := (Finset.mem_powersetCard.mp hyP).1
    have := Finset.card_le_card (Finset.subset_inter hxsub hysub)
    omega
  have hsub : C.biUnion pairs ⊆ S.powersetCard 2 := by
    intro P hP
    obtain ⟨x, _, hxP⟩ := Finset.mem_biUnion.mp hP
    exact Finset.powersetCard_mono (outside_subset H S x) hxP
  have hpaircard (x : V) (hx : x ∈ C) : (pairs x).card = 10 := by
    change ((outside H S x).powersetCard 2).card = 10
    rw [Finset.card_powersetCard, (hC x hx).2]
    decide
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hpaircard, Finset.card_powersetCard] at hcount
  omega

private theorem card_small_outside_le {S D : Finset V} (hS : Generator H 7 S)
    (hD : ∀ x ∈ D, x ∉ S ∧ (outside H S x).card ≤ 4) :
    D.card ≤ S.card + 1 := by
  by_cases hempty : ∃ x ∈ D, (outside H S x).card = 0
  · obtain ⟨x, hx, hx0⟩ := hempty
    have hle : D.card ≤ 1 := Finset.card_le_one_iff.mpr fun {y z} hy hz => by
      have onlyX (w : V) (hw : w ∈ D) : x = w := by
        by_contra hne
        have hsep := off_basis_inter_bound H hS hne (hD x hx).1 (hD w hw).1
        have hsmall := (hD w hw).2
        omega
      exact (onlyX y hy).symm.trans (onlyX z hz)
    omega
  · have hdisj : (D : Set V).PairwiseDisjoint (outside H S) := by
      intro x hx y hy hxy
      obtain ⟨hxS, hx4⟩ := hD x hx
      obtain ⟨hyS, hy4⟩ := hD y hy
      change Disjoint (outside H S x) (outside H S y)
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have := off_basis_inter_bound H hS hxy hxS hyS
      omega
    have hsub : D.biUnion (outside H S) ⊆ S := by
      intro z hz
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hz
      exact outside_subset H S x hx
    have hcount := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hcount
    have hle : D.card ≤ ∑ x ∈ D, (outside H S x).card := by
      calc
        D.card = ∑ _x ∈ D, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
          have hn : (outside H S x).card ≠ 0 := fun h0 => hempty ⟨x, hx, h0⟩
          omega
    omega

/-- Retain the old generator, add each off-basis vertex with five nonneighbors,
and repair the basis and the smaller off-basis deficiencies with at most six
additional vertices apiece. -/
private theorem repair_seven [Finite V] {S : Finset V} (hS : Generator H 7 S)
    (hjoin : ∃ T, Generator (joinOne H) 7 T) :
    ∃ T, Generator (joinOne H) 7 T ∧
      T.card ≤ S.card + (S.card.choose 2 / 10 + 12 * S.card + 7) := by
  let _ := Fintype.ofFinite V
  let C := Finset.univ.filter fun x : V => x ∉ S ∧ (outside H S x).card = 5
  let D := Finset.univ.filter fun x : V => x ∉ S ∧ (outside H S x).card ≤ 4
  have hC (x : V) : x ∈ C ↔ x ∉ S ∧ (outside H S x).card = 5 := by simp [C]
  have hD (x : V) : x ∈ D ↔ x ∉ S ∧ (outside H S x).card ≤ 4 := by simp [D]
  have hCcard := card_five_outside_le H hS (fun x hx => (hC x).mp hx)
  have hDcard := card_small_outside_le H hS (fun x hx => (hD x).mp hx)
  have hfull (x : V) : 6 ≤ (outside H Finset.univ x).card := by
    have := outside_full_from_feasibility H hjoin x
    omega
  have hex (x : V) : ∃ W : Finset V, W.card ≤ 6 ∧
      6 ≤ (outside H (S ∪ W) x).card := by
    obtain ⟨W, hW, hrepair⟩ := exists_outside_repair H (S := S) (hfull x)
    exact ⟨W, by omega, hrepair⟩
  choose W hW using hex
  let L := S ∪ D
  let R := L.biUnion W
  let U := (S ∪ C) ∪ R
  have hSU : S ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hRcard : R.card ≤ L.card * 6 := by
    calc
      R.card ≤ ∑ x ∈ L, (W x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ L, 6 := Finset.sum_le_sum fun x _ => (hW x).1
      _ = L.card * 6 := by simp [Nat.mul_comm]
  have hLcard := Finset.card_union_le S D
  have hUcard : U.card ≤ S.card + C.card + R.card :=
    (Finset.card_union_le (S ∪ C) R).trans
      (Nat.add_le_add_right (Finset.card_union_le S C) R.card)
  refine ⟨U.insertNone, (generator_join_iff H).mpr ⟨generator_mono H hSU hS, ?_⟩, ?_⟩
  · intro x
    by_cases hxL : x ∈ L
    · have hWU : S ∪ W x ⊆ U := Finset.union_subset hSU fun z hz =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxL, hz⟩)
      have hinc := (hW x).2.trans (Finset.card_le_card (outside_mono H hWU x))
      omega
    · by_cases hxC : x ∈ C
      · obtain ⟨hxS, hx5⟩ := (hC x).mp hxC
        have hxU : x ∈ U := Finset.mem_union_left _ (Finset.mem_union_right _ hxC)
        have hinc := card_outside_increases H hSU hxS hxU (H.irrefl (v := x))
        omega
      · have hxS : x ∉ S := fun hx => hxL (Finset.mem_union_left _ hx)
        have hxD : x ∉ D := fun hx => hxL (Finset.mem_union_right _ hx)
        have hn5 : (outside H S x).card ≠ 5 := fun hx => hxC ((hC x).mpr ⟨hxS, hx⟩)
        have hn4 : ¬ (outside H S x).card ≤ 4 := fun hx => hxD ((hD x).mpr ⟨hxS, hx⟩)
        have hmono := Finset.card_le_card (outside_mono H hSU x)
        omega
  · rw [Finset.card_insertNone]
    change L.card ≤ S.card + D.card at hLcard
    omega

/-- For every finite positive-order graph with a feasible seven-generator after
the join, the join dimension is finite and its excess satisfies the stated
bound in natural numbers. -/
private theorem adim_join_seven_excess [Finite V] [Nonempty V]
    (hjoin : ∃ T, Generator (joinOne H) 7 T) {t : ℕ}
    (hbase : adim H 7 = (t : ℕ∞)) :
    ∃ u : ℕ, adim (joinOne H) 7 = (u : ℕ∞) ∧
      t ≤ u ∧ u - t ≤ t.choose 2 / 10 + 12 * t + 7 := by
  obtain ⟨U, hU, hu⟩ := exists_basis (joinOne H) hjoin
  obtain ⟨S, hS, hs⟩ := exists_basis H ⟨U.eraseNone, generator_of_join H hU⟩
  have ht : S.card = t := by exact_mod_cast hs.symm.trans hbase
  have hbase_le := adim_le_card H (generator_of_join H hU)
  rw [hbase] at hbase_le
  have htU : t ≤ U.eraseNone.card := by exact_mod_cast hbase_le
  have ht_le : t ≤ U.card := htU.trans (Finset.card_eraseNone_le U)
  obtain ⟨T, hT, hcard⟩ := repair_seven H hS hjoin
  have hjoin_le := adim_le_card (joinOne H) hT
  rw [hu] at hjoin_le
  have hUT : U.card ≤ T.card := by exact_mod_cast hjoin_le
  rw [ht] at hcard
  exact ⟨U.card, hu, ht_le, by omega⟩

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.Seven

open FivePointPacking Filter
open scoped Topology

noncomputable section
open scoped Classical

/-- Excesses of eligible finite simple graphs of positive order at budget `s`. -/
private def ExcessValues (s : ℕ) : Set ℕ∞ :=
  {e | ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (_ : DecidableEq V)
      (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    (∃ T, Generator (joinOne H) 7 T) ∧
    adim H 7 ≤ (s : ℕ∞) ∧
    adim (joinOne H) 7 - adim H 7 = e}

/-- The seven-adjacency join excess at budget `s`. -/
private noncomputable def E7 (s : ℕ) : ℕ∞ := sSup (ExcessValues s)

/-- At every budget covering the gadget vertices, the family gives the stated lower bound. -/
private theorem E7_ge_of_family {m s : ℕ} (F : Finset (Finset (Point m)))
    (hF : F.Nonempty) (h : BlockConditions (familyBlocks F)) (hbudget : 42 * m ≤ s) :
    ((F.card + 1 - 42 * m : ℕ) : ℕ∞) ≤ E7 s := by
  obtain ⟨b, hb⟩ := hF
  let : Nonempty (↥F) := ⟨⟨b, hb⟩⟩
  let : Nonempty (Vertex m (↥F)) := ⟨Sum.inr ⟨b, hb⟩⟩
  have he : adim (joinOne (realization (familyBlocks F))) 7 -
      adim (realization (familyBlocks F)) 7 ∈ ExcessValues s := by
    exact ⟨Vertex m (↥F), inferInstance, inferInstance, inferInstance,
      realization (familyBlocks F), inferInstance,
      ⟨Finset.univ.insertNone, join_generator (familyBlocks F) h⟩,
      (adim_base_le (familyBlocks F) h).trans (by exact_mod_cast hbudget), rfl⟩
  have hl := adim_excess_ge (familyBlocks F) h
  rw [Fintype.card_coe] at hl
  exact hl.trans (le_sSup he)


/-- Transport the recursive packing to the 42 vertices of each gadget. -/
private def gadgetEquiv (m : ℕ) : Fin (42 * m) ≃ Point m :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, Nat.mul_comm]) :
    Point m ≃ Fin (42 * m)).symm

private def transportedPacking (m d : ℕ) : Finset (Finset (Point m)) :=
  (packing (42 * m) d).map (Finset.mapEmbedding (gadgetEquiv m).toEmbedding).toEmbedding

private theorem card_transportedPacking (m d : ℕ) :
    (transportedPacking m d).card = (packing (42 * m) d).card := by
  simp [transportedPacking]

private theorem card_mem_transportedPacking {m d : ℕ} {L : Finset (Point m)}
    (hL : L ∈ transportedPacking m d) : L.card = 5 := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hL
  simpa using card_of_mem_packing hB

private theorem eq_of_pair_mem_transportedPacking {m d : ℕ} {L M : Finset (Point m)}
    (hL : L ∈ transportedPacking m d) (hM : M ∈ transportedPacking m d)
    {p q : Point m} (hne : p ≠ q) (hpL : p ∈ L) (hqL : q ∈ L)
    (hpM : p ∈ M) (hqM : q ∈ M) : L = M := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hL
  obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hM
  have mem_preimage (A : Finset (Fin (42 * m))) (z : Point m)
      (hz : z ∈ A.map (gadgetEquiv m).toEmbedding) : (gadgetEquiv m).symm z ∈ A := by
    obtain ⟨a, ha, haz⟩ := Finset.mem_map.mp hz
    simpa [← haz] using ha
  have hne' : (gadgetEquiv m).symm p ≠ (gadgetEquiv m).symm q :=
    fun h => hne ((gadgetEquiv m).symm.injective h)
  have hBC := eq_of_pair_mem_packing hB hC hne'
    (mem_preimage B p hpL) (mem_preimage B q hqL)
    (mem_preimage C p hpM) (mem_preimage C q hqM)
  rw [hBC]

/-- A block is usable if it has at most one point in each gadget. -/
private def GadgetSeparated {m : ℕ} (L : Finset (Point m)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p = q

private def retainedPacking (m d : ℕ) : Finset (Finset (Point m)) :=
  (transportedPacking m d).filter GadgetSeparated

private def discardedPacking (m d : ℕ) : Finset (Finset (Point m)) :=
  (transportedPacking m d).filter (fun L => ¬ GadgetSeparated L)

/-- The points in gadget i and its unordered pairs. -/
private def gadgetPoints {m : ℕ} (i : Fin m) : Finset (Point m) :=
  Finset.univ.map ⟨fun x : GadgetVertex => (i, x), fun _ _ h => congrArg Prod.snd h⟩

private def withinGadgetPairs (m : ℕ) : Finset (Finset (Point m)) :=
  Finset.univ.biUnion fun i : Fin m => (gadgetPoints i).powersetCard 2

private theorem card_withinGadgetPairs_le (m : ℕ) :
    (withinGadgetPairs m).card ≤ 861 * m := by
  calc
    (withinGadgetPairs m).card ≤ ∑ i : Fin m, ((gadgetPoints i).powersetCard 2).card :=
      Finset.card_biUnion_le
    _ = 861 * m := by
      have h (i : Fin m) : (gadgetPoints i).card = 42 := by
        simp [gadgetPoints, Fintype.card_prod]
      have hc : (42 : ℕ).choose 2 = 861 := by decide
      simp [Finset.card_powersetCard, h, hc, Nat.mul_comm]

/-- Each discarded block contains a within-gadget pair. Pair uniqueness
ensures that choosing one such pair per discarded block is injective. -/
private theorem card_discardedPacking_le (m d : ℕ) :
    (discardedPacking m d).card ≤ 861 * m := by
  have hex (L : ↥(discardedPacking m d)) :
      ∃ P : Finset (Point m), P ∈ withinGadgetPairs m ∧ P ⊆ L.val ∧ P.card = 2 := by
    have hbad := (Finset.mem_filter.mp L.property).2
    unfold GadgetSeparated at hbad
    push Not at hbad
    obtain ⟨p, hp, q, hq, hi, hne⟩ := hbad
    refine ⟨{p, q}, ?_, ?_, by simp [hne]⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨p.1, Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, by simp [hne]⟩⟩
      have hp' : p ∈ gadgetPoints p.1 := by
        exact Finset.mem_map.mpr ⟨p.2, Finset.mem_univ _, Prod.eta p⟩
      have hq' : q ∈ gadgetPoints p.1 := by
        exact Finset.mem_map.mpr ⟨q.2, Finset.mem_univ _, Prod.ext hi rfl⟩
      simpa using (Finset.insert_subset_iff.mpr ⟨hp', Finset.singleton_subset_iff.mpr hq'⟩)
    · exact Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
  choose P hP using hex
  let charge (L : ↥(discardedPacking m d)) : ↥(withinGadgetPairs m) :=
    ⟨P L, (hP L).1⟩
  have hinj : Function.Injective charge := by
    intro L M heq
    have heq' : P L = P M := congrArg Subtype.val heq
    obtain ⟨p, q, hne, hpq⟩ := Finset.card_eq_two.mp (hP L).2.2
    have hp : p ∈ P L := by simp [hpq]
    have hq : q ∈ P L := by simp [hpq]
    have hp' : p ∈ P M := heq' ▸ hp
    have hq' : q ∈ P M := heq' ▸ hq
    apply Subtype.ext
    exact eq_of_pair_mem_transportedPacking
      (Finset.mem_filter.mp L.property).1 (Finset.mem_filter.mp M.property).1 hne
      ((hP L).2.1 hp) ((hP L).2.1 hq) ((hP M).2.1 hp') ((hP M).2.1 hq')
  exact (Finset.card_le_card_of_injective hinj).trans (card_withinGadgetPairs_le m)

private theorem retainedPacking_conditions (m d : ℕ) :
    BlockConditions (familyBlocks (retainedPacking m d)) := by
  apply family_blocks_conditions
  · intro L hL
    exact card_mem_transportedPacking (Finset.mem_filter.mp hL).1
  · intro L hL M hM hLM
    apply Finset.card_le_one_iff.mpr
    intro p q hp hq
    by_contra hne
    exact hLM (eq_of_pair_mem_transportedPacking
      (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hM).1 hne
      (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1
      (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2)
  · intro L hL
    exact (Finset.mem_filter.mp hL).2

private theorem packing_card_le_retained_add (m d : ℕ) :
    (packing (42 * m) d).card ≤ (retainedPacking m d).card + 861 * m := by
  have h := Finset.card_filter_add_card_filter_not (s := transportedPacking m d) GadgetSeparated
  change (retainedPacking m d).card + (discardedPacking m d).card =
    (transportedPacking m d).card at h
  rw [card_transportedPacking] at h
  have hb := card_discardedPacking_le m d
  omega

/-- The supremum in the source's scope has a finite natural upper bound. -/
private theorem E7_upper (s : ℕ) :
    E7 s ≤ ((s.choose 2 / 10 + 12 * s + 7 : ℕ) : ℕ∞) := by
  apply sSup_le
  rintro e ⟨V, hV, hVne, hDec, H, hAdj, hjoin, hbase, rfl⟩
  obtain ⟨t, ht, hts⟩ := ENat.le_natCast_iff.mp hbase
  obtain ⟨u, hu, _htu, hbound⟩ := adim_join_seven_excess H hjoin ht
  rw [hu, ht, ← ENat.natCast_sub]
  apply ENat.natCast_le_natCast.mpr
  exact hbound.trans (by
    have hc := Nat.choose_le_choose 2 hts
    have hd := Nat.div_le_div_right (c := 10) hc
    omega)

private theorem E7_ne_top (s : ℕ) : E7 s ≠ ⊤ :=
  ne_of_lt ((E7_upper s).trans_lt (ENat.natCast_lt_top _))

private theorem E7_eq_natCast (s : ℕ) : ((E7 s).toNat : ℕ∞) = E7 s :=
  ENat.natCast_toNat (E7_ne_top s)

private theorem E7_toNat_upper (s : ℕ) :
    (E7 s).toNat ≤ s.choose 2 / 10 + 12 * s + 7 :=
  ENat.toNat_le_of_le_natCast (E7_upper s)

/-- Finite lower bound, with the charged loss, including the empty retained family. -/
private theorem packing_card_le_E7_add {m s : ℕ} (d : ℕ) (hbudget : 42 * m ≤ s) :
    (packing (42 * m) d).card ≤ (E7 s).toNat + 903 * m := by
  have hp := packing_card_le_retained_add m d
  by_cases hF : (retainedPacking m d).Nonempty
  · have hlo := E7_ge_of_family (retainedPacking m d) hF
      (retainedPacking_conditions m d) hbudget
    rw [← E7_eq_natCast s] at hlo
    have hn := ENat.natCast_le_natCast.mp hlo
    omega
  · have he : (retainedPacking m d).card = 0 := Finset.card_eq_zero.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hF)
    omega

/-- Substituting the realization into the checked depth-d packing estimate. -/
private theorem E7_finite_lower {m s : ℕ} (d : ℕ) (hbudget : 42 * m ≤ s) :
    (42 * m) * (42 * m) ≤
      20 * (E7 s).toNat + 18060 * m + 38 * d * (42 * m) +
        (42 * m) * ((42 * m) / 5^d) := by
  have hp := packing_lower_bound (42 * m) d
  have h := packing_card_le_E7_add d hbudget
  omega

/-- The natural truncation to a multiple of 42 costs at most 41 budget points. -/
private theorem floor_budget_bounds (s : ℕ) :
    42 * (s / 42) ≤ s ∧ s ≤ 42 * (s / 42) + 41 := by
  omega

/-- Natural upper bound with the leading coefficient isolated. -/
private theorem E7_upper_quadratic (s : ℕ) :
    20 * (E7 s).toNat ≤ s * s + 240 * s + 140 := by
  have hu := E7_toNat_upper s
  have hchoose : 2 * s.choose 2 ≤ s * s := by
    rw [Nat.choose_two_right]
    have h := Nat.div_mul_le_self (s * (s - 1)) 2
    have h' := Nat.mul_le_mul_left s (Nat.sub_le s 1)
    omega
  have hdiv := Nat.div_mul_le_self (s.choose 2) 10
  omega

/-- Real-valued excess, justified by the finite upper bound on E7. -/
private def E7Real (s : ℕ) : ℝ := ((E7 s).toNat : ℝ)

/-- The real excess of each eligible graph agrees with the conversion of its
natural excess: both dimensions are finite and the join dimension is larger
or equal. -/
private theorem real_excess_eq_cast {V : Type*} [Finite V] [Nonempty V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {s : ℕ}
    (hjoin : ∃ T, Generator (joinOne H) 7 T) (hbase : adim H 7 ≤ (s : ℕ∞)) :
    ((adim (joinOne H) 7 - adim H 7).toNat : ℝ) =
      ((adim (joinOne H) 7).toNat : ℝ) - ((adim H 7).toNat : ℝ) := by
  obtain ⟨t, ht, _hts⟩ := ENat.le_natCast_iff.mp hbase
  obtain ⟨u, hu, htu, _hbound⟩ := adim_join_seven_excess H hjoin ht
  rw [hu, ht, ← ENat.natCast_sub]
  simp only [ENat.toNat_natCast, Nat.cast_sub htu]

/-- The author's source-scope set, with each graph's excess computed in ℝ. -/
@[expose] def RealExcessValues (s : ℕ) : Set ℝ :=
  {e | ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (_ : DecidableEq V)
      (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    (∃ T, Generator (joinOne H) 7 T) ∧
    adim H 7 ≤ (s : ℕ∞) ∧
    ((adim (joinOne H) 7).toNat : ℝ) - ((adim H 7).toNat : ℝ) = e}

private theorem image_excessValues_eq_real (s : ℕ) :
    (fun e : ℕ∞ => (e.toNat : ℝ)) '' ExcessValues s = RealExcessValues s := by
  ext e
  constructor
  · rintro ⟨x, ⟨V, hV, hVne, hDec, H, hAdj, hjoin, hbase, hx⟩, rfl⟩
    refine ⟨V, hV, hVne, hDec, H, hAdj, hjoin, hbase, ?_⟩
    rw [← hx]
    exact (real_excess_eq_cast H hjoin hbase).symm
  · rintro ⟨V, hV, hVne, hDec, H, hAdj, hjoin, hbase, he⟩
    refine ⟨adim (joinOne H) 7 - adim H 7,
      ⟨V, hV, hVne, hDec, H, hAdj, hjoin, hbase, rfl⟩, ?_⟩
    exact (real_excess_eq_cast H hjoin hbase).trans he

/-- A nonempty excess class attains its supremum, by the finite bound. -/
private theorem E7Real_isGreatest (s : ℕ) (hne : (ExcessValues s).Nonempty) :
    IsGreatest (RealExcessValues s) (E7Real s) := by
  rw [← image_excessValues_eq_real]
  let : Nonempty ↥(ExcessValues s) := hne.to_subtype
  have hmem : E7 s ∈ ExcessValues s :=
    ENat.sSup_mem_of_nonempty_of_lt_top (lt_top_iff_ne_top.mpr (E7_ne_top s))
  refine ⟨⟨E7 s, hmem, rfl⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  have hle : e ≤ E7 s := le_sSup he
  change (e.toNat : ℝ) ≤ ((E7 s).toNat : ℝ)
  exact_mod_cast ENat.toNat_le_toNat hle (E7_ne_top s)

/-- Conversion of the bounded ENat supremum equals the real supremum over
the same graph class. -/
private theorem E7Real_eq_sSup (s : ℕ) : E7Real s = sSup (RealExcessValues s) := by
  by_cases hne : (ExcessValues s).Nonempty
  · exact (E7Real_isGreatest s hne).csSup_eq.symm
  · have he : ExcessValues s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [← image_excessValues_eq_real, he, Set.image_empty, Real.sSup_empty]
    simp [E7Real, E7, he]

private theorem E7Real_upper (s : ℕ) :
    20 * E7Real s ≤ (s : ℝ)^2 + 240 * (s : ℝ) + 140 := by
  unfold E7Real
  have h := E7_upper_quadratic s
  exact_mod_cast (show 20 * (E7 s).toNat ≤ s^2 + 240 * s + 140 by simpa [pow_two] using h)

/-- The fixed-depth lower bound, valid at every natural budget. -/
private theorem E7Real_lower (s d : ℕ) :
    (s : ℝ)^2 ≤
      20 * E7Real s + (512 + 38 * (d : ℝ)) * (s : ℝ) + (s : ℝ)^2 / (5 : ℝ)^d := by
  let m := s / 42
  let n := 42 * m
  have hn : n ≤ s := (floor_budget_bounds s).1
  have hsn : s ≤ n + 41 := (floor_budget_bounds s).2
  have hfin : n * n ≤ 20 * (E7 s).toNat + 430 * n + 38 * d * n + n * (n / 5^d) := by
    have h := E7_finite_lower d (m := m) (s := s) hn
    dsimp [n]
    omega
  have hc : (n : ℝ) * n ≤
      20 * E7Real s + 430 * (n : ℝ) + 38 * (d : ℝ) * (n : ℝ) +
        (n : ℝ) * ((n / 5^d : ℕ) : ℝ) := by
    unfold E7Real
    exact_mod_cast hfin
  have hnr : (n : ℝ) ≤ s := by exact_mod_cast hn
  have hsnr : (s : ℝ) ≤ (n : ℝ) + 41 := by exact_mod_cast hsn
  have hs0 : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hpow : 0 < (5 : ℝ)^d := by positivity
  have hfloor : ((n / 5^d : ℕ) : ℝ) ≤ (n : ℝ) / (5 : ℝ)^d := by
    apply (le_div_iff₀ hpow).mpr
    exact_mod_cast Nat.div_mul_le_self n (5^d)
  have hfloor' := hfloor.trans (div_le_div_of_nonneg_right hnr hpow.le)
  have hproduct : (n : ℝ) * ((n / 5^d : ℕ) : ℝ) ≤ (s : ℝ)^2 / (5 : ℝ)^d := by
    calc
      _ ≤ (s : ℝ) * ((s : ℝ) / (5 : ℝ)^d) :=
        mul_le_mul hnr hfloor' (Nat.cast_nonneg _) hs0
      _ = _ := by ring
  have hsquare : (s : ℝ)^2 ≤ (n : ℝ)^2 + 82 * (s : ℝ) := by
    have hmul : ((s : ℝ) - n) * ((s : ℝ) + n) ≤ 41 * (2 * (s : ℝ)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    nlinarith only [hmul]
  have hdepth : (d : ℝ) * (n : ℝ) ≤ (d : ℝ) * (s : ℝ) :=
    mul_le_mul_of_nonneg_left hnr hd0
  nlinarith only [hc, hproduct, hsquare, hnr, hdepth]

/-- At every natural budget the real supremum has a finite upper and lower bound. -/
theorem source_excess_bounds (s d : ℕ) :
    (s : ℝ)^2 ≤
      20 * sSup (RealExcessValues s) + (512 + 38 * (d : ℝ)) * (s : ℝ) +
        (s : ℝ)^2 / (5 : ℝ)^d ∧
    20 * sSup (RealExcessValues s) ≤ (s : ℝ)^2 + 240 * (s : ℝ) + 140 := by
  rw [← E7Real_eq_sSup]
  exact ⟨E7Real_lower s d, E7Real_upper s⟩

/-- The normalized upper estimate at each positive budget. -/
private theorem E7_normalized_upper {s : ℕ} (hs : 0 < s) :
    sSup (RealExcessValues s) / (s : ℝ)^2 ≤
      1 / 20 + 12 / (s : ℝ) + 7 / (s : ℝ)^2 := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hu := (source_excess_bounds s 0).2
  apply (div_le_iff₀ (pow_pos hs' 2)).mpr
  calc
    sSup (RealExcessValues s) ≤ ((s : ℝ)^2 + 240 * (s : ℝ) + 140) / 20 := by linarith
    _ = _ := by
      field_simp
      ring

/-- The normalized fixed-depth lower coefficient with a vanishing error. -/
private theorem E7_normalized_lower {s : ℕ} (d : ℕ) (hs : 0 < s) :
    (1 - (1 / 5 : ℝ)^d) / 20 - (512 + 38 * (d : ℝ)) / (20 * (s : ℝ)) ≤
      sSup (RealExcessValues s) / (s : ℝ)^2 := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hl := (source_excess_bounds s d).1
  have hp : (5 : ℝ)^d ≠ 0 := by positivity
  apply (le_div_iff₀ (pow_pos hs' 2)).mpr
  calc
    _ = ((s : ℝ)^2 - (512 + 38 * (d : ℝ)) * (s : ℝ) -
          (s : ℝ)^2 / (5 : ℝ)^d) / 20 := by
      rw [div_pow, one_pow]
      field_simp
      ring
    _ ≤ sSup (RealExcessValues s) := by linarith

/-- The two-sided finite estimate after dividing by the squared positive budget. -/
theorem source_excess_ratio_bounds {s : ℕ} (d : ℕ) (hs : 0 < s) :
    (1 - (1 / 5 : ℝ)^d) / 20 - (512 + 38 * (d : ℝ)) / (20 * (s : ℝ)) ≤
      sSup (RealExcessValues s) / (s : ℝ)^2 ∧
    sSup (RealExcessValues s) / (s : ℝ)^2 ≤
      1 / 20 + 12 / (s : ℝ) + 7 / (s : ℝ)^2 :=
  ⟨E7_normalized_lower d hs, E7_normalized_upper hs⟩

/-- The coefficients approach 1/20 as the fixed packing depth increases. -/
private theorem depth_coefficient_limit :
    Tendsto (fun d : ℕ => (1 - (1 / 5 : ℝ)^d) / 20) atTop (𝓝 (1 / 20 : ℝ)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h |>.div_const 20

/-- At each fixed depth the linear error in the lower estimate vanishes. -/
private theorem fixed_depth_lower_limit (d : ℕ) :
    Tendsto (fun s : ℕ =>
      (1 - (1 / 5 : ℝ)^d) / 20 - (512 + 38 * (d : ℝ)) / (20 * (s : ℝ)))
      atTop (𝓝 ((1 - (1 / 5 : ℝ)^d) / 20)) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat ((512 + 38 * (d : ℝ)) / 20)
  have hh : Tendsto (fun s : ℕ => (512 + 38 * (d : ℝ)) / (20 * (s : ℝ)))
      atTop (𝓝 0) := by
    simpa only [div_div] using h
  simpa only [sub_zero] using tendsto_const_nhds.sub hh

private theorem upper_estimate_limit :
    Tendsto (fun s : ℕ => (1 / 20 : ℝ) + 12 / (s : ℝ) + 7 / (s : ℝ)^2)
      atTop (𝓝 (1 / 20 : ℝ)) := by
  have h12 := tendsto_const_div_atTop_nhds_zero_nat (12 : ℝ)
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h7 : Tendsto (fun s : ℕ => (7 : ℝ) / (s : ℝ)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, div_eq_mul_inv, inv_pow]
      using (hinv.pow 2).const_mul (7 : ℝ)
  simpa only [add_zero] using (tendsto_const_nhds.add h12).add h7

/-- The author's precise seven-adjacency join excess has leading constant 1/20. -/
theorem tendsto_source_excess_ratio :
    Tendsto (fun s : ℕ => sSup (RealExcessValues s) / (s : ℝ)^2) atTop (𝓝 (1 / 20 : ℝ)) := by
  have hpos : ∀ᶠ s : ℕ in atTop, 0 < s := eventually_gt_atTop 0
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨d, hd⟩ := (depth_coefficient_limit.eventually_const_lt ha).exists
    have hlower := (fixed_depth_lower_limit d).eventually_const_lt hd
    filter_upwards [hpos, hlower] with s hs hls
    exact hls.trans_le (source_excess_ratio_bounds d hs).1
  · intro a ha
    have hupper := upper_estimate_limit.eventually_lt_const ha
    filter_upwards [hpos, hupper] with s hs hsu
    exact (source_excess_ratio_bounds 0 hs).2.trans_lt hsu

end
end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.Seven
