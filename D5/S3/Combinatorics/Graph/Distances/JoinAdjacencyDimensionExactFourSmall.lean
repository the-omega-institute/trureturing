/- GID: D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourSmall
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourSmall
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourSmall.E4_small; instance=D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourSmall.card_le_seven_of_generator; result=D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourSmall.E4_small
   digest: Finite mask bounds and tight-pair witnesses determine the feasible domain and budgets five and six. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourChecker
public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourUniform
import all D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

/-! # Small budgets for the four-adjacency excess

The graph class and budget in Remark 7.4 (Khan, Hayat and Haidar,
arXiv:2612.29991v1) are encoded by `ExcessValues`. The order bounds for
selected bases of sizes four through six use all loopless symmetric basis
rows and the compatible outside masks.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour

section Bounds

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

set_option maxRecDepth 100000 in
theorem no_generator_card_four {S : Finset V} (hcard : S.card = 4) : ¬ Generator H 4 S := by
  apply generator_excluded_by_check H (S.equivFinOfCardEq hcard).symm _
    (Function.Embedding.ofIsEmpty : Fin 0 ↪ {x : V // x ∉ S})
  intro code hcode
  exact checkRange_sound (show checkRange 4 0 0 64 = true by decide +kernel)
    (Nat.zero_le code) hcode

set_option maxRecDepth 100000 in
theorem card_le_five_of_generator [Fintype V] {S : Finset V} (hS : Generator H 4 S)
    (hcard : S.card = 5) : Fintype.card V ≤ 5 := by
  have hbound := card_outside_lt_of_check (k := 1) H hcard (fun code hcode =>
    checkRange_sound (show checkRange 5 1 0 1024 = true by decide +kernel)
      (Nat.zero_le code) hcode) hS
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem card_le_seven_of_generator [Fintype V] {S : Finset V} (hS : Generator H 4 S)
    (hcard : S.card = 6) : Fintype.card V ≤ 7 := by
  have hbound : Fintype.card V - 6 < 2 := by
    apply card_outside_lt_of_check H hcard _ hS
    intro code hcode
    -- Each block covers 1024 codes. The quotient selects the block containing code.
    have hblock : code / 1024 < 32 := by change code < 32768 at hcode; omega
    have hlo : code / 1024 * 1024 ≤ code := by omega
    have hhi : code < code / 1024 * 1024 + 1024 := by omega
    have hblocks (block : Fin 32) : checkRange 6 2 (block.val * 1024) 1024 = true := by
      fin_cases block <;> decide +kernel
    exact checkRange_sound (hblocks ⟨code / 1024, hblock⟩) hlo hhi
  omega

/-- A generator of a nonempty graph with feasible join has at least five vertices. -/
theorem basis_card_at_least_five [Fintype V] [Nonempty V] {S : Finset V}
    (hS : Generator H 4 S) (hf : ∃ T, Generator (joinOne H) 4 T) : 5 ≤ S.card := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have hout := outside_full_from_feasibility H hf x
  have hsub := Finset.card_le_card (outside_subset H Finset.univ x)
  have htwo : 1 < (Finset.univ : Finset V).card := by omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp htwo
  have hfour := (hS a b hab).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hne : S.card ≠ 4 := fun he => no_generator_card_four H he hS
  omega

private theorem join_full [Fintype V] (hf : ∃ T, Generator (joinOne H) 4 T) :
    Generator (joinOne H) 4 Finset.univ := by
  obtain ⟨T, hT⟩ := hf
  exact generator_mono (joinOne H) (Finset.subset_univ T) hT

/-- The excess from a feasible graph at a budget of at most six is at most `s - 4`. -/
theorem small_budget_upper [Fintype V] [Nonempty V] {s : ℕ} (hs : s ≤ 6)
    (hf : ∃ T, Generator (joinOne H) 4 T) (hb : adim H 4 ≤ s) :
    adim (joinOne H) 4 - adim H 4 ≤ ((s - 4 : ℕ) : ℕ∞) := by
  obtain ⟨T, hT⟩ := hf
  obtain ⟨S, hS, hdim⟩ := exists_basis H ⟨T.eraseNone, generator_of_join H hT⟩
  obtain ⟨U, _, hjoin⟩ := exists_basis (joinOne H) hf
  have hmin := basis_card_at_least_five H hS hf
  rw [hdim] at hb
  have hmax := ENat.natCast_le_natCast.mp hb
  have hfull := adim_le_card (joinOne H) (join_full H hf)
  rw [hjoin, Finset.card_univ, Fintype.card_option] at hfull
  have horder := ENat.natCast_le_natCast.mp hfull
  rw [hjoin, hdim, ← ENat.natCast_sub]
  apply ENat.natCast_le_natCast.mpr
  by_cases h5 : S.card = 5
  · have := card_le_five_of_generator H hS h5
    omega
  · have h6 : S.card = 6 := by omega
    have := card_le_seven_of_generator H hS h6
    omega

end Bounds

private def rowAdj {n : ℕ} (rows : Fin n → ℕ) (i j : Fin n) : Prop :=
  (rows i).testBit j = true

private instance {n : ℕ} (rows : Fin n → ℕ) : DecidableRel (rowAdj rows) := fun i j =>
  inferInstanceAs (Decidable ((rows i).testBit j = true))

private def graphOfRows {n : ℕ} (rows : Fin n → ℕ)
    (hs : ∀ i j, rowAdj rows i j → rowAdj rows j i) (hd : ∀ i, ¬ rowAdj rows i i) :
    SimpleGraph (Fin n) where
  Adj := rowAdj rows
  symm := ⟨hs⟩
  loopless := ⟨hd⟩

private instance {n : ℕ} (rows : Fin n → ℕ)
    (hs : ∀ i j, rowAdj rows i j → rowAdj rows j i) (hd : ∀ i, ¬ rowAdj rows i i) :
    DecidableRel (graphOfRows rows hs hd).Adj := fun i j =>
  inferInstanceAs (Decidable (rowAdj rows i j))

private instance generatorDecidable {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : Decidable (Generator H 4 S) :=
  inferInstanceAs (Decidable (∀ x y : V, x ≠ y → 4 ≤ (distinguishers H S x y).card))

private theorem tight_subset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {T : Finset V} (h : Generator H 4 T)
    {x y : V} (hxy : x ≠ y) (hcard : (distinguishers H Finset.univ x y).card = 4) :
    distinguishers H Finset.univ x y ⊆ T := by
  have hsub : distinguishers H T x y ⊆ distinguishers H Finset.univ x y :=
    Finset.filter_subset_filter _ (Finset.subset_univ T)
  have heq := Finset.eq_of_subset_of_card_le hsub (hcard.le.trans (h x y hxy))
  rw [← heq]
  exact Finset.filter_subset _ _

private theorem adim_of_tight_cover {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} (h : Generator H 4 S)
    (hcover : ∀ z ∈ S, ∃ x y : V, x ≠ y ∧
      (distinguishers H Finset.univ x y).card = 4 ∧ z ∈ distinguishers H Finset.univ x y) :
    adim H 4 = S.card := by
  apply adim_eq_card H h
  intro T hT
  apply Finset.card_le_card
  intro z hz
  obtain ⟨x, y, hxy, hc, hz'⟩ := hcover z hz
  exact tight_subset H hT hxy hc hz'

private def first (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < k

private def witnessFiveRows (i : Fin 5) : ℕ := #[12, 24, 17, 3, 6][i.val]
private def witnessSixRows (i : Fin 7) : ℕ := #[88, 104, 112, 51, 45, 30, 7][i.val]
private def witnessSevenRows (i : Fin 9) : ℕ := #[304, 208, 480, 384, 387, 133, 262, 318, 221][i.val]

def witnessFive : SimpleGraph (Fin 5) := graphOfRows witnessFiveRows (by decide) (by decide)
def witnessSix : SimpleGraph (Fin 7) := graphOfRows witnessSixRows (by decide) (by decide)
def witnessSeven : SimpleGraph (Fin 9) := graphOfRows witnessSevenRows (by decide) (by decide)

instance : DecidableRel witnessFive.Adj := inferInstanceAs (DecidableRel (rowAdj witnessFiveRows))
instance : DecidableRel witnessSix.Adj := inferInstanceAs (DecidableRel (rowAdj witnessSixRows))
instance : DecidableRel witnessSeven.Adj := inferInstanceAs (DecidableRel (rowAdj witnessSevenRows))

/-- Coverage only needs the selected tight pairs. -/
private def tightCover {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (pairs : List (V × V)) : Prop :=
  ∀ z ∈ S, pairs.any (fun (x, y) => x ≠ y ∧
    (distinguishers H Finset.univ x y).card = 4 ∧ z ∈ distinguishers H Finset.univ x y) = true

private instance {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (pairs : List (V × V)) :
    Decidable (tightCover H S pairs) := inferInstanceAs (Decidable (∀ z ∈ S, pairs.any _ = true))

private theorem adim_of_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} (h : Generator H 4 S)
    (pairs : List (V × V)) (hp : tightCover H S pairs) : adim H 4 = S.card := by
  apply adim_of_tight_cover H h
  intro z hz
  obtain ⟨⟨x, y⟩, _, hxy⟩ := List.any_eq_true.mp (hp z hz)
  exact ⟨x, y, of_decide_eq_true hxy⟩

private theorem excess_mem_of_dimensions {V : Type} [Finite V] [Nonempty V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {s t u : ℕ}
    (hf : ∃ T, Generator (joinOne H) 4 T) (ht : adim H 4 = (t : ℕ∞))
    (hu : adim (joinOne H) 4 = (u : ℕ∞)) (hs : t ≤ s) :
    ((u - t : ℕ) : ℕ∞) ∈ ExcessValues s := by
  refine ⟨V, inferInstance, inferInstance, inferInstance, H, inferInstance, hf, ?_, ?_⟩
  · exact ht ▸ ENat.natCast_le_natCast.mpr hs
  · rw [hu, ht, ENat.natCast_sub]

set_option maxRecDepth 16384 in
private theorem one_mem_excessValues {s : ℕ} (hs : 5 ≤ s) : (1 : ℕ∞) ∈ ExcessValues s := by
  have hbase : Generator witnessFive 4 (first 5 5) := by decide +kernel
  have hjoin : Generator (joinOne witnessFive) 4 Finset.univ := by decide +kernel
  refine excess_mem_of_dimensions (t := 5) (u := 6) witnessFive ⟨Finset.univ, hjoin⟩ ?_ ?_ hs
  · exact (adim_of_pairs witnessFive hbase [(0, 1), (0, 2)]
      (by decide +kernel)).trans (by decide)
  · exact (adim_of_pairs _ hjoin [(some 0, some 1), (some 0, some 2), (none, some 0)]
      (by decide +kernel)).trans (by decide)

set_option maxRecDepth 16384 in
private theorem two_mem_excessValues_six : (2 : ℕ∞) ∈ ExcessValues 6 := by
  have hbase : Generator witnessSix 4 (first 7 6) := by decide +kernel
  have hjoin : Generator (joinOne witnessSix) 4 Finset.univ := by decide +kernel
  refine excess_mem_of_dimensions (t := 6) (u := 8) witnessSix ⟨Finset.univ, hjoin⟩ ?_ ?_ le_rfl
  · exact (adim_of_pairs witnessSix hbase [(0, 1), (0, 2)]
      (by decide +kernel)).trans (by decide)
  · exact (adim_of_pairs _ hjoin [(some 0, some 1), (some 0, some 2), (none, some 3)]
      (by decide +kernel)).trans (by decide)

set_option maxRecDepth 16384 in
/-- The order-nine witness realizes excess three at budget seven. -/
theorem three_mem_excessValues_seven : (3 : ℕ∞) ∈ ExcessValues 7 := by
  have hbase : Generator witnessSeven 4 (first 9 7) := by decide +kernel
  have hjoin : Generator (joinOne witnessSeven) 4 Finset.univ := by decide +kernel
  refine excess_mem_of_dimensions (t := 7) (u := 10) witnessSeven ⟨Finset.univ, hjoin⟩ ?_ ?_ le_rfl
  · exact (adim_of_pairs witnessSeven hbase [(2, 3), (3, 4)]
      (by decide +kernel)).trans (by decide)
  · exact (adim_of_pairs _ hjoin [(some 2, some 3), (some 3, some 4), (none, some 7), (none, some 8)]
      (by decide +kernel)).trans (by decide)

/-- Remark 7.4 has a feasible nonempty graph exactly at budgets of at least five. -/
theorem excessValues_nonempty_iff {s : ℕ} : (ExcessValues s).Nonempty ↔ 5 ≤ s := by
  constructor
  · rintro ⟨_, V, _, _, _, H, _, ⟨T, hT⟩, hb, _⟩
    letI := Fintype.ofFinite V
    obtain ⟨S, hS, hdim⟩ := exists_basis H ⟨T.eraseNone, generator_of_join H hT⟩
    rw [hdim] at hb
    exact (basis_card_at_least_five H hS ⟨T, hT⟩).trans (ENat.natCast_le_natCast.mp hb)
  · intro hs
    exact ⟨1, one_mem_excessValues hs⟩

/-- The feasible maximum at budgets five and six is attained. -/
theorem excessValues_isGreatest_small {s : ℕ} (hlo : 5 ≤ s) (hhi : s ≤ 6) :
    IsGreatest (ExcessValues s) ((s - 4 : ℕ) : ℕ∞) := by
  constructor
  · have hs : s = 5 ∨ s = 6 := by omega
    rcases hs with rfl | rfl
    · exact one_mem_excessValues le_rfl
    · exact two_mem_excessValues_six
  · rintro _ ⟨V, _, _, _, H, _, hf, hb, rfl⟩
    letI := Fintype.ofFinite V
    exact small_budget_upper H hhi hf hb

/-- `E4 5 = 1` and `E4 6 = 2` in the source graph class. -/
theorem E4_small {s : ℕ} (hlo : 5 ≤ s) (hhi : s ≤ 6) :
    E4 s = ((s - 4 : ℕ) : ℕ∞) :=
  (excessValues_isGreatest_small hlo hhi).csSup_eq

/-- Combine the two small budgets with the uniform formula for budgets at least eight. -/
theorem E4_of_ne_seven {s : ℕ} (hlo : 5 ≤ s) (hseven : s ≠ 7) :
    E4 s = ((if s ≤ 6 then s - 4 else 1 + s / 2 : ℕ) : ℕ∞) := by
  by_cases h : s ≤ 6
  · rw [if_pos h, E4_small hlo h]
  · rw [if_neg h, E4_uniform (by omega)]

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour
