import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The non-overlapping uni-domination objective and the threshold transfer
from the question in Foucaud et al., §§3 and 5 (arXiv:2611.21210v1). -/

namespace GraphDomination45946

open scoped BigOperators

section Graph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The closed neighborhood of a vertex in a finite simple graph. -/
noncomputable def closedNeighborhood (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact insert v (G.neighborFinset v)

@[simp] theorem mem_closedNeighborhood {G : SimpleGraph V} {v w : V} :
    w ∈ closedNeighborhood G v ↔ w = v ∨ G.Adj v w := by
  classical
  simp [closedNeighborhood]

/-- Distinct chosen vertices have disjoint closed neighborhoods. -/
def IsTwoPacking (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S → v ≠ w →
    Disjoint (closedNeighborhood G v) (closedNeighborhood G w)

@[simp] theorem isTwoPacking_empty (G : SimpleGraph V) : IsTwoPacking G ∅ := by
  simp [IsTwoPacking]

/-- The influence of the selected vertices, counting each neighborhood by its cardinality. -/
noncomputable def packingWeight (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ v ∈ S, (closedNeighborhood G v).card

@[simp] theorem packingWeight_empty (G : SimpleGraph V) : packingWeight G ∅ = 0 := by
  simp [packingWeight]

open Classical in
/-- For a 2-packing the influence counts exactly the covered vertices. -/
theorem packingWeight_eq_card_covered {G : SimpleGraph V} {S : Finset V} (h : IsTwoPacking G S) :
    packingWeight G S = (S.biUnion (closedNeighborhood G)).card := by
  symm
  apply Finset.card_biUnion
  intro v hv w hw hne
  exact h hv hw hne

private noncomputable def packings (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsTwoPacking G)

private theorem mem_packings {G : SimpleGraph V} {S : Finset V} :
    S ∈ packings G ↔ IsTwoPacking G S := by
  classical
  simp [packings]

/-- Foucaud et al.'s `ud*₊`: maximum influence over all 2-packings, including the empty set. -/
noncomputable def packingValue (G : SimpleGraph V) : ℕ :=
  (packings G).sup (packingWeight G)

theorem packingWeight_le_value {G : SimpleGraph V} {S : Finset V} (h : IsTwoPacking G S) :
    packingWeight G S ≤ packingValue G :=
  Finset.le_sup (mem_packings.mpr h)

theorem exists_maximizing_packing (G : SimpleGraph V) :
    ∃ S, IsTwoPacking G S ∧ packingWeight G S = packingValue G := by
  have hn : (packings G).Nonempty := ⟨∅, mem_packings.mpr (isTwoPacking_empty G)⟩
  obtain ⟨S, hs, hmax⟩ := Finset.exists_mem_eq_sup (packings G) hn (packingWeight G)
  exact ⟨S, mem_packings.mp hs, hmax.symm⟩

private theorem closedNeighborhood_sum_inl (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    closedNeighborhood (G.sum H) (Sum.inl v) =
      (closedNeighborhood G v).map Function.Embedding.inl := by
  ext (u | w) <;> simp

private theorem closedNeighborhood_sum_inr (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    closedNeighborhood (G.sum H) (Sum.inr w) =
      (closedNeighborhood H w).map Function.Embedding.inr := by
  ext (v | u) <;> simp

theorem isTwoPacking_disjSum (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Finset V) (T : Finset W) :
    IsTwoPacking (G.sum H) (S.disjSum T) ↔ IsTwoPacking G S ∧ IsTwoPacking H T := by
  constructor
  · intro h
    constructor
    · intro v hv w hw hvw
      have hd := h (v := Sum.inl v) (w := Sum.inl w) (by simpa) (by simpa) (by simpa)
      simpa only [closedNeighborhood_sum_inl, Finset.disjoint_map] using hd
    · intro v hv w hw hvw
      have hd := h (v := Sum.inr v) (w := Sum.inr w) (by simpa) (by simpa) (by simpa)
      simpa only [closedNeighborhood_sum_inr, Finset.disjoint_map] using hd
  · rintro ⟨hS, hT⟩ (v | v) hv (w | w) hw hvw
    · simpa only [closedNeighborhood_sum_inl, Finset.disjoint_map] using
        hS (v := v) (w := w) (by simpa using hv) (by simpa using hw) (by simpa using hvw)
    · rw [closedNeighborhood_sum_inl, closedNeighborhood_sum_inr]
      exact Finset.disjoint_map_inl_map_inr _ _
    · rw [closedNeighborhood_sum_inr, closedNeighborhood_sum_inl]
      exact (Finset.disjoint_map_inl_map_inr _ _).symm
    · simpa only [closedNeighborhood_sum_inr, Finset.disjoint_map] using
        hT (v := v) (w := w) (by simpa using hv) (by simpa using hw) (by simpa using hvw)

theorem packingWeight_disjSum (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Finset V) (T : Finset W) :
    packingWeight (G.sum H) (S.disjSum T) = packingWeight G S + packingWeight H T := by
  simp only [packingWeight, Finset.sum_disjSum, closedNeighborhood_sum_inl,
    closedNeighborhood_sum_inr, Finset.card_map]

theorem packingValue_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    packingValue (G.sum H) = packingValue G + packingValue H := by
  apply le_antisymm
  · obtain ⟨U, hU, hmax⟩ := exists_maximizing_packing (G.sum H)
    rw [← Finset.toLeft_disjSum_toRight (u := U)] at hU hmax
    obtain ⟨hL, hR⟩ := (isTwoPacking_disjSum G H U.toLeft U.toRight).mp hU
    rw [← hmax, packingWeight_disjSum]
    exact Nat.add_le_add (packingWeight_le_value hL) (packingWeight_le_value hR)
  · obtain ⟨S, hS, hs⟩ := exists_maximizing_packing G
    obtain ⟨T, hT, ht⟩ := exists_maximizing_packing H
    rw [← hs, ← ht, ← packingWeight_disjSum]
    exact packingWeight_le_value ((isTwoPacking_disjSum G H S T).mpr ⟨hS, hT⟩)

@[simp] theorem closedNeighborhood_bot (v : V) :
    closedNeighborhood (⊥ : SimpleGraph V) v = {v} := by
  classical
  ext w
  simp

@[simp] theorem packingValue_bot : packingValue (⊥ : SimpleGraph V) = Fintype.card V := by
  classical
  have hpack (S : Finset V) : IsTwoPacking (⊥ : SimpleGraph V) S := by
    intro v _ w _ hne
    simpa using hne
  have hweight (S : Finset V) : packingWeight (⊥ : SimpleGraph V) S = S.card := by
    simp [packingWeight]
  apply le_antisymm
  · obtain ⟨S, _, hs⟩ := exists_maximizing_packing (⊥ : SimpleGraph V)
    rw [← hs, hweight]
    exact Finset.card_le_univ S
  · simpa only [hweight, Finset.card_univ] using packingWeight_le_value (hpack Finset.univ)

@[simp] theorem packingValue_of_empty [IsEmpty V] (G : SimpleGraph V) : packingValue G = 0 := by
  obtain ⟨S, _, hs⟩ := exists_maximizing_packing G
  rw [← hs, Subsingleton.elim S ∅, packingWeight_empty]

theorem packingValue_add_isolates (G : SimpleGraph V) (t : ℕ) :
    packingValue (G.sum (⊥ : SimpleGraph (Fin t))) = packingValue G + t := by
  simp [packingValue_sum]

end Graph

section Threshold

/-- The integer cutoff in the source problem of Foucaud et al., Theorem 9. -/
noncomputable def sourceCutoff (m : ℕ) : ℕ := ⌈4 * Real.sqrt (m : ℝ)⌉₊

/-- The order expected of the classical polarity graph of order parameter `q`. -/
def polarityOrder (q : ℕ) : ℕ := q ^ 2 + q + 1

/-- The target threshold on a graph with `n` vertices. -/
noncomputable def targetThreshold (c : ℚ) (n : ℕ) : ℝ := (c : ℝ) * Real.sqrt (n : ℝ)

/-- An exact rational comparison of the integer value with the real threshold. -/
theorem threshold_le_iff_squared {c : ℚ} (hc : 0 ≤ c) (n r : ℕ) :
    targetThreshold c n ≤ (r : ℝ) ↔ c ^ 2 * (n : ℚ) ≤ (r : ℚ) ^ 2 := by
  have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hs : 0 ≤ targetThreshold c n := mul_nonneg hcR (Real.sqrt_nonneg _)
  calc
    targetThreshold c n ≤ (r : ℝ) ↔ (targetThreshold c n) ^ 2 ≤ (r : ℝ) ^ 2 :=
      (sq_le_sq₀ hs (Nat.cast_nonneg _)).symm
    _ ↔ c ^ 2 * (n : ℚ) ≤ (r : ℚ) ^ 2 := by
      rw [targetThreshold, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast Iff.rfl

/-- Clear the positive denominator in the exact comparison for `c = a/d`. -/
theorem threshold_le_iff_integer (a d n r : ℕ) (hd : 0 < d) :
    targetThreshold ((a : ℚ) / (d : ℚ)) n ≤ (r : ℝ) ↔ a ^ 2 * n ≤ d ^ 2 * r ^ 2 := by
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [threshold_le_iff_squared (by positivity), div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hdQ 2)]
  rw [mul_comm ((r : ℚ) ^ 2)]
  exact_mod_cast Iff.rfl

/-- The integer cutoff including the hypothesized polarity value and the isolates. -/
noncomputable def paddedCutoff (m q t : ℕ) : ℕ := sourceCutoff m + q + 2 + t

/-- The order of the disjoint sum with the polarity graph and the isolates. -/
def paddedOrder (m q t : ℕ) : ℕ := m + polarityOrder q + t

/-- The crossing test, expressed by an exact rational inequality after squaring. -/
noncomputable def Crosses (c : ℚ) (m q t : ℕ) : Prop :=
  c ^ 2 * (paddedOrder m q t : ℚ) ≤ (paddedCutoff m q t : ℚ) ^ 2

theorem crosses_iff_threshold {c : ℚ} (hc : 0 ≤ c) (m q t : ℕ) :
    Crosses c m q t ↔ targetThreshold c (paddedOrder m q t) ≤ (paddedCutoff m q t : ℝ) :=
  (threshold_le_iff_squared hc _ _).symm

private theorem no_crossing_at_zero {c : ℚ} (hc : 1 < c) (m q : ℕ)
    (hq : (sourceCutoff m : ℝ) + 2 < ((c : ℝ) - 1) * (q : ℝ)) :
    ¬ Crosses c m q 0 := by
  have hcR : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hqSqrt : (q : ℝ) ≤ Real.sqrt (paddedOrder m q 0 : ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    push_cast [paddedOrder, polarityOrder]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    linarith
  have hThreshold : (c : ℝ) * (q : ℝ) ≤ targetThreshold c (paddedOrder m q 0) :=
    mul_le_mul_of_nonneg_left hqSqrt (by linarith)
  rw [crosses_iff_threshold (by positivity : 0 ≤ c), not_le]
  apply lt_of_lt_of_le _ hThreshold
  push_cast [paddedCutoff]
  linarith

private theorem crossing_at_eight_mul {c : ℚ} (hc : 1 < c) (hc4 : c < 4) (m q : ℕ)
    (hq16 : 16 < q) (hq : (sourceCutoff m : ℝ) + 2 < ((c : ℝ) - 1) * (q : ℝ)) :
    Crosses c m q (8 * q) := by
  have hcR : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc4R : (c : ℝ) < 4 := by exact_mod_cast hc4
  have hq16R : (16 : ℝ) < (q : ℝ) := by exact_mod_cast hq16
  have hqPos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsource : 4 * Real.sqrt (m : ℝ) ≤ (sourceCutoff m : ℝ) := Nat.le_ceil _
  have hk : (sourceCutoff m : ℝ) < 3 * (q : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right (sub_lt_sub_right hc4R 1) hqPos
    linarith
  have hm : (m : ℝ) < (q : ℝ) ^ 2 := by
    apply (Real.sqrt_lt (Nat.cast_nonneg _) hqPos.le).mp
    linarith
  have hlinear : 9 * (q : ℝ) + 1 < (q : ℝ) ^ 2 := by
    have hmul := mul_pos (sub_pos.mpr hq16R) hqPos
    nlinarith
  have horder : (paddedOrder m q (8 * q) : ℝ) < (2 * (q : ℝ)) ^ 2 := by
    push_cast [paddedOrder, polarityOrder]
    nlinarith [sq_nonneg (q : ℝ)]
  have hsqrt : Real.sqrt (paddedOrder m q (8 * q) : ℝ) < 2 * (q : ℝ) :=
    (Real.sqrt_lt (Nat.cast_nonneg _) (by positivity)).mpr horder
  have htarget : targetThreshold c (paddedOrder m q (8 * q)) < 8 * (q : ℝ) := by
    unfold targetThreshold
    calc
      _ < (c : ℝ) * (2 * (q : ℝ)) := mul_lt_mul_of_pos_left hsqrt (by linarith)
      _ = (c : ℝ) * 2 * (q : ℝ) := by ring
      _ < 8 * (q : ℝ) := mul_lt_mul_of_pos_right (by linarith) hqPos
  rw [crosses_iff_threshold (by positivity : 0 ≤ c)]
  apply htarget.le.trans
  push_cast [paddedCutoff]
  have hk0 : (0 : ℝ) ≤ (sourceCutoff m : ℝ) := Nat.cast_nonneg _
  linarith

/-- The least crossing exists by `8*q` and its integer cutoff is exactly the
ceiling of the target threshold. No primality assumption is needed for this step. -/
theorem exists_first_crossing {c : ℚ} (hc : 1 < c) (hc4 : c < 4) (m q : ℕ)
    (hq16 : 16 < q) (hq : (sourceCutoff m : ℝ) + 2 < ((c : ℝ) - 1) * (q : ℝ)) :
    ∃ t, 0 < t ∧ t ≤ 8 * q ∧ Crosses c m q t ∧
      (∀ s < t, ¬ Crosses c m q s) ∧
      ⌈targetThreshold c (paddedOrder m q t)⌉₊ = paddedCutoff m q t := by
  classical
  have hc0 : 0 ≤ c := by positivity
  have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
  have hlast := crossing_at_eight_mul hc hc4 m q hq16 hq
  have hex : ∃ t, Crosses c m q t := ⟨8 * q, hlast⟩
  let t := Nat.find hex
  have ht : Crosses c m q t := Nat.find_spec hex
  have htBound : t ≤ 8 * q := Nat.find_min' hex hlast
  have htPos : 0 < t := Nat.pos_of_ne_zero (fun hzero =>
    no_crossing_at_zero hc m q hq (hzero ▸ ht))
  have hmin : ∀ s < t, ¬ Crosses c m q s := fun _ hs => Nat.find_min hex hs
  refine ⟨t, htPos, htBound, ht, hmin, ?_⟩
  have hbefore := hmin (t - 1) (by omega)
  rw [crosses_iff_threshold hc0, not_le] at hbefore
  have hmono : targetThreshold c (paddedOrder m q (t - 1)) ≤
      targetThreshold c (paddedOrder m q t) := by
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hcR
    exact_mod_cast (Nat.add_le_add_left (Nat.sub_le t 1) (m + polarityOrder q))
  have hpred : paddedCutoff m q (t - 1) = paddedCutoff m q t - 1 := by
    unfold paddedCutoff
    omega
  exact (Nat.ceil_eq_iff (by unfold paddedCutoff; omega)).mpr
    ⟨hpred ▸ hbefore.trans_le hmono, (crosses_iff_threshold hc0 m q t).mp ht⟩

/-- The natural source cutoff also has an exact integer comparison. -/
theorem sourceCutoff_le_iff_squared (m r : ℕ) :
    sourceCutoff m ≤ r ↔ 16 * m ≤ r ^ 2 := by
  change ⌈targetThreshold 4 m⌉₊ ≤ r ↔ _
  rw [Nat.ceil_le, threshold_le_iff_squared (by norm_num : (0 : ℚ) ≤ 4)]
  norm_num
  exact_mod_cast Iff.rfl

/-- Apply Bertrand to the larger of 16 and the floor of the rational lower bound. -/
noncomputable def primeSearchBound (c : ℚ) (m : ℕ) : ℕ :=
  max 16 ⌊((sourceCutoff m : ℚ) + 2) / (c - 1)⌋₊

theorem exists_prime_parameter {c : ℚ} (hc : 1 < c) (m : ℕ) :
    ∃ q, q.Prime ∧ primeSearchBound c m < q ∧ q ≤ 2 * primeSearchBound c m ∧
      16 < q ∧ (sourceCutoff m : ℝ) + 2 < ((c : ℝ) - 1) * (q : ℝ) := by
  let n := primeSearchBound c m
  have hn : 16 ≤ n := le_max_left _ _
  obtain ⟨q, hp, hnq, hqBound⟩ :=
    Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hq16 := hn.trans_lt hnq
  have hqFloor : ⌊((sourceCutoff m : ℚ) + 2) / (c - 1)⌋₊ < q :=
    (le_max_right _ _).trans_lt hnq
  have hcPos : (0 : ℚ) < c - 1 := sub_pos.mpr hc
  have hqDiv := (Nat.floor_lt' (by omega : q ≠ 0)).mp hqFloor
  have hqRational : (sourceCutoff m : ℚ) + 2 < (c - 1) * (q : ℚ) := by
    simpa only [mul_comm (c - 1)] using (div_lt_iff₀ hcPos).mp hqDiv
  exact ⟨q, hp, hnq, hqBound, hq16, by exact_mod_cast hqRational⟩

end Threshold

section Transfer

variable {V W : Type*} [Fintype V] [Fintype W]

theorem packingValue_padding (H : SimpleGraph V) (P : SimpleGraph W) (t : ℕ) :
    packingValue ((H.sum P).sum (⊥ : SimpleGraph (Fin t))) =
      packingValue H + packingValue P + t := by
  rw [packingValue_add_isolates, packingValue_sum]

/-- Transfer the exact threshold once the padding graph's order and value are given. -/
theorem padding_threshold_iff (H : SimpleGraph V) (P : SimpleGraph W) (c : ℚ) (q t : ℕ)
    (hOrder : Fintype.card W = polarityOrder q) (hValue : packingValue P = q + 2)
    (hceil : ⌈targetThreshold c (paddedOrder (Fintype.card V) q t)⌉₊ =
      paddedCutoff (Fintype.card V) q t) :
    let G := (H.sum P).sum (⊥ : SimpleGraph (Fin t))
    targetThreshold c (Fintype.card ((V ⊕ W) ⊕ Fin t)) ≤ (packingValue G : ℝ) ↔
      4 * Real.sqrt (Fintype.card V : ℝ) ≤ (packingValue H : ℝ) := by
  dsimp only
  have hcard : Fintype.card ((V ⊕ W) ⊕ Fin t) = paddedOrder (Fintype.card V) q t := by
    simp [paddedOrder, hOrder]
  rw [hcard, ← Nat.ceil_le, hceil, packingValue_padding, hValue]
  rw [← Nat.ceil_le]
  change sourceCutoff (Fintype.card V) + q + 2 + t ≤ packingValue H + (q + 2) + t ↔
    sourceCutoff (Fintype.card V) ≤ packingValue H
  omega

end Transfer

section PolarityGraph

open scoped LinearAlgebra.Projectivization

/-- Projective points over the prime field with `q` elements. -/
abbrev PolarityPoint (q : ℕ) [Fact q.Prime] := ℙ (ZMod q) (Fin 3 → ZMod q)

noncomputable instance (q : ℕ) [Fact q.Prime] : Fintype (PolarityPoint q) :=
  Fintype.ofFinite _

/-- The classical orthogonality polarity graph, with self-loops omitted. -/
def polarityGraph (q : ℕ) [Fact q.Prime] : SimpleGraph (PolarityPoint q) where
  Adj v w := v ≠ w ∧ v.orthogonal w
  symm := ⟨fun _ _ h => ⟨h.1.symm, Projectivization.orthogonal_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem card_polarityPoint (q : ℕ) [Fact q.Prime] :
    Fintype.card (PolarityPoint q) = polarityOrder q := by
  have hq : Nat.card (ZMod q) = q := by
    rw [← Fintype.card_eq_nat_card, ZMod.card]
  rw [Fintype.card_eq_nat_card]
  change Nat.card (ℙ (ZMod q) (Fin 3 → ZMod q)) = _
  rw [Projectivization.card_of_finrank _ _ (n := 3) (by simp), hq]
  simp [polarityOrder, Finset.sum_range_succ]
  ring

variable {V : Type*} [Fintype V]

/-- A prime in the Bertrand interval and its least crossing give the decision equivalence
for the classical polarity graph, conditional on the packing value at that prime. -/
theorem exists_polarity_padding (H : SimpleGraph V) {c : ℚ} (hc : 1 < c) (hc4 : c < 4) :
    ∃ (q : ℕ) (hp : q.Prime) (t : ℕ),
      letI : Fact q.Prime := ⟨hp⟩
      let m := Fintype.card V
      let G := (H.sum (polarityGraph q)).sum (⊥ : SimpleGraph (Fin t))
      primeSearchBound c m < q ∧ q ≤ 2 * primeSearchBound c m ∧
      0 < t ∧ t ≤ 8 * q ∧ Crosses c m q t ∧ (∀ s < t, ¬ Crosses c m q s) ∧
      ⌈targetThreshold c (Fintype.card ((V ⊕ PolarityPoint q) ⊕ Fin t))⌉₊ =
        paddedCutoff m q t ∧
      (packingValue (polarityGraph q) = q + 2 →
        (targetThreshold c (Fintype.card ((V ⊕ PolarityPoint q) ⊕ Fin t)) ≤
          (packingValue G : ℝ) ↔ 4 * Real.sqrt (m : ℝ) ≤ (packingValue H : ℝ))) := by
  let m := Fintype.card V
  obtain ⟨q, hp, hqLower, hqUpper, hq16, hq⟩ := exists_prime_parameter hc m
  obtain ⟨t, htPos, htBound, ht, htMin, hceil⟩ := exists_first_crossing hc hc4 m q hq16 hq
  let : Fact q.Prime := ⟨hp⟩
  refine ⟨q, hp, t, hqLower, hqUpper, htPos, htBound, ht, htMin, ?_, ?_⟩
  · simpa [m, paddedOrder, card_polarityPoint] using hceil
  · intro hPolarityValue
    exact padding_threshold_iff H (polarityGraph q) c q t
      (card_polarityPoint q) hPolarityValue hceil

end PolarityGraph

end GraphDomination45946
