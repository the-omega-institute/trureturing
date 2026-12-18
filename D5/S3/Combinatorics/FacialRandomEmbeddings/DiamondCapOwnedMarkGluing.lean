/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapOwnedMarkGluing
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapOwnedMarkGluing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The literal cyclic diamond owned-mark and cap sum equals the corrected three-sector polynomial. -/

import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondMarkInventory
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Cyclic gluing of diamond owned marks

The local polynomials and single-cap correction are due to Wenlin Zhang (AlyciaBHZ).
See [the original Lean source](https://github.com/the-omega-institute/trureturing/blob/c239bf9289a7ac8e53682eab7fa88d80ceca9105/D5/S3/Combinatorics/FacialRandomEmbedding/DiamondGlobalCapZeros.lean).
-/

open scoped BigOperators

namespace DiamondCapOwnedMarkGluing

namespace CyclicFlags

open DiamondExterior DiamondDirectedJoin DiamondLiteralPartition

/-- The first position and the tail in the specified cyclic successor order. -/
private def exteriorHead {n : ℕ} (center : Fin (n + 2)) : Fin (n + 2) :=
  ⟨(center.val + 1) % (n + 2), Nat.mod_lt _ (Nat.zero_lt_succ (n + 1))⟩

private def exteriorTail {n : ℕ} (center : Fin (n + 2)) : List (Fin (n + 2)) :=
  List.ofFn fun offset : Fin n =>
    ⟨(center.val + 2 + offset.val) % (n + 2), Nat.mod_lt _ (Nat.zero_lt_succ (n + 1))⟩

/-- The cyclic order starting from the center is a permutation of the labeled positions. -/
private theorem center_exterior_positions_perm {n : ℕ} (center : Fin (n + 2)) :
    (center :: exteriorHead center :: exteriorTail center).Perm (List.finRange (n + 2)) := by
  let rotation : Equiv.Perm (Fin (n + 2)) := Equiv.addLeft center
  have rotated :
      List.ofFn rotation = center :: exteriorHead center :: exteriorTail center := by
    rw [List.ofFn_succ, List.ofFn_succ]
    congr 1
    · exact add_zero center
    · congr 1
      congr 1
      funext offset
      apply Fin.ext
      change (center.val + (offset.val + 1 + 1)) % (n + 2) = _
      congr 1
      omega
  rw [← rotated, List.ofFn_eq_map]
  exact rotation.map_finRange_perm

private def typePositions {n : ℕ} (word : Fin (n + 2) → Fin 64) (kind : Kind) :
    Finset (Fin (n + 2)) :=
  Finset.univ.filter fun pos => returnType (word pos) = kind

/-- Counting a type in the exterior removes just the contribution of the center. -/
private theorem exterior_count {n : ℕ} (word : Fin (n + 2) → Fin 64)
    (center : Fin (n + 2)) (kind : Kind) :
    ((word (exteriorHead center) :: (exteriorTail center).map word).map returnType).count kind =
      (typePositions word kind).card - (if returnType (word center) = kind then 1 else 0) := by
  let hasType : Fin (n + 2) → Prop := fun pos => returnType (word pos) = kind
  have allPositions : (List.finRange (n + 2)).toFinset = Finset.univ := by
    ext pos
    simp
  have cardCount :
      (typePositions word kind).card = List.countP hasType (List.finRange (n + 2)) := by
    simpa only [allPositions, typePositions, hasType] using
      (List.nodup_finRange (n + 2)).card_eq_countP (P := hasType)
  have totalCount :
      ((List.finRange (n + 2)).map (returnType ∘ word)).count kind =
        (typePositions word kind).card := by
    rw [List.count_eq_countP, List.countP_map, cardCount]
    rfl
  have perm := (center_exterior_positions_perm center).map (returnType ∘ word)
  have counts := perm.count_eq kind
  rw [totalCount] at counts
  simp only [List.map_cons, List.count_cons, beq_iff_eq, Function.comp_apply] at counts
  simp only [List.map_cons, List.map_map, List.count_cons, beq_iff_eq]
  omega

/-- Encoded connector type of the exterior from the two total counts. -/
private def exteriorKind {n : ℕ} (word : Fin (n + 2) → Fin 64) (center : Fin (n + 2)) : Kind :=
  encoded
    ((typePositions word 2).card - (if returnType (word center) = 2 then 1 else 0))
    ((typePositions word 1).card - (if returnType (word center) = 1 then 1 else 0))

private noncomputable def cyclicOwnedMarkCount {n : ℕ} (word : Fin (n + 2) → Fin 64)
    (center : Fin (n + 2)) : ℕ :=
  ownedMarkCount (word center)
    (rawConsWord (word (exteriorHead center)) ((exteriorTail center).map word))

/-- The literal inventory at the exterior type gives the exact physical count. -/
private theorem cyclic_ownedMarkCount_eq {n : ℕ} (word : Fin (n + 2) → Fin 64)
    (center : Fin (n + 2)) :
    cyclicOwnedMarkCount word center = ownedMarkCount (word center) (state (exteriorKind word center)) := by
  unfold cyclicOwnedMarkCount exteriorKind
  rw [ownedMarkCountExact]
  dsimp only [caps, swaps]
  rw [exterior_count, exterior_count]

/-- Every center with a cap in its exterior sees the same connector state. -/
private theorem cyclic_ownedMarkCount_of_cap_remains {n : ℕ} (word : Fin (n + 2) → Fin 64)
    (center : Fin (n + 2))
    (h : (if returnType (word center) = 2 then 1 else 0) < (typePositions word 2).card) :
    cyclicOwnedMarkCount word center = ownedMarkCount (word center) (state 2) := by
  rw [cyclic_ownedMarkCount_eq]
  simp [exteriorKind, encoded, Nat.ne_of_gt (Nat.sub_pos_of_lt h)]

private theorem cyclic_ownedMarkCount_of_two_caps {n : ℕ} (word : Fin (n + 2) → Fin 64)
    (center : Fin (n + 2)) (h : 2 ≤ (typePositions word 2).card) :
    cyclicOwnedMarkCount word center = ownedMarkCount (word center) (state 2) := by
  apply cyclic_ownedMarkCount_of_cap_remains
  split_ifs <;> omega

private theorem cyclic_ownedMarkCount_of_single_cap {n : ℕ} (word : Fin (n + 2) → Fin 64)
    (center : Fin (n + 2)) (h : (typePositions word 2).card = 1)
    (hc : returnType (word center) = 2) :
    cyclicOwnedMarkCount word center =
      ownedMarkCount (word center) (state (encoded 0 (typePositions word 1).card)) := by
  rw [cyclic_ownedMarkCount_eq]
  have distinct : (2 : Kind) ≠ 1 := by decide
  simp [exteriorKind, h, hc, distinct]

private theorem cyclic_ownedMarkCount_at_noncap_of_single_cap {n : ℕ} (word : Fin (n + 2) → Fin 64)
    (center : Fin (n + 2)) (h : (typePositions word 2).card = 1)
    (hc : returnType (word center) ≠ 2) :
    cyclicOwnedMarkCount word center = ownedMarkCount (word center) (state 2) := by
  apply cyclic_ownedMarkCount_of_cap_remains
  simp [h, hc]

private theorem cyclic_ownedMarkCount_of_zero_caps {n : ℕ} (word : Fin (n + 2) → Fin 64)
    (center : Fin (n + 2)) (h : (typePositions word 2).card = 0) :
    cyclicOwnedMarkCount word center =
      ownedMarkCount (word center) (state (encoded 0
        ((typePositions word 1).card - (if returnType (word center) = 1 then 1 else 0)))) := by
  rw [cyclic_ownedMarkCount_eq]
  simp [exteriorKind, h]

/-- Exterior type arranged by cap sector for factoring the weighted sum. -/
private def sectorExteriorKind {n : ℕ} (word : Fin (n + 2) → Fin 64)
    (center : Fin (n + 2)) : Kind :=
  if (typePositions word 2).card = 0 then
    encoded 0 ((typePositions word 1).card - (if returnType (word center) = 1 then 1 else 0))
  else if (typePositions word 2).card = 1 ∧ returnType (word center) = 2 then
    encoded 0 (typePositions word 1).card
  else
    2

private theorem cyclic_ownedMarkCount_eq_sector {n : ℕ} (word : Fin (n + 2) → Fin 64)
    (center : Fin (n + 2)) :
    cyclicOwnedMarkCount word center = ownedMarkCount (word center) (state (sectorExteriorKind word center)) := by
  by_cases noCaps : (typePositions word 2).card = 0
  · simpa [sectorExteriorKind, noCaps] using cyclic_ownedMarkCount_of_zero_caps word center noCaps
  by_cases oneCap : (typePositions word 2).card = 1
  · by_cases centerCap : returnType (word center) = 2
    · simpa [sectorExteriorKind, noCaps, oneCap, centerCap] using
        cyclic_ownedMarkCount_of_single_cap word center oneCap centerCap
    · simpa [sectorExteriorKind, noCaps, oneCap, centerCap] using
        cyclic_ownedMarkCount_at_noncap_of_single_cap word center oneCap centerCap
  have manyCaps : 2 ≤ (typePositions word 2).card := by omega
  simpa [sectorExteriorKind, noCaps, oneCap] using cyclic_ownedMarkCount_of_two_caps word center manyCaps

/-- Rewrite the original physical summand as a product of literal center weights. -/
private theorem weighted_summand_eq_sector_product (n : ℕ) (word : Fin (n + 2) → Fin 64)
    (y : ℝ) (s : ℂ) :
    (y : ℂ) ^
        (∑ center : Fin (n + 2),
          DiamondExterior.ownedMarkCount (word center)
            (DiamondExterior.rawConsWord
              (word ⟨(center.val + 1) % (n + 2), Nat.mod_lt _ (Nat.zero_lt_succ (n + 1))⟩)
              (List.ofFn fun offset : Fin n =>
                word ⟨(center.val + 2 + offset.val) % (n + 2),
                  Nat.mod_lt _ (Nat.zero_lt_succ (n + 1))⟩))) *
        s ^ (Finset.univ.filter fun center : Fin (n + 2) =>
          DiamondLiteralPartition.returnType (word center) = 2).card =
      ∏ center : Fin (n + 2),
        (y : ℂ) ^ ownedMarkCount (word center) (state (sectorExteriorKind word center)) *
          (if returnType (word center) = 2 then s else 1) := by
  have marks (center : Fin (n + 2)) :
      ownedMarkCount (word center)
        (rawConsWord (word (exteriorHead center))
          (List.ofFn fun offset : Fin n =>
            word ⟨(center.val + 2 + offset.val) % (n + 2),
              Nat.mod_lt _ (Nat.zero_lt_succ (n + 1))⟩)) =
        ownedMarkCount (word center) (state (sectorExteriorKind word center)) := by
    simpa only [cyclicOwnedMarkCount, exteriorTail, List.map_ofFn, Function.comp_def] using
      cyclic_ownedMarkCount_eq_sector word center
  change (y : ℂ) ^ (∑ center, ownedMarkCount (word center)
    (rawConsWord (word (exteriorHead center)) (List.ofFn _))) *
      s ^ (typePositions word 2).card = _
  simp_rw [marks]
  simp only [← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const, typePositions]

/-- Reduce the full physical left-hand side to the sum of sector products. -/
private theorem weighted_sum_eq_sector_products (n : ℕ) (y : ℝ) (s : ℂ) :
    (∑ word : Fin (n + 2) → Fin 64,
      (y : ℂ) ^
        (∑ center : Fin (n + 2),
          DiamondExterior.ownedMarkCount (word center)
            (DiamondExterior.rawConsWord
              (word ⟨(center.val + 1) % (n + 2), Nat.mod_lt _ (Nat.zero_lt_succ (n + 1))⟩)
              (List.ofFn fun offset : Fin n =>
                word ⟨(center.val + 2 + offset.val) % (n + 2),
                  Nat.mod_lt _ (Nat.zero_lt_succ (n + 1))⟩))) *
        s ^ (Finset.univ.filter fun center : Fin (n + 2) =>
          DiamondLiteralPartition.returnType (word center) = 2).card) =
      ∑ word : Fin (n + 2) → Fin 64,
        ∏ center : Fin (n + 2),
          (y : ℂ) ^ ownedMarkCount (word center) (state (sectorExteriorKind word center)) *
            (if returnType (word center) = 2 then s else 1) := by
  exact Finset.sum_congr rfl fun word _ => weighted_summand_eq_sector_product n word y s

/-- Group a product of literal flag weights by the full labelled return-type word. -/
private theorem sum_flags_eq_sum_return_type_words {R : Type*} [CommSemiring R] (N : ℕ)
    (A : (Fin N → Fin 3) → Fin N → Fin 64 → R) :
    (∑ f : Fin N → Fin 64, ∏ i, A (returnType ∘ f) i (f i)) =
      ∑ τ : Fin N → Fin 3, ∏ i, ∑ w ∈ Finset.univ with returnType w = τ i, A τ i w := by
  calc
    _ = ∑ τ : Fin N → Fin 3,
          ∑ f ∈ Finset.univ with returnType ∘ f = τ,
            ∏ i, A (returnType ∘ f) i (f i) :=
      (Finset.sum_fiberwise Finset.univ (fun f : Fin N → Fin 64 => returnType ∘ f)
        (fun f => ∏ i, A (returnType ∘ f) i (f i))).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      let siteFiber (i : Fin N) := Finset.univ.filter fun w => returnType w = τ i
      have wordFiber : (Finset.univ.filter fun f : Fin N → Fin 64 => returnType ∘ f = τ) =
          Fintype.piFinset siteFiber := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          siteFiber, funext_iff, Function.comp_apply]
      calc
        _ = ∑ f ∈ Finset.univ with returnType ∘ f = τ, ∏ i, A τ i (f i) := by
          refine Finset.sum_congr rfl fun f hf => ?_
          rw [(Finset.mem_filter.mp hf).2]
        _ = ∏ i, ∑ w ∈ siteFiber i, A τ i w := by
          rw [wordFiber]
          exact (Finset.prod_univ_sum siteFiber (A τ)).symm

end CyclicFlags

namespace TileWeights

open DiamondExterior DiamondDirectedJoin DiamondLiteralPartition

/-- A flag of each return type, used as a one-tile exterior. -/
private def representative : Kind → Fin 64 := ![0, 16, 2]

private theorem representative_returnType (k : Kind) :
    returnType (representative k) = k := by
  fin_cases k <;> decide

private theorem representative_kind (k : Kind) :
    encoded (caps ([representative k].map returnType))
      (swaps ([representative k].map returnType)) = k := by
  rw [List.map_singleton, representative_returnType]
  fin_cases k <;> decide

private theorem ownedMarkCount_representative (w : Fin 64) (k : Kind) :
    ownedMarkCount w (rawConsWord (representative k) []) = ownedMarkCount w (state k) := by
  simpa only [representative_kind] using ownedMarkCountExact w (representative k) []

private theorem ownedMarkCount_le_six (w : Fin 64) (k : Kind) :
    ownedMarkCount w (state k) ≤ 6 := by
  classical
  unfold ownedMarkCount
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 6)

/-- Group the flags with fixed return type by their six-probe mark multiplicity. -/
private theorem sum_tileWeights_eq_markFibers (z : ℂ) (t k : Kind) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w = t),
      z ^ ownedMarkCount w (state k)) =
    ∑ b : Fin 7, ((Finset.univ.filter fun w : Fin 64 =>
      returnType w = t ∧ ownedMarkCount w (state k) = b.val).card : ℂ) * z ^ b.val := by
  classical
  let flags := Finset.univ.filter (fun w : Fin 64 => returnType w = t)
  let marks (w : Fin 64) : Fin 7 :=
    ⟨ownedMarkCount w (state k), Nat.lt_succ_of_le (ownedMarkCount_le_six w k)⟩
  calc
    _ = ∑ b : Fin 7, ∑ w ∈ flags with marks w = b, z ^ b.val :=
      (Finset.sum_fiberwise' flags marks (fun b => z ^ b.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      have fiber :
          (flags.filter fun w => marks w = b) =
          Finset.univ.filter (fun w : Fin 64 =>
            returnType w = t ∧ ownedMarkCount w (state k) = b.val) := by
        ext w
        simp [flags, marks, Fin.ext_iff]
      rw [fiber, Finset.sum_const, nsmul_eq_mul]

private noncomputable def throughPolynomial (z : ℂ) : ℂ :=
  14 * z + 8 * z^2 + 16 * z^3 + 8 * z^6

private noncomputable def evenPolynomial (z : ℂ) : ℂ :=
  18 + 20 * z + 4 * z^2 + 4 * z^3

private noncomputable def oddPolynomial (z : ℂ) : ℂ :=
  4 + 10 * z + 16 * z^2 + 16 * z^3

private noncomputable def manyCapPolynomial (z : ℂ) : ℂ := 18 * z

private noncomputable def singleCapPolynomial (z : ℂ) : ℂ := 3 * z + 5 * z^2 + 10 * z^3

/-- The one-site polynomial for a center of return type `t` and exterior state `k`. -/
private noncomputable def tilePolynomial (z : ℂ) (t k : Kind) : ℂ :=
  if k = 2 then
    if t = 2 then manyCapPolynomial z else throughPolynomial z / 2
  else if t = 2 then
    singleCapPolynomial z
  else if t = k then
    evenPolynomial z / 2
  else
    oddPolynomial z / 2

private theorem tileWeight_eq (z : ℂ) (t k : Kind) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w = t),
      z ^ ownedMarkCount w (state k)) = tilePolynomial z t k := by
  rw [sum_tileWeights_eq_markFibers]
  have census := fun b => DiamondLiteralMarkTable.inventory_of_exterior t (representative k) [] b
  dsimp only at census
  simp only [ownedMarkCount_representative, representative_kind] at census
  simp only [census]
  fin_cases t <;> fin_cases k
  all_goals
    norm_num [tilePolynomial, throughPolynomial, evenPolynomial, oddPolynomial, manyCapPolynomial,
      singleCapPolynomial, Fin.sum_univ_succ, Fin.val_succ]
    -- Evaluate the closed natural coefficients exposed by the public census.
    conv_lhs =>
      pattern (occs := *) (↑(_ : ℕ) : ℂ)
      all_goals (arg 1; reduce)
    ring

end TileWeights

namespace TypeSum

/-- Number of positions of a given type in a type word. -/
private def typeCount {m : ℕ} (τ : Fin m → Fin 3) (kind : Fin 3) : ℕ :=
  (Finset.univ.filter fun i => τ i = kind).card

/-- Site weight with the cap coefficient fixed across cap sectors. -/
private noncomputable def capWeight (T B : ℂ) (kind : Fin 3) : ℂ :=
  if kind = 2 then B else T / 2

/-- Site weight specified by the word's cap count and switch parity. -/
private noncomputable def sectorWeight {m : ℕ} (T P O Bs Cs : ℂ)
    (τ : Fin m → Fin 3) (i : Fin m) : ℂ :=
  if typeCount τ 2 = 0 then (if Even (typeCount τ 1) then P else O) / 2
  else capWeight T (if typeCount τ 2 = 1 then Cs else Bs) (τ i)

private theorem typeCount_eq_zero_iff {m : ℕ} (τ : Fin m → Fin 3) (kind : Fin 3) :
    typeCount τ kind = 0 ↔ ∀ i, τ i ≠ kind := by
  simp [typeCount]

private theorem typeCount_eq_one_iff {m : ℕ} (τ : Fin m → Fin 3) :
    typeCount τ 2 = 1 ↔ ∃ center, ∀ i, τ i = 2 ↔ i = center := by
  rw [typeCount, Finset.card_eq_one]
  constructor
  · rintro ⟨center, h⟩
    exact ⟨center, fun i => by simpa using Finset.ext_iff.mp h i⟩
  · rintro ⟨center, h⟩
    exact ⟨center, Finset.ext fun i => by simpa using h i⟩

private theorem sum_capWeight (T B : ℂ) : (∑ kind : Fin 3, capWeight T B kind) = T + B := by
  rw [Fin.sum_univ_three]
  simp [capWeight]

private theorem all_cap_product_sum (m : ℕ) (T B : ℂ) :
    (∑ τ : Fin m → Fin 3, ∏ i, capWeight T B (τ i)) = (T + B) ^ m := by
  rw [← Fintype.sum_pow, sum_capWeight]

private theorem zero_cap_product_eq {m : ℕ} (τ : Fin m → Fin 3) (T : ℂ) :
    (∏ i, capWeight T 0 (τ i)) =
      if typeCount τ 2 = 0 then (T / 2) ^ m else 0 := by
  by_cases h : typeCount τ 2 = 0
  · have noCap := (typeCount_eq_zero_iff τ 2).mp h
    simp [capWeight, h, noCap, Finset.prod_const, div_pow]
  · have ex : ∃ i, τ i = 2 := by
      simpa [typeCount_eq_zero_iff] using h
    obtain ⟨i, hi⟩ := ex
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [capWeight, hi])

private theorem zero_cap_uniform_sum (m : ℕ) (T : ℂ) :
    (∑ τ : Fin m → Fin 3, if typeCount τ 2 = 0 then (T / 2) ^ m else 0) = T ^ m := by
  simp_rw [← zero_cap_product_eq]
  simpa using all_cap_product_sum m T 0

private noncomputable def singleCapWeight {m : ℕ} (T B : ℂ)
    (center i : Fin m) (kind : Fin 3) : ℂ :=
  if (kind = 2 ↔ i = center) then capWeight T B kind else 0

private theorem sum_singleCapWeight {m : ℕ} (T B : ℂ) (center i : Fin m) :
    (∑ kind : Fin 3, singleCapWeight T B center i kind) =
      if i = center then B else T := by
  rw [Fin.sum_univ_three]
  by_cases h : i = center <;> simp [singleCapWeight, capWeight, h]

private theorem single_cap_product_eq {m : ℕ} (T B : ℂ)
    (τ : Fin m → Fin 3) (center : Fin m) :
    (∏ i, singleCapWeight T B center i (τ i)) =
      if ∀ i, τ i = 2 ↔ i = center then ∏ i, capWeight T B (τ i) else 0 := by
  classical
  by_cases h : ∀ i, τ i = 2 ↔ i = center
  · simp [singleCapWeight, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [singleCapWeight, hi])

private theorem sum_over_single_cap_positions {m : ℕ} (T B : ℂ) (τ : Fin m → Fin 3) :
    (∑ center, ∏ i, singleCapWeight T B center i (τ i)) =
      if typeCount τ 2 = 1 then ∏ i, capWeight T B (τ i) else 0 := by
  classical
  simp_rw [single_cap_product_eq]
  by_cases h : typeCount τ 2 = 1
  · obtain ⟨center, hcenter⟩ := (typeCount_eq_one_iff τ).mp h
    rw [ite_eq_left h, Finset.sum_eq_single center]
    · simp [hcenter]
    · intro other _ hne
      have hnot : ¬∀ i, τ i = 2 ↔ i = other := by
        intro hall
        exact hne ((hcenter other).mp ((hall other).mpr rfl))
      simp [hnot]
    · simp
  · have hnot (center : Fin m) : ¬∀ i, τ i = 2 ↔ i = center :=
      fun hall => h ((typeCount_eq_one_iff τ).mpr ⟨center, hall⟩)
    simp [h, hnot]

private theorem single_cap_product_sum (m : ℕ) (T B : ℂ) :
    (∑ τ : Fin (m + 1) → Fin 3,
      if typeCount τ 2 = 1 then ∏ i, capWeight T B (τ i) else 0) =
      (↑(m + 1) : ℂ) * B * T ^ m := by
  classical
  simp_rw [← sum_over_single_cap_positions]
  rw [Finset.sum_comm]
  simp_rw [← Fintype.prod_sum, sum_singleCapWeight]
  have product (center : Fin (m + 1)) :
      (∏ i : Fin (m + 1), if i = center then B else T) = B * T ^ m := by
    rw [Fin.prod_univ_succAbove _ center]
    simp [Fin.succAbove_ne, Finset.prod_const]
  simp only [product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem typeCount_cons {m : ℕ} (head kind : Fin 3) (tail : Fin m → Fin 3) :
    typeCount (Fin.cons head tail) kind =
      (if head = kind then 1 else 0) + typeCount tail kind := by
  simp only [typeCount, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp

private theorem sum_cons {m : ℕ} (f : (Fin (m + 1) → Fin 3) → ℂ) :
    (∑ τ, f τ) = ∑ tail : Fin m → Fin 3, ∑ head : Fin 3, f (Fin.cons head tail) := by
  classical
  calc
    (∑ τ, f τ) =
        ∑ p : Fin 3 × (Fin m → Fin 3), f (Fin.cons p.1 p.2) :=
      ((Fin.consEquiv (fun _ : Fin (m + 1) => Fin 3)).sum_comp f).symm
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- A fixed first position pairs the zero-cap words of opposite switch parity. -/
private theorem zero_cap_parity_sum (m : ℕ) (P O : ℂ) :
    (∑ τ : Fin (m + 1) → Fin 3,
      if typeCount τ 2 = 0 then
        ((if Even (typeCount τ 1) then P else O) / 2) ^ (m + 1)
      else 0) = (P ^ (m + 1) + O ^ (m + 1)) / 2 := by
  classical
  rw [← zero_cap_uniform_sum (m + 1) P, ← zero_cap_uniform_sum (m + 1) O]
  simp_rw [sum_cons]
  rw [← Finset.sum_add_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro tail _
  have headOneParity : Even (1 + typeCount tail 1) ↔ ¬Even (typeCount tail 1) := by
    rw [Nat.add_comm 1, Nat.even_add_one]
  simp only [Fin.sum_univ_three, typeCount_cons]
  by_cases capFree : typeCount tail 2 = 0 <;>
    by_cases evenTail : Even (typeCount tail 1) <;>
    simp [capFree, evenTail, headOneParity] <;> ring

private theorem many_cap_product_sum (m : ℕ) (T B : ℂ) :
    (∑ τ : Fin (m + 1) → Fin 3,
      if 2 ≤ typeCount τ 2 then ∏ i, capWeight T B (τ i) else 0) =
      (T + B) ^ (m + 1) - T ^ (m + 1) - (↑(m + 1) : ℂ) * B * T ^ m := by
  classical
  have split :
      (∑ τ : Fin (m + 1) → Fin 3, ∏ i, capWeight T B (τ i)) =
        (∑ τ : Fin (m + 1) → Fin 3,
          if 2 ≤ typeCount τ 2 then ∏ i, capWeight T B (τ i) else 0) +
        (∑ τ : Fin (m + 1) → Fin 3,
          if typeCount τ 2 = 0 then (T / 2) ^ (m + 1) else 0) +
        (∑ τ : Fin (m + 1) → Fin 3,
          if typeCount τ 2 = 1 then ∏ i, capWeight T B (τ i) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    by_cases zero : typeCount τ 2 = 0
    · have noCap := (typeCount_eq_zero_iff τ 2).mp zero
      simp [zero, capWeight, noCap, Finset.prod_const, div_pow]
    by_cases one : typeCount τ 2 = 1
    · simp [one]
    have many : 2 ≤ typeCount τ 2 := by omega
    simp [zero, one, many]
  rw [all_cap_product_sum, zero_cap_uniform_sum, single_cap_product_sum] at split
  rw [split]
  ring

/-- Sum the sector products over all type words of length `n + 2`. -/
private theorem sector_product_sum (n : ℕ) (T P O Bs Cs : ℂ) :
    (∑ τ : Fin (n + 2) → Fin 3, ∏ i, sectorWeight T P O Bs Cs τ i) =
      (T + Bs) ^ (n + 2) - T ^ (n + 2) +
        ((n : ℂ) + 2) * (Cs - Bs) * T ^ (n + 1) +
        (P ^ (n + 2) + O ^ (n + 2)) / 2 := by
  classical
  have split :
      (∑ τ : Fin (n + 2) → Fin 3, ∏ i, sectorWeight T P O Bs Cs τ i) =
        (∑ τ : Fin (n + 2) → Fin 3,
          if 2 ≤ typeCount τ 2 then ∏ i, capWeight T Bs (τ i) else 0) +
        (∑ τ : Fin (n + 2) → Fin 3,
          if typeCount τ 2 = 1 then ∏ i, capWeight T Cs (τ i) else 0) +
        (∑ τ : Fin (n + 2) → Fin 3,
          if typeCount τ 2 = 0 then
            ((if Even (typeCount τ 1) then P else O) / 2) ^ (n + 2)
          else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    by_cases zero : typeCount τ 2 = 0
    · simp [zero, sectorWeight, Finset.prod_const, div_pow]
    by_cases one : typeCount τ 2 = 1
    · simp [one, sectorWeight]
    have many : 2 ≤ typeCount τ 2 := by omega
    simp [zero, one, many, sectorWeight]
  rw [split, many_cap_product_sum, single_cap_product_sum, zero_cap_parity_sum]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

end TypeSum

namespace CyclicFlags

open DiamondExterior DiamondDirectedJoin DiamondLiteralPartition
open TileWeights TypeSum

private def typeSectorExteriorKind {n : ℕ} (τ : Fin (n + 2) → Kind)
    (i : Fin (n + 2)) : Kind :=
  if typeCount τ 2 = 0 then
    encoded 0 (typeCount τ 1 - (if τ i = 1 then 1 else 0))
  else if typeCount τ 2 = 1 ∧ τ i = 2 then
    encoded 0 (typeCount τ 1)
  else
    2

private theorem encoded_zero_ne_cap (swapCount : ℕ) : encoded 0 swapCount ≠ 2 := by
  intro h
  have hval := congrArg Fin.val h
  simp [encoded] at hval
  omega

/-- In a cap-free word, removing the center gives its own exterior kind exactly at even parity. -/
private theorem encoded_without_center_eq_iff_even (swapCount : ℕ) (center : Kind)
    (noncap : center ≠ 2) (swap_pos : center = 1 → 0 < swapCount) :
    center = encoded 0 (swapCount - (if center = 1 then 1 else 0)) ↔ Even swapCount := by
  rw [Nat.even_iff]
  have hbound := center.isLt
  have hne : center.val ≠ 2 := fun h => noncap (Fin.ext h)
  have cases : center.val = 0 ∨ center.val = 1 := by omega
  rcases cases with h | h
  · have hzero : center = 0 := Fin.ext h
    subst center
    simp [encoded, Fin.ext_iff, eq_comm]
  · have hone : center = 1 := Fin.ext h
    have positive := swap_pos hone
    subst center
    rw [Fin.ext_iff]
    change 1 = (swapCount - 1) % 2 ↔ swapCount % 2 = 0
    omega

private theorem tilePolynomial_mul_marker_eq_sectorWeight {n : ℕ}
    (z s : ℂ) (τ : Fin (n + 2) → Kind) (i : Fin (n + 2)) :
    tilePolynomial z (τ i) (typeSectorExteriorKind τ i) * (if τ i = 2 then s else 1) =
      sectorWeight (throughPolynomial z) (evenPolynomial z) (oddPolynomial z)
        (manyCapPolynomial z * s) (singleCapPolynomial z * s) τ i := by
  by_cases zero : typeCount τ 2 = 0
  · have noncap := (typeCount_eq_zero_iff τ 2).mp zero i
    have swap_pos (hi : τ i = 1) : 0 < typeCount τ 1 :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have same := encoded_without_center_eq_iff_even (typeCount τ 1) (τ i) noncap swap_pos
    by_cases even : Even (typeCount τ 1) <;>
      simp [typeSectorExteriorKind, zero, tilePolynomial, encoded_zero_ne_cap,
        noncap, same, sectorWeight, even]
  by_cases one : typeCount τ 2 = 1 <;> by_cases cap : τ i = 2 <;>
    simp [typeSectorExteriorKind, zero, one, cap, tilePolynomial, encoded_zero_ne_cap,
      sectorWeight, capWeight]

private theorem sum_sector_products_eq_type_sum (n : ℕ) (z s : ℂ) :
    (∑ word : Fin (n + 2) → Fin 64, ∏ i : Fin (n + 2),
      z ^ ownedMarkCount (word i) (state (sectorExteriorKind word i)) *
        (if returnType (word i) = 2 then s else 1)) =
    ∑ τ : Fin (n + 2) → Kind, ∏ i : Fin (n + 2),
      sectorWeight (throughPolynomial z) (evenPolynomial z) (oddPolynomial z)
        (manyCapPolynomial z * s) (singleCapPolynomial z * s) τ i := by
  calc
    _ = ∑ τ : Fin (n + 2) → Kind, ∏ i : Fin (n + 2),
        ∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w = τ i),
          z ^ ownedMarkCount w (state (typeSectorExteriorKind τ i)) *
            (if τ i = 2 then s else 1) := by
      exact sum_flags_eq_sum_return_type_words (n + 2) fun τ i w =>
        z ^ ownedMarkCount w (state (typeSectorExteriorKind τ i)) * (if τ i = 2 then s else 1)
    _ = _ := by
      refine Finset.sum_congr rfl fun τ _ => Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, tileWeight_eq, tilePolynomial_mul_marker_eq_sectorWeight]

end CyclicFlags

open CyclicFlags TileWeights TypeSum in
/-- The literal cap and owned-mark sum for a labelled cyclic word of length `n + 2`,
with the ordinary cap coefficient corrected at a lone cap and the cap-free term
projected by switch parity. -/
theorem diamondCapOwnedMarkGluing (n : ℕ) (y : ℝ) (s : ℂ) :
    (∑ word : Fin (n + 2) → Fin 64,
      (y : ℂ) ^
        (∑ center : Fin (n + 2),
          DiamondExterior.ownedMarkCount (word center)
            (DiamondExterior.rawConsWord
              (word ⟨(center.val + 1) % (n + 2), Nat.mod_lt _ (Nat.zero_lt_succ (n + 1))⟩)
              (List.ofFn fun offset : Fin n =>
                word ⟨(center.val + 2 + offset.val) % (n + 2),
                  Nat.mod_lt _ (Nat.zero_lt_succ (n + 1))⟩))) *
        s ^ (Finset.univ.filter fun center : Fin (n + 2) =>
          DiamondLiteralPartition.returnType (word center) = 2).card) =
      (14*(y : ℂ) + 8*(y : ℂ)^2 + 16*(y : ℂ)^3 + 8*(y : ℂ)^6 + 18*(y : ℂ)*s)^(n+2) -
      (14*(y : ℂ) + 8*(y : ℂ)^2 + 16*(y : ℂ)^3 + 8*(y : ℂ)^6)^(n+2) +
      (n+2 : ℂ)*s*(3*(y : ℂ) + 5*(y : ℂ)^2 + 10*(y : ℂ)^3 - 18*(y : ℂ)) *
        (14*(y : ℂ) + 8*(y : ℂ)^2 + 16*(y : ℂ)^3 + 8*(y : ℂ)^6)^(n+1) +
      ((18 + 20*(y : ℂ) + 4*(y : ℂ)^2 + 4*(y : ℂ)^3)^(n+2) +
        (4 + 10*(y : ℂ) + 16*(y : ℂ)^2 + 16*(y : ℂ)^3)^(n+2))/2 := by
  rw [weighted_sum_eq_sector_products, sum_sector_products_eq_type_sum, sector_product_sum]
  unfold throughPolynomial evenPolynomial oddPolynomial manyCapPolynomial singleCapPolynomial
  ring

end DiamondCapOwnedMarkGluing
