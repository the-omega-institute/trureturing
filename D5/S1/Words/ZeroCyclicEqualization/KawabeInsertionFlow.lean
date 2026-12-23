/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeInsertionFlow
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeInsertionFlow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single insertion vector equalizes two words exactly when its aligned balance holds. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.ZeroCyclicEqualization.KawabeSourceWord
import D5.S1.Words.ZeroCyclicEqualization.KawabeResidualPotential
import Mathlib.Data.Fintype.Sigma

set_option autoImplicit false

open Finset IntegralResidual IntegralResidual.Graph
open D5.S1.Words.AssociatedMersenne.CircularWords (cycAdd cycAdd_val)
open scoped BigOperators

namespace Kawabe.CyclicGapOrder

variable {n w : ℕ}

/-- The number of inserted zeros, counted over original positions. -/
def insertionCost (x : Fin n → ℕ) : ℕ := ∑ t, x t

/-- Each original position contributes its own symbol and its inserted zeros. -/
def expandedLength (x : Fin n → ℕ) : ℕ := ∑ t, (1 + x t)

theorem expandedLength_eq (x : Fin n → ℕ) :
    expandedLength x = n + insertionCost x := by
  simp [expandedLength, insertionCost, sum_add_distrib]

/-- The output index of an original position is the total length of its preceding blocks. -/
def blockStart (x : Fin n → ℕ) (t : Fin n) : ℕ := ∑ a ∈ Iio t, (1 + x a)

theorem blockEnd_le_start (x : Fin n → ℕ) {a t : Fin n} (hat : a < t) :
    blockStart x a + (1 + x a) ≤ blockStart x t := by
  have hsub : insert a (Iio a) ⊆ Iio t := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact mem_Iio.mpr hat
    · exact mem_Iio.mpr ((mem_Iio.mp hb).trans hat)
  have h := sum_le_sum_of_subset_of_nonneg hsub (f := fun b => 1 + x b)
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp)] at h
  simpa [blockStart, add_comm] using h

theorem blockEnd_le_length (x : Fin n → ℕ) (t : Fin n) :
    blockStart x t + (1 + x t) ≤ expandedLength x := by
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ (insert t (Iio t)))
    (f := fun b => 1 + x b) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp)] at h
  simpa [blockStart, expandedLength, add_comm] using h

/-- Address an expanded position by its original position and within-block index. -/
def expandedAddress (x : Fin n → ℕ) (a : Σ t, Fin (1 + x t)) : Fin (expandedLength x) :=
  ⟨blockStart x a.1 + a.2.val, by
    have h := blockEnd_le_length x a.1
    have h' := a.2.isLt
    omega⟩

theorem expandedAddress_injective (x : Fin n → ℕ) :
    Function.Injective (expandedAddress x) := by
  intro ⟨a, i⟩ ⟨b, j⟩ h
  have he : blockStart x a + i.val = blockStart x b + j.val := congrArg Fin.val h
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hb := blockEnd_le_start x hab
    have hi := i.isLt
    omega
  · have hij : i = j := Fin.ext (by omega)
    subst j
    rfl
  · have hb := blockEnd_le_start x hba
    have hj := j.isLt
    omega

theorem expandedAddress_bijective (x : Fin n → ℕ) :
    Function.Bijective (expandedAddress x) := by
  have hc : Fintype.card (Σ t, Fin (1 + x t)) = Fintype.card (Fin (expandedLength x)) := by
    rw [Fintype.card_fin]
    exact Fintype.card_sigma.trans (sum_congr rfl (fun t _ => Fintype.card_fin (1 + x t)))
  exact ⟨expandedAddress_injective x,
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hc)).mp
      (expandedAddress_injective x)⟩

/-- Expanded addresses form a partition into consecutive blocks in original order. -/
noncomputable def expandedEquiv (x : Fin n → ℕ) :
    (Σ t, Fin (1 + x t)) ≃ Fin (expandedLength x) :=
  Equiv.ofBijective (expandedAddress x) (expandedAddress_bijective x)

/-- Replace each symbol by that symbol followed by its prescribed zeros. -/
noncomputable def insertZeros (u : Fin n → Bool) (x : Fin n → ℕ) :
    Fin (expandedLength x) → Bool := fun s =>
  let a := (expandedEquiv x).symm s
  if a.2.val = 0 then u a.1 else false

theorem insertZeros_at_address (u : Fin n → Bool) (x : Fin n → ℕ) (t : Fin n)
    (j : Fin (1 + x t)) :
    insertZeros u x (expandedAddress x ⟨t, j⟩) = if j.val = 0 then u t else false := by
  change insertZeros u x (expandedEquiv x ⟨t, j⟩) = _
  unfold insertZeros
  rw [(expandedEquiv x).symm_apply_apply]

/-- The original position in the expanded word. -/
def originalAddress (x : Fin n → ℕ) (t : Fin n) : Fin (expandedLength x) :=
  expandedAddress x ⟨t, ⟨0, by omega⟩⟩

theorem originalAddress_le_address_iff (x : Fin n → ℕ) (a t : Fin n) (j : Fin (1 + x t)) :
    originalAddress x a ≤ expandedAddress x ⟨t, j⟩ ↔ a ≤ t := by
  have hj := j.isLt
  change blockStart x a + 0 ≤ blockStart x t + j.val ↔ a ≤ t
  constructor
  · intro h
    by_contra h'
    have hs := blockEnd_le_start x (lt_of_not_ge h')
    omega
  · intro h
    rcases h.lt_or_eq with ht | rfl
    · have hs := blockEnd_le_start x ht
      omega
    · omega

theorem originalAddress_strictMono (x : Fin n → ℕ) : StrictMono (originalAddress x) := by
  intro a b h
  exact lt_of_not_ge (fun he =>
    h.not_ge ((originalAddress_le_address_iff x b a ⟨0, by omega⟩).mp he))

theorem insertZeros_at_original (u : Fin n → Bool) (x : Fin n → ℕ) (t : Fin n) :
    insertZeros u x (originalAddress x t) = u t := by
  simp [originalAddress, insertZeros_at_address]

theorem insertZeros_true_iff (u : Fin n → Bool) (x : Fin n → ℕ)
    (s : Fin (expandedLength x)) :
    insertZeros u x s = true ↔ ∃ t, u t = true ∧ originalAddress x t = s := by
  constructor
  · intro h
    obtain ⟨⟨t, j⟩, rfl⟩ := (expandedAddress_bijective x).2 s
    rw [insertZeros_at_address] at h
    by_cases hj : j.val = 0
    · have he : j = ⟨0, by omega⟩ := Fin.ext hj
      exact ⟨t, by simpa [hj] using h, by rw [he]; rfl⟩
    · simp [hj] at h
  · rintro ⟨t, ht, rfl⟩
    rwa [insertZeros_at_original]

theorem weight_insertZeros (u : Fin n → Bool) (x : Fin n → ℕ) :
    weight (insertZeros u x) = weight u := by
  symm
  unfold weight
  apply card_bij (fun t _ => originalAddress x t)
  · simp [insertZeros_at_original]
  · exact fun _ _ _ _ h => (originalAddress_strictMono x).injective h
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨t, ht, rfl⟩ := (insertZeros_true_iff u x s).mp hs
    exact ⟨t, by simp [ht], rfl⟩

theorem oneAt_insertZeros {u : Fin n → Bool} (hu : weight u = w)
    (x : Fin n → ℕ) (i : Fin w) :
    oneAt ((weight_insertZeros u x).trans hu) i = originalAddress x (oneAt hu i) := by
  have he : (fun j => originalAddress x (oneAt hu j)) =
      oneAt ((weight_insertZeros u x).trans hu) := by
    apply orderEmbOfFin_unique
    · intro j
      simp [ones, insertZeros_at_original, oneAt_bit]
    · exact (originalAddress_strictMono x).comp (oneAt hu).strictMono
  exact (congrFun he i).symm

theorem prefixCount_insertZeros {u : Fin n → Bool} (x : Fin n → ℕ)
    (t : Fin n) (j : Fin (1 + x t)) :
    prefixCount (insertZeros u x) (expandedAddress x ⟨t, j⟩) = prefixCount u t := by
  rw [prefixCount_eq_count_indices (weight_insertZeros u x),
    prefixCount_eq_count_indices (u := u) rfl]
  simp_rw [oneAt_insertZeros, originalAddress_le_address_iff]

theorem gapIndex_insertZeros [NeZero w] (u : Fin n → Bool) (x : Fin n → ℕ)
    (t : Fin n) (j : Fin (1 + x t)) :
    gapIndex w (insertZeros u x) (expandedAddress x ⟨t, j⟩) = gapIndex w u t := by
  simp [gapIndex, prefixCount_insertZeros]

/-- The insertion mass in a given original gap block. -/
def insertedGap [NeZero w] (u : Fin n → Bool) (x : Fin n → ℕ) (i : Fin w) : ℕ :=
  ∑ t ∈ gapBlock w u i, x t

/-- Insertion expands each gap by the sum after its original positions, including its initial one. -/
theorem gapZeros_insertZeros [NeZero w] {u : Fin n → Bool} (hu : weight u = w)
    (x : Fin n → ℕ) (i : Fin w) :
    gapZeros w (insertZeros u x) i = gapZeros w u i + insertedGap u x i := by
  have hS : gapBlock w (insertZeros u x) i =
      ((gapBlock w u i).sigma fun t => (univ : Finset (Fin (1 + x t)))).map
        (expandedEquiv x).toEmbedding := by
    ext s
    obtain ⟨⟨t, j⟩, rfl⟩ := (expandedEquiv x).surjective s
    have hgap := gapIndex_insertZeros (w := w) u x t j
    change gapIndex w (insertZeros u x) (expandedEquiv x ⟨t, j⟩) = gapIndex w u t at hgap
    simp [gapBlock, hgap]
  have hc := congrArg card hS
  rw [card_map, card_sigma, gapBlock_card ((weight_insertZeros u x).trans hu)] at hc
  simp only [card_univ, Fintype.card_fin, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hc
  -- The sum of the ones counts the original block.
  have hblock := gapBlock_card hu i
  change 1 + gapZeros w (insertZeros u x) i = (gapBlock w u i).card +
      ∑ j ∈ gapBlock w u i, x j at hc
  unfold insertedGap
  omega

/-- A cyclic rotation of the literal expanded word. This convention includes the empty word. -/
def Equalizes (u v : Fin n → Bool) (x : Fin n → ℕ) : Prop :=
  ∃ s : ℕ, ∀ t, insertZeros v x (cycAdd t s) = insertZeros u x t

/-- The original graph of the prior flow development, at paper alignment `r`. -/
def alignedGraph (w : ℕ) [NeZero w] (u v : Fin n → Bool) (r : Fin w) :
    Graph (Fin w) (Fin n) :=
  positionGraph w u v (-r).val

theorem alignedGraph_tail [NeZero w] (u v : Fin n → Bool) (r : Fin w) (t : Fin n) :
    (alignedGraph w u v r).tail t = gapIndex w v t - r := by
  change cycAdd (gapIndex w v t) (-r).val = _
  rw [cycAdd_eq_add, sub_eq_add_neg]

/-- Signed demand is the second word's aligned gap minus the first word's gap. -/
def alignedDemand [NeZero w] (u v : Fin n → Bool) (r : Fin w) (i : Fin w) : ℤ :=
  (gapZeros w v (i + r) : ℤ) - gapZeros w u i

theorem insertionCost_eq_flow_cost (x : Fin n → ℕ) :
    cost (fun t => (x t : ℤ)) = (insertionCost x : ℤ) := by
  simp [cost, insertionCost]

/-- Kawabe Lemma 3.2 at every paper offset, with edges indexed by original position. -/
theorem alignedGaps_iff_feasible [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) (r : Fin w) (x : Fin n → ℕ) :
    (∀ i, gapZeros w (insertZeros u x) i = gapZeros w (insertZeros v x) (i + r)) ↔
      (alignedGraph w u v r).Feasible (alignedDemand u v r) (fun t => (x t : ℤ)) := by
  have ht (t : Fin n) (i : Fin w) :
      (alignedGraph w u v r).tail t = i ↔ gapIndex w v t = i + r := by
    rw [alignedGraph_tail, sub_eq_iff_eq_add]
  have hbal (i : Fin w) :
      (alignedGraph w u v r).balance (fun t => (x t : ℤ)) i =
        (insertedGap u x i : ℤ) - insertedGap v x (i + r) := by
    simp only [Graph.balance, ht, insertedGap, gapBlock, Nat.cast_sum]
    rfl
  rw [Graph.Feasible, and_iff_right (fun _ => Int.natCast_nonneg _), funext_iff]
  simp_rw [hbal, alignedDemand, gapZeros_insertZeros hu, gapZeros_insertZeros hv]
  exact forall_congr' (fun i => by omega)

theorem equalizes_iff_feasible [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) (x : Fin n → ℕ) :
    Equalizes u v x ↔ ∃ r : Fin w,
      (alignedGraph w u v r).Feasible (alignedDemand u v r) (fun t => (x t : ℤ)) := by
  have hwle : w ≤ n := hu ▸ (card_le_univ (ones u)).trans_eq (Fintype.card_fin _)
  have hn : 0 < expandedLength x := by
    rw [expandedLength_eq]
    have := NeZero.pos w
    omega
  have : NeZero (expandedLength x) := ⟨Nat.ne_of_gt hn⟩
  have hr : Equalizes u v x ↔ ∃ s, RotationBy (insertZeros u x) (insertZeros v x) s := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨Fin.ofNat _ k, fun t => ?_⟩
      have h : t + Fin.ofNat _ k = cycAdd t k := by
        apply Fin.ext
        simp [Fin.add_def, cycAdd_val, Nat.add_mod_mod]
      exact h ▸ hk t
    · rintro ⟨s, hs⟩
      exact ⟨s.val, fun t => by rw [cycAdd_eq_add, hs]⟩
  rw [hr, rotation_iff_gapZeros ((weight_insertZeros u x).trans hu)
    ((weight_insertZeros v x).trans hv)]
  exact exists_congr (fun r => alignedGaps_iff_feasible hu hv r x)

/-- The full attainable cost sets coincide, with no feasible vector supplied by an infeasible offset. -/
theorem attainableCost_iff_integral_flow [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) (c : ℕ) :
    (∃ x, Equalizes u v x ∧ insertionCost x = c) ↔
      ∃ (r : Fin w) (f : Fin n → ℤ),
        (alignedGraph w u v r).Feasible (alignedDemand u v r) f ∧ cost f = (c : ℤ) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := (equalizes_iff_feasible hu hv x).mp hx
    exact ⟨r, _, hr, insertionCost_eq_flow_cost x⟩
  · rintro ⟨r, f, hf, hc⟩
    let x (t : Fin n) := (f t).toNat
    have he : (fun t => (x t : ℤ)) = f := funext (fun t => Int.toNat_of_nonneg (hf.1 t))
    refine ⟨x, (equalizes_iff_feasible hu hv x).mpr ⟨r, he.symm ▸ hf⟩, ?_⟩
    exact_mod_cast (insertionCost_eq_flow_cost x).symm.trans (he.symm ▸ hc)

/-- Zero demand sum holds at every offset. -/
theorem alignedDemand_sum [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) (r : Fin w) :
    ∑ i, alignedDemand u v r i = 0 := by
  have hshift : (∑ i : Fin w, gapZeros w v (i + r)) = ∑ i, gapZeros w v i :=
    Fintype.sum_equiv (Equiv.addRight r) _ _ (fun _ => rfl)
  simp only [alignedDemand, sum_sub_distrib, ← Nat.cast_sum, hshift,
    gapZeros_sum hu, gapZeros_sum hv, sub_self]

/-- Total positive demand is the number of zeros less the aligned gap overlap. -/
theorem positiveDemand_aligned [NeZero w] {u v : Fin n → Bool}
    (hv : weight v = w) (r : Fin w) :
    Graph.positiveDemand (alignedDemand u v r) =
      n - w - ∑ i, min (gapZeros w u i) (gapZeros w v (i + r)) := by
  have hshift : (∑ i : Fin w, gapZeros w v (i + r)) = n - w :=
    (Fintype.sum_equiv (Equiv.addRight r) _ (gapZeros w v) (fun _ => rfl)).trans
      (gapZeros_sum hv)
  have hpoint (i : Fin w) : (alignedDemand u v r i).toNat +
      min (gapZeros w u i) (gapZeros w v (i + r)) = gapZeros w v (i + r) := by
    unfold alignedDemand
    omega
  have hsum : (∑ i, (alignedDemand u v r i).toNat) +
      (∑ i, min (gapZeros w u i) (gapZeros w v (i + r))) = n - w := by
    rw [← sum_add_distrib]
    simp_rw [hpoint]
    exact hshift
  unfold Graph.positiveDemand
  omega

end Kawabe.CyclicGapOrder
