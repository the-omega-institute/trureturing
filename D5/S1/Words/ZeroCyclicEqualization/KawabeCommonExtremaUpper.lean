/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeCommonExtremaUpper
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeCommonExtremaUpper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Residual potential slack at common ones on both extremal heights. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.ZeroCyclicEqualization.KawabeHeightRangeOne

set_option autoImplicit false

open Finset IntegralResidual IntegralResidual.Graph
open scoped BigOperators

namespace Kawabe.CyclicGapOrder

variable {n w : ℕ} {u v : Fin n → Bool}

def zeros (u : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun t => u t = false

private theorem card_zeros (hu : weight u = w) : (zeros u).card = n - w := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (p := fun t => u t = true)
  have he : (univ.filter fun t => ¬ u t = true) = zeros u := by
    ext t
    cases ht : u t <;> simp [zeros, ht]
  rw [← weight, hu, he, card_univ, Fintype.card_fin] at h
  omega

private theorem gapZeros_mul_sum [NeZero w] (u : Fin n → Bool) (ψ : Fin w → ℤ) :
    ∑ i, (gapZeros w u i : ℤ) * ψ i = ∑ t ∈ zeros u, ψ (gapIndex w u t) := by
  rw [← sum_fiberwise' (zeros u) (gapIndex w u) ψ]
  apply sum_congr rfl
  intro i _
  have he : (gapBlock w u i).filter (fun t => u t = false) =
      (zeros u).filter (fun t => gapIndex w u t = i) := by
    ext t
    simp [gapBlock, zeros, and_comm]
  rw [sum_const, nsmul_eq_mul, gapZeros, he]

/-- The integer demand pairs with the second word's zero positions at the
aligned tails, less the first word's zero positions at the heads. -/
theorem alignedDemand_pairing [NeZero w] (r : Fin w) (φ : Fin w → ℤ) :
    ∑ i, alignedDemand u v r i * φ i =
      (∑ t ∈ zeros v, φ ((alignedGraph w u v r).tail t)) -
        ∑ t ∈ zeros u, φ ((alignedGraph w u v r).head t) := by
  have hshift :
      (∑ i : Fin w, (gapZeros w v (i + r) : ℤ) * φ i) =
        ∑ i : Fin w, (gapZeros w v i : ℤ) * φ (i - r) :=
    Fintype.sum_equiv (Equiv.addRight r) _ _ (by intro i; simp)
  simp_rw [alignedDemand, sub_mul]
  rw [sum_sub_distrib, hshift, gapZeros_mul_sum, gapZeros_mul_sum]
  simp only [alignedGraph_tail]
  rfl

private def commonZeros (u v : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun t => u t = false ∧ v t = false

private theorem zeros_partition :
    zeros u = commonZeros u v ∪ onlyOnes v u := by
  ext t
  cases hu : u t <;> cases hv : v t <;> simp [zeros, commonZeros, hu, hv]

private theorem commonZeros_comm : commonZeros v u = commonZeros u v := by
  ext t
  simp [commonZeros, and_comm]

private theorem commonZeros_disjoint :
    Disjoint (commonZeros u v) (onlyOnes v u) := by
  apply disjoint_left.mpr
  intro t ht ht'
  have hv0 := (mem_filter.mp ht).2.2
  have hv1 := (mem_onlyOnes.mp ht').1
  simp [hv1] at hv0

private theorem card_mismatch (hu : weight u = w) (hv : weight v = w) :
    (commonZeros u v).card + (onlyOnes u v).card = n - w ∧
      (onlyOnes v u).card = (onlyOnes u v).card := by
  have hU := card_zeros hu
  have hV := card_zeros hv
  rw [zeros_partition (v := v), card_union_of_disjoint commonZeros_disjoint] at hU
  rw [zeros_partition (v := u), card_union_of_disjoint commonZeros_disjoint, commonZeros_comm] at hV
  exact ⟨hV, by omega⟩

def slack [NeZero w] (r : Fin w) (φ : Fin w → ℤ) (R : ℤ) : ℤ :=
  (∑ t ∈ zeros u, φ ((alignedGraph w u v r).head t)) +
    ∑ t ∈ zeros v, (R - φ ((alignedGraph w u v r).tail t))

theorem alignedDemand_add_slack [NeZero w] (hv : weight v = w)
    (r : Fin w) (φ : Fin w → ℤ) (R : ℤ) :
    (∑ i, alignedDemand u v r i * φ i) + slack (u := u) (v := v) r φ R =
      (n - w : ℕ) * R := by
  rw [alignedDemand_pairing, slack, sum_sub_distrib, sum_const, nsmul_eq_mul, card_zeros hv]
  ring

private theorem card_le_sum_add_one {α : Type*} {S : Finset α} {f : α → ℤ}
    (hn : ∀ t ∈ S, 0 ≤ f t)
    (hz : ∀ a ∈ S, ∀ b ∈ S, f a = 0 → f b = 0 → a = b) :
    (S.card : ℤ) ≤ (∑ t ∈ S, f t) + 1 := by
  classical
  let Z := S.filter fun t => f t = 0
  let T := S.filter fun t => f t ≠ 0
  have hZ : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact hz a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hsum : (T.card : ℤ) ≤ ∑ t ∈ T, f t := by
    rw [show (T.card : ℤ) = ∑ _t ∈ T, (1 : ℤ) by simp]
    apply sum_le_sum
    intro t ht
    obtain ⟨hm, hne⟩ := mem_filter.mp ht
    have ht0 := hn t hm
    omega
  have hsub : T ⊆ S := filter_subset _ _
  have hle : (∑ t ∈ T, f t) ≤ ∑ t ∈ S, f t :=
    sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => hn t ht)
  have hc := card_filter_add_card_filter_not (s := S) (p := fun t => f t = 0)
  change Z.card + T.card = S.card at hc
  omega

private theorem slack_ge_zeros_of_full_range [NeZero n] {j : ℕ} (hj : 1 ≤ j)
    (hu : weight u = j + 1) (hv : weight v = j + 1) (hne : u ≠ v) (r : Fin (j + 1))
    {s b : Fin (j + 1)} {φ : Fin (j + 1) → ℤ}
    (hG : (alignedGraph (j + 1) u v r).StronglyConnected)
    (hφ : (alignedGraph (j + 1) u v r).UnitPotential φ)
    (hzero : φ s = 0) (hb : φ b = (j : ℤ)) (hn : ∀ i, 0 ≤ φ i ∧ φ i ≤ (j : ℤ))
    (hrange : ∀ a z, height u v z - height u v a ≤ 1)
    (hclose : ∀ t, (alignedGraph (j + 1) u v r).tail t = b →
      (alignedGraph (j + 1) u v r).head t ≠ s) :
    ((n - (j + 1) : ℕ) : ℤ) ≤ slack (u := u) (v := v) r φ j := by
  let G := alignedGraph (j + 1) u v r
  let A (t : Fin n) := φ (G.head t)
  let B (t : Fin n) := (j : ℤ) - φ (G.tail t)
  let k := (onlyOnes u v).card
  have hA (t : Fin n) : 0 ≤ A t := (hn _).1
  have hB (t : Fin n) : 0 ≤ B t := sub_nonneg.mpr (hn _).2
  have hfull : φ b - φ s = (j : ℤ) := by rw [hb, hzero, sub_zero]
  have hinj := G.extremal_potential_injective hG hφ (by simp) hfull
  have hA0 {t : Fin n} (ht : A t = 0) : G.head t = s :=
    hinj (ht.trans hzero.symm)
  have hB0 {t : Fin n} (ht : B t = 0) : G.tail t = b := by
    apply hinj
    exact (sub_eq_zero.mp ht).symm.trans hb.symm
  have hcommon : ((commonZeros u v).card : ℤ) ≤ ∑ t ∈ commonZeros u v, (A t + B t) := by
    rw [show ((commonZeros u v).card : ℤ) = ∑ _t ∈ commonZeros u v, (1 : ℤ) by simp]
    apply sum_le_sum
    intro t _
    have ha := hA t
    have hb' := hB t
    by_contra! h
    exact hclose t (hB0 (by omega)) (hA0 (by omega))
  obtain ⟨hc, hkEq⟩ := card_mismatch hu hv
  change (commonZeros u v).card + k = _ at hc
  change (onlyOnes v u).card = k at hkEq
  have hkpos : 0 < k := card_pos.mpr (onlyOnes_nonempty_of_ne (hu.trans hv.symm) hne)
  have hsingle : (k : ℤ) ≤ (∑ t ∈ onlyOnes v u, A t) + ∑ t ∈ onlyOnes u v, B t := by
    by_cases hk : k = 1
    · have hkv : (onlyOnes v u).card = 1 := hkEq.trans hk
      obtain ⟨a, ha⟩ := card_eq_one.mp hk
      obtain ⟨z, hz⟩ := card_eq_one.mp hkv
      have ham : a ∈ onlyOnes u v := by simp [ha]
      have hzm : z ∈ onlyOnes v u := by simp [hz]
      have hno := one_mismatch_not_both_extreme hj hu hv r hG hφ hfull hclose hkv ham hzm
      rw [ha, hz, sum_singleton, sum_singleton, hk, Nat.cast_one]
      have hza := hA z
      have hab := hB a
      by_contra! h
      exact hno ⟨hB0 (by omega), hA0 (by omega)⟩
    · have hrange' (a z : Fin n) : height v u z - height v u a ≤ 1 := by
        have h := hrange z a
        unfold height at *
        omega
      have hrev := onlyOnes_gap_inj hv hu hrange'
      have hfwd := onlyOnes_gap_inj hu hv hrange
      have hsumA := card_le_sum_add_one (S := onlyOnes v u) (f := A) (fun t _ => hA t)
        (fun a ha z hz h1 h2 => hrev ha hz ((hA0 h1).trans (hA0 h2).symm))
      have hsumB := card_le_sum_add_one (S := onlyOnes u v) (f := B) (fun t _ => hB t)
        (fun a ha z hz h1 h2 => hfwd ha hz (by
          have he := (hB0 h1).trans (hB0 h2).symm
          change (alignedGraph (j + 1) u v r).tail a = (alignedGraph (j + 1) u v r).tail z at he
          simp only [alignedGraph_tail] at he
          exact sub_left_injective he))
      change (k : ℤ) ≤ _ + 1 at hsumB
      rw [hkEq] at hsumA
      omega
  have hpartU : (∑ t ∈ zeros u, A t) =
      (∑ t ∈ commonZeros u v, A t) + ∑ t ∈ onlyOnes v u, A t := by
    rw [zeros_partition (u := u) (v := v), sum_union commonZeros_disjoint]
  have hpartV : (∑ t ∈ zeros v, B t) =
      (∑ t ∈ commonZeros u v, B t) + ∑ t ∈ onlyOnes u v, B t := by
    calc
      _ = (∑ t ∈ commonZeros v u, B t) + ∑ t ∈ onlyOnes u v, B t := by
        rw [zeros_partition (u := v) (v := u), sum_union commonZeros_disjoint]
      _ = _ := by rw [commonZeros_comm (u := v) (v := u)]
  change _ ≤ (∑ t ∈ zeros u, A t) + ∑ t ∈ zeros v, B t
  rw [hpartU, hpartV]
  rw [sum_add_distrib] at hcommon
  omega

/-- At any strongly connected offset, the minimum integral flow satisfies the
second upper product if the two distinct words have common ones at both height extrema. -/
theorem exists_optimal_le_of_common_extrema [NeZero n] {j : ℕ} (hj : 1 ≤ j)
    (hu : weight u = j + 1) (hv : weight v = j + 1) (hne : u ≠ v)
    {a z : Fin n} (ha : HeightMinimum u v a) (hz : ∀ t, height u v t ≤ height u v z)
    (hau : u a = true) (hav : v a = true) (hzu : u z = true) (hzv : v z = true)
    (r : Fin (j + 1)) (hG : (alignedGraph (j + 1) u v r).StronglyConnected) :
    ∃ f : Fin n → ℤ, (alignedGraph (j + 1) u v r).Optimal (alignedDemand u v r) f ∧
      cost f ≤ ((n - (j + 1) : ℕ) : ℤ) * ((j : ℤ) - 1) := by
  let G := alignedGraph (j + 1) u v r
  obtain ⟨f, hf, _⟩ := G.exists_optimal_of_sum_zero hG 0 _ (alignedDemand_sum hu hv r)
  obtain ⟨_, φ, s, _, _, hs, hnorm, hφ, _, hpair⟩ := G.optimal_potential hG hf 0
  have hn (i : Fin (j + 1)) : 0 ≤ φ i ∧ φ i ≤ (j : ℤ) := by
    simpa using hnorm i
  refine ⟨f, hf, ?_⟩
  have hslack (R : ℤ) := alignedDemand_add_slack (u := u) hv r φ R
  by_cases hshort : ∀ i, φ i ≤ (j : ℤ) - 1
  · have hnonneg : 0 ≤ slack (u := u) (v := v) r φ ((j : ℤ) - 1) := by
      apply add_nonneg
      · exact sum_nonneg (fun _ _ => (hn _).1)
      · exact sum_nonneg (fun _ _ => sub_nonneg.mpr (hshort _))
    rw [hpair]
    have h := hslack ((j : ℤ) - 1)
    omega
  · push Not at hshort
    obtain ⟨b, hb⟩ := hshort
    have hbEq : φ b = (j : ℤ) := by have := (hn b).2; omega
    have hext : φ b - φ s = (j : ℤ) := by rw [hbEq, hs, sub_zero]
    obtain ⟨hbound, hcycle⟩ := commonOne_heights_of_extremal_potential
      (-r).val hu hv hG hφ hext hau hav hzu hzv
    have hpos := height_extrema_gap_pos (hu.trans hv.symm) hne ha hz
    have hle := (abs_le.mp hbound).2
    have hrange (x y : Fin n) : height u v y - height u v x ≤ 1 := by
      have hmin := ha x
      have hmax := hz y
      omega
    have hclose (t : Fin n) (ht : G.tail t = b) : G.head t ≠ s := by
      intro ht'
      have h := hcycle t ht ht'
      omega
    have hfull := slack_ge_zeros_of_full_range hj hu hv hne r hG hφ hs hbEq hn hrange hclose
    have h := hslack j
    rw [hpair, mul_sub, mul_one]
    omega

/-- The source insertion minimum in the common-one-at-both-extrema case.
Weights zero and one are covered by the existing zero-cost theorems. -/
theorem zeroCyclicCost_le_of_common_extrema [NeZero n] (hw : 2 ≤ w)
    (hu : weight u = w) (hv : weight v = w) (hne : u ≠ v)
    {a z : Fin n} (ha : HeightMinimum u v a) (hz : ∀ t, height u v t ≤ height u v z)
    (hau : u a = true) (hav : v a = true) (hzu : u z = true) (hzv : v z = true) :
    zeroCyclicCost u v ≤ (((n - w) * (w - 2) : ℕ) : WithTop ℕ) := by
  obtain ⟨j, rfl⟩ : ∃ j, w = j + 1 := ⟨w - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  obtain ⟨r, hG⟩ := exists_strong_offset hu hv
  obtain ⟨f, hf, hcost⟩ := exists_optimal_le_of_common_extrema hj hu hv hne ha hz
    hau hav hzu hzv r hG
  have hnonneg : 0 ≤ cost f := sum_nonneg (fun t _ => hf.1.1 t)
  have hcf := Int.toNat_of_nonneg hnonneg
  have hbound : (cost f).toNat ≤ (n - (j + 1)) * (j + 1 - 2) := by
    have he : ((j + 1 - 2 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
    rw [← he, ← Nat.cast_mul, ← hcf] at hcost
    exact_mod_cast hcost
  obtain ⟨x, hx, hxc⟩ := (attainableCost_iff_integral_flow hu hv (cost f).toNat).mpr
    ⟨r, f, hf.1, hcf.symm⟩
  exact (minimumCost_le ⟨x, hx, hxc⟩).trans (by exact_mod_cast hbound)

end Kawabe.CyclicGapOrder
