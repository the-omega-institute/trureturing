/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaPerfectReversal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Formalize the source correlations and the cross-class consequence of perfect Kendall reversal. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaFiniteRank
import D5.S3.Combinatorics.Graph.Betweenness.MostafaSpearmanGraph

open SimpleGraph Finset

namespace MostafaPerfectReversal

section Correlations

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- One representative of each unordered pair of distinct vertices. -/
def pairs : Finset (V × V) := univ.filter fun p => p.1 < p.2

/-- The product in the definition of concordance and discordance. -/
def comparison (d : V → ℕ) (b : V → ℚ) (p : V × V) : ℚ :=
  ((d p.1 : ℚ) - d p.2) * (b p.1 - b p.2)

def concordant (d : V → ℕ) (b : V → ℚ) : ℕ :=
  (pairs.filter fun p => 0 < comparison d b p).card

def discordant (d : V → ℕ) (b : V → ℚ) : ℕ :=
  (pairs.filter fun p => comparison d b p < 0).card

/-- Pairs tied only in degree. -/
def degreeTies (d : V → ℕ) (b : V → ℚ) : ℕ :=
  (pairs.filter fun p => d p.1 = d p.2 ∧ b p.1 ≠ b p.2).card

/-- Pairs tied only in betweenness. -/
def scoreTies (d : V → ℕ) (b : V → ℚ) : ℕ :=
  (pairs.filter fun p => d p.1 ≠ d p.2 ∧ b p.1 = b p.2).card

noncomputable def gamma (d : V → ℕ) (b : V → ℚ) : ℝ :=
  ((concordant d b : ℝ) - discordant d b) / (concordant d b + discordant d b)

/-- Each factor counts the pairs untied in its score, as in Definition 2.1. -/
noncomputable def tauDenominator (d : V → ℕ) (b : V → ℚ) : ℝ :=
  Real.sqrt (((concordant d b : ℝ) + discordant d b + scoreTies d b) *
    ((concordant d b : ℝ) + discordant d b + degreeTies d b))

noncomputable def tauB (d : V → ℕ) (b : V → ℚ) : ℝ :=
  ((concordant d b : ℝ) - discordant d b) / tauDenominator d b

private theorem counts_of_tauB_eq_neg_one (d : V → ℕ) (b : V → ℚ)
    (hpos : 0 < tauDenominator d b) (htau : tauB d b = -1) :
    concordant d b = 0 ∧ scoreTies d b = 0 := by
  let c : ℝ := concordant d b
  let e : ℝ := discordant d b
  let t : ℝ := scoreTies d b
  let u : ℝ := degreeTies d b
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have he : 0 ≤ e := Nat.cast_nonneg _
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hsum : 0 ≤ c + e := add_nonneg hc he
  have hden : tauDenominator d b = e - c := by
    have h := (div_eq_iff hpos.ne').mp htau
    change c - e = -1 * tauDenominator d b at h
    linarith
  have hle : (c + e + t) * (c + e) ≤ (c + e + t) * (c + e + u) := by
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu) (add_nonneg hsum ht)
  have hlower : c + e ≤ tauDenominator d b := by
    apply (Real.le_sqrt hsum (mul_nonneg (add_nonneg hsum ht) (add_nonneg hsum hu))).mpr
    calc
      (c + e) ^ 2 = (c + e) * (c + e) := sq _
      _ ≤ (c + e + t) * (c + e) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) hsum
      _ ≤ _ := hle
  have hc0 : c = 0 := by linarith
  have hepos : 0 < e := by linarith
  have hsq : (tauDenominator d b) ^ 2 = (c + e + t) * (c + e + u) :=
    Real.sq_sqrt (mul_nonneg (add_nonneg hsum ht) (add_nonneg hsum hu))
  have ht0 : t = 0 := by
    by_contra h
    have hlt : (c + e) * (c + e) < (c + e + t) * (c + e) := by
      apply mul_lt_mul_of_pos_right
      · linarith [lt_of_le_of_ne ht (Ne.symm h)]
      · linarith
    rw [hden, hc0] at hsq
    rw [hc0, zero_add] at hlt hle
    nlinarith [hlt.trans_le hle]
  dsimp [c] at hc0
  dsimp [t] at ht0
  exact ⟨by exact_mod_cast hc0, by exact_mod_cast ht0⟩

/-- A smaller degree must have strictly larger betweenness under perfect Kendall reversal. -/
theorem strict_cross_class (d : V → ℕ) (b : V → ℚ)
    (hpos : 0 < tauDenominator d b) (htau : tauB d b = -1)
    {x y : V} (hd : d x < d y) : b y < b x := by
  obtain ⟨hc, ht⟩ := counts_of_tauB_eq_neg_one d b hpos htau
  have hxy : x ≠ y := by rintro rfl; exact (lt_irrefl _) hd
  have hordered {p : V × V} (hp : p ∈ (pairs : Finset (V × V)))
      (hd' : d p.1 ≠ d p.2) : comparison d b p < 0 := by
    refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (fun h => ?_)
    · have hcard : 0 < concordant d b :=
        Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, h⟩⟩
      omega
    · have hb : b p.1 = b p.2 := by
        rcases mul_eq_zero.mp h with h | h
        · exact (hd' (by exact_mod_cast sub_eq_zero.mp h)).elim
        · exact sub_eq_zero.mp h
      have hcard : 0 < scoreTies d b :=
        Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hd', hb⟩⟩
      omega
  have hprod : comparison d b (x, y) < 0 := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact hordered (by simp [pairs, h]) hd.ne
    · have hrev := hordered (p := (y, x)) (by simp [pairs, h]) hd.ne'
      have hswap : comparison d b (x, y) = comparison d b (y, x) := by
        simp only [comparison]
        ring
      exact hswap ▸ hrev
  have hdq : (d x : ℚ) < d y := by exact_mod_cast hd
  have hneg : (d x : ℚ) - d y < 0 := sub_neg.mpr hdq
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le (sub_nonpos.mpr h))) hprod

end Correlations

/-- The graph property in Mostafa's question, including all three positive denominators. -/
def Reverses {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  let d (v : V) := G.degree v
  let b := MostafaSpearmanGraph.betweenness G
  (univ.image d).card = 2 ∧
    0 < concordant d b + discordant d b ∧ 0 < tauDenominator d b ∧
    0 < MostafaFiniteRank.spearmanDenominator d b ∧
    gamma d b = -1 ∧ tauB d b = -1 ∧ MostafaFiniteRank.spearman d b = -1

end MostafaPerfectReversal
