/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitSix
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: []
   utility: none
   digest: The original class count reduces to a support census and stabilizes after order twelve. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.MatchedInvolutions

/-!
# Deficit-six stabilization and finite census interface
-/

namespace AndresRezan

open SimpleGraph

theorem six_le_choose_two_iff (n : ℕ) : 6 ≤ n.choose 2 ↔ 4 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    have hc := Nat.choose_le_choose 2 (show n ≤ 3 by omega)
    have h3 : (3 : ℕ).choose 2 = 3 := by decide
    omega
  · intro h
    exact (show 6 ≤ (4 : ℕ).choose 2 by decide).trans (Nat.choose_le_choose 2 h)

/-- A six-edge graph has at least four vertices. -/
theorem supportGraphs_six_order_ge_four {b : ℕ} (a : SupportGraphs b 6) :
    4 ≤ a.val.1.val := by
  classical
  let G := a.val.2
  apply (six_le_choose_two_iff _).mp
  have h := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at h
  have hcard : G.edgeFinset.card = 6 := by
    simpa only [G, edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] using a.property.2.1
  rw [hcard] at h
  exact h

/-- For every admissible order, this is the size of the corresponding support census. -/
theorem originalCount_deficitSix_eq_supportCount (n : ℕ) (hn : 4 ≤ n) :
    originalCount n (n.choose 2 - 6) = Nat.card (SupportClasses (min n 12) 6) :=
  (Nat.card_congr (deficitClassEquiv n 6 ((six_le_choose_two_iff n).mpr hn))).symm

/-- The original count stabilizes from order twelve, independently of its value there. -/
theorem originalCount_deficitSix_stabilizes (n : ℕ) (hn : 12 ≤ n) :
    originalCount n (n.choose 2 - 6) = originalCount 12 60 := by
  have h := originalCount_deficitSix_eq_supportCount n (by omega)
  rw [min_eq_right hn] at h
  exact h.trans (originalCount_deficitSix_eq_supportCount 12 (by decide)).symm

/-- Cumulative deficit-six counts at the admissible orders up to twelve. -/
def sixCumulative (n : ℕ) : ℕ :=
  ([0, 2, 6, 11, 16, 19, 20, 21, 22] : List ℕ)[min n 12 - 4]?.getD 0

/-- A bounded census supplies the formula on the entire admissible domain. -/
theorem originalCount_deficitSix_of_bounded_census
    (hcensus : ∀ b : ℕ, 4 ≤ b → b ≤ 12 →
      Nat.card (SupportClasses b 6) = sixCumulative b) :
    ∀ n : ℕ, 4 ≤ n → originalCount n (n.choose 2 - 6) = sixCumulative n := by
  intro n hn
  let b := min n 12
  have hb : 4 ≤ b := le_min hn (by decide)
  have hb' : b ≤ 12 := min_le_right ..
  apply (originalCount_deficitSix_eq_supportCount n hn).trans
  have h := hcensus b hb hb'
  simpa only [sixCumulative, min_eq_left hb', b] using h

end AndresRezan
