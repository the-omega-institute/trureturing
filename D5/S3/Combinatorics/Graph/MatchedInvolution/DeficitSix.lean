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

instance supportClassesFinite (b d : ℕ) : Finite (SupportClasses b d) := by
  let : Finite (SupportGraphs b d) := by
    unfold SupportGraphs
    infer_instance
  exact Quotient.finite _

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

/-- An exact count of classes at order at most twelve transfers to all orders at least twelve. -/
theorem originalCount_deficitSix_eq_22_of_census
    (hcensus : Nat.card (SupportClasses 12 6) = 22) :
    originalCount 12 60 = 22 ∧
      ∀ n : ℕ, 12 ≤ n → originalCount n (n.choose 2 - 6) = 22 := by
  have h12 := (originalCount_deficitSix_eq_supportCount 12 (by decide)).trans hcensus
  exact ⟨h12, fun n hn ↦ (originalCount_deficitSix_stabilizes n hn).trans h12⟩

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

/-- Increasing the order bound embeds the corresponding support classes. -/
def supportClassesEmbedding {b b' d : ℕ} (h : b ≤ b') :
    SupportClasses b d ↪ SupportClasses b' d := by
  let extend (a : SupportGraphs b d) : SupportGraphs b' d :=
    ⟨⟨⟨a.val.1.val, a.val.1.isLt.trans_le (Nat.succ_le_succ h)⟩, a.val.2⟩, a.property⟩
  let f : SupportClasses b d → SupportClasses b' d := Quotient.map extend (fun {_ _} ha ↦ ha)
  refine ⟨f, ?_⟩
  intro a a'
  induction a using Quotient.inductionOn with
  | _ a =>
    induction a' using Quotient.inductionOn with
    | _ a' =>
      intro he
      have ha : Nonempty (a.val.2 ≃g a'.val.2) :=
        @Quotient.exact _ (supportIsoSetoid b' d) (extend a) (extend a') he
      exact Quotient.sound ha

/-- A support above the smaller bound contributes an additional class. -/
theorem card_supportClasses_lt_of_witness {b b' d : ℕ} (h : b ≤ b')
    (a : SupportGraphs b' d) (ha : b < a.val.1.val) :
    Nat.card (SupportClasses b d) < Nat.card (SupportClasses b' d) := by
  classical
  let := Fintype.ofFinite (SupportClasses b d)
  let := Fintype.ofFinite (SupportClasses b' d)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let e := supportClassesEmbedding (d := d) h
  apply Fintype.card_lt_of_injective_of_notMem (f := e) e.injective (b := Quotient.mk _ a)
  rintro ⟨x, hx⟩
  induction x using Quotient.inductionOn with
  | _ x =>
    have hi : Nonempty (x.val.2 ≃g a.val.2) := Quotient.exact hx
    obtain ⟨f⟩ := hi
    have horder := Fintype.card_congr f.toEquiv
    simp only [Fintype.card_fin] at horder
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ x.val.1.isLt)) (horder.symm ▸ ha)

end AndresRezan
