/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/DeficitEightSupport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/DeficitEightSupport
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: none
   digest: An admissible order below sixteen misses a support class attained at sixteen. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.SharpSupport

namespace AndresRezan

private theorem eight_at_sixteen : 8 ≤ (16 : ℕ).choose 2 := by decide

theorem deficitEight_lt_plateau (n : ℕ) (hd : 8 ≤ n.choose 2) (hn : n < 16) :
    originalCount n (n.choose 2 - 8) < originalCount 16 ((16 : ℕ).choose 2 - 8) := by
  classical
  rw [originalCount_eq_multiplicities n 8 hd, originalCount_eq_multiplicities 16 8 eight_at_sixteen]
  change Nat.card (AllowedMultiplicities (min n 16) 8) <
    Nat.card (AllowedMultiplicities 16 8)
  let f (x : AllowedMultiplicities (min n 16) 8) : AllowedMultiplicities 16 8 :=
    ⟨x.val, x.property.1, x.property.2.1, x.property.2.2.trans (min_le_right _ _)⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun m : AllowedMultiplicities 16 8 ↦ m.val) h)
  have hfin : Finite (SupportClasses 16 8) := by
    have : Finite (SupportGraphs 16 8) := by
      unfold SupportGraphs
      infer_instance
    exact Quotient.finite _
  have : Finite (AllowedMultiplicities 16 8) :=
    Finite.of_equiv _ (supportMultiplicityEquiv 16 8)
  have : Finite (AllowedMultiplicities (min n 16) 8) := Finite.of_injective f hf
  let := Fintype.ofFinite (AllowedMultiplicities 16 8)
  let := Fintype.ofFinite (AllowedMultiplicities (min n 16) 8)
  obtain ⟨a, ha⟩ := support_bound_attained_by_matching 8 (by decide)
  let z := supportMultiplicityEquiv 16 8 a
  have hz : vertexWeight z.val = 16 :=
    (supportMultiplicityEquiv_vertices a).trans ha
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_notMem f hf (b := z)
  rintro ⟨m, hm⟩
  have he : m.val = z.val := congrArg Subtype.val hm
  have hw := m.property.2.2
  rw [he, hz] at hw
  exact (Nat.not_le_of_lt hn) (hw.trans (min_le_left _ _))


end AndresRezan
