/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Attained minimum length for one directed cycle with four attachment nodes. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Certificate
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderSix.Certificate
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight.Certificate

/-! The one-cycle, four-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.Minimum

open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments
open private cycle_checker from D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle

private theorem oneCycle_fourNode_no_length_fifteen {V : Type} [Fintype V]
    {G : Digraph V} {g : V → ℤ} (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g) :
    ¬ ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 1 15) h := by
  intro h
  have hL : 3 ≤ (15 : ℕ) := by decide
  obtain ⟨hn, large | ⟨_, upper, even⟩⟩ := oneCycle_fourNode_length_ge_fifteen hG hg hL h
  · omega
  obtain ⟨o, ho⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr h
  obtain ⟨e, rfl⟩ := exists_oneBased ho.1
  obtain ⟨fits, bal, four⟩ := (cycleLabelAt_iff hL _ e).mp ho
  have found := cycle_checker hL e fits bal four
  obtain ⟨t, ht⟩ := even
  have orders : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8 := by omega
  rcases orders with hn₄ | hn₆ | hn₈
  · rw [hn₄, OddSearch.check15_orderFour] at found
    exact Bool.noConfusion found
  · rw [hn₆, OddSearch.check15_orderSix] at found
    exact Bool.noConfusion found
  · rw [hn₈, OddSearch.check15_orderEight] at found
    exact Bool.noConfusion found

/-- A single directed sixteen-cycle attaches at four vertices of every labeled
oriented DDM base of order four. Every feasible attachment has base order at least
four and cycle length at least sixteen, with attainment on an order-four base. -/
theorem oneCycle_fourNode_minimum :
    (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g →
        (Fintype.card V = 4 →
          ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 1 16) h) ∧
        (∀ L : ℕ, (∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
          ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 1 L) h) →
          4 ≤ Fintype.card V ∧ 16 ≤ L)) ∧
    (let G : Digraph (Fin 4) := ⊥
     let g : Fin 4 → ℤ := fun i => i.val + 1
     Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
       ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 1 16) h) := by
  constructor
  · intro V _ G g hG hg
    refine ⟨oneCycle_fourNode_attains_sixteen hG hg, ?_⟩
    rintro L ⟨hL, h, hh⟩
    letI : NeZero L := ⟨by omega⟩
    obtain ⟨hn, large | ⟨rfl, _⟩⟩ := oneCycle_fourNode_length_ge_fifteen hG hg hL ⟨h, hh⟩
    · exact ⟨hn, large⟩
    · exact (oneCycle_fourNode_no_length_fifteen hG hg ⟨h, hh⟩).elim
  · let G : Digraph (Fin 4) := ⊥
    let g (i : Fin 4) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : IsDDMLabeling G g := edgeless_ddm 4
    exact ⟨hG, hg, oneCycle_fourNode_attains_sixteen hG hg (Fintype.card_fin 4)⟩

#print axioms oneCycle_fourNode_no_length_fifteen
#print axioms oneCycle_fourNode_minimum

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.Minimum
