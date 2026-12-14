/- GID: D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: none
   digest: Three-color counterexamples to the star-dominant double-star formula. -/

module

public import D5.S3.Combinatorics.Graph.BalancedDoubleStars.SixLeafWitness
public import D5.S3.Combinatorics.Graph.DoubleStars.OneOmissionStar

/-!
# Star-dominant counterexamples for three colors

This family answers the three-color clause of the final sentence of
Problem 9.2 in Khamseh and Safareh, arXiv:2612.18292v1. For `a ≥ 4` and
`b = 2*a+2`, Question 1.2 predicts that the star threshold forces a
copy of the double star omitting a color.

The avoiding coloring lifts the sixteen-point construction of Greenwood
and Gleason, *Combinatorial Relations and Chromatic Graphs*,
Section 4, Theorem 4, doi:10.4153/CJM-1955-001-4, along residue classes
modulo sixteen.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.DoubleStars

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.BalancedDoubleStars (doubleStar)

/-- The ordinary double star with `a` leaves at the first center and
`2*a+2` at the second, as a restriction of the balanced double star. -/
def starDominantDoubleStar (a : Nat) : SimpleGraph (Bool ⊕ (Fin a ⊕ Fin (2 * a + 2))) :=
  (doubleStar (2 * a + 2)).comap
    (Sum.map id (Sum.map (Fin.castLE (by omega : a ≤ 2 * a + 2)) id))

/-- For distinct points, the color is the cubic coset of their difference.
Points use the polynomial basis of GF(16) modulo `X^4+X+1`, so difference
is bitwise XOR. The cosets have coefficients {1,8,12,10,15}, {2,3,11,7,13},
and {4,6,5,14,9}. The value at zero is used within each residue class. -/
private def differenceColor (d : Nat) : Fin 3 :=
  if d ∈ ({1, 8, 12, 10, 15} : Finset Nat) then 0
  else if d ∈ ({2, 3, 11, 7, 13} : Finset Nat) then 1
  else if d = 0 then 0
  else 2

private def baseColor (u v : Fin 16) : Fin 3 :=
  differenceColor (u.val ^^^ v.val)

private def baseAdj (c : Fin 3) (u v : Fin 16) : Prop :=
  u ≠ v ∧ baseColor u v = c

private instance (c : Fin 3) : DecidableRel (baseAdj c) := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ baseColor u v = c))

private def commonClasses (c : Fin 3) (u v : Fin 16) : Finset (Fin 16) :=
  univ.filter fun w => baseAdj c u w ∧ baseAdj c v w

private theorem same_class_count : ∀ c u, (commonClasses c u u).card = 5 := by decide

set_option maxHeartbeats 2000000 in
-- The kernel checks the exact common-neighbor count for each eligible base pair.
private theorem distinct_class_count : ∀ c u v, u ≠ v → baseColor u v ≠ c →
    (commonClasses c u v).card = 2 := by decide

private def residue {n : Nat} (x : Fin n) : Fin 16 :=
  ⟨x.val % 16, Nat.mod_lt _ (by decide)⟩

private def blowup (n : Nat) : TopEdgeLabeling (Fin n) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ => baseColor (residue x) (residue y))
    (fun x y _ => by simp [baseColor, Nat.xor_comm])

private theorem blowup_adj {n : Nat} {c : Fin 3} {x y : Fin n} :
    ((blowup n).labelGraph c).Adj x y ↔ x ≠ y ∧ baseColor (residue x) (residue y) = c := by
  rw [TopEdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨hne, h⟩ => ⟨hne, h⟩, fun ⟨hne, h⟩ => ⟨hne, h⟩⟩

private theorem two_unavailable {n : Nat} (hn : 16 ≤ n) (c : Fin 3) {x y : Fin n}
    (hxy : x ≠ y) (hno : ¬ ((blowup n).labelGraph c).Adj x y) :
    ∃ p q : Fin n, p ≠ q ∧
      ((blowup n).labelGraph c).Adj x p ∧ ((blowup n).labelGraph c).Adj y p ∧
      ((blowup n).labelGraph c).Adj x q ∧ ((blowup n).labelGraph c).Adj y q := by
  have hcard : 1 < (commonClasses c (residue x) (residue y)).card := by
    by_cases he : residue x = residue y
    · rw [he, same_class_count]
      decide
    · rw [distinct_class_count _ _ _ he (fun h => hno (blowup_adj.mpr ⟨hxy, h⟩))]
      decide
  obtain ⟨u, v, hu, hv, huv⟩ := one_lt_card_iff.mp hcard
  let lift := Fin.castLEEmb hn
  have hlift (w : Fin 16) : residue (lift w) = w := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt w.isLt
  have adj {z : Fin n} {w : Fin 16} (h : baseAdj c (residue z) w) :
      ((blowup n).labelGraph c).Adj z (lift w) := by
    obtain ⟨hne, hcolor⟩ := h
    exact blowup_adj.mpr ⟨fun he => hne ((congrArg residue he).trans (hlift w)),
      (hlift w).symm ▸ hcolor⟩
  obtain ⟨hxu, hyu⟩ := (mem_filter.mp hu).2
  obtain ⟨hxv, hyv⟩ := (mem_filter.mp hv).2
  exact ⟨lift u, lift v, lift.injective.ne huv, adj hxu, adj hyu, adj hxv, adj hyv⟩

private theorem blowup_avoids (a : Nat) (ha : 4 ≤ a) (c : Fin 3)
    (f : (Bool ⊕ (Fin a ⊕ Fin (2 * a + 2))) ↪ Fin (3 * a + 5)) :
    ¬ (starDominantDoubleStar a).map f ≤ ((blowup (3 * a + 5)).labelGraph c)ᶜ := by
  let G := (blowup (3 * a + 5)).labelGraph c
  let x := f (.inl false)
  let y := f (.inl true)
  intro hf
  have omits {u v : Bool ⊕ (Fin a ⊕ Fin (2 * a + 2))}
      (h : (starDominantDoubleStar a).Adj u v) : ¬ G.Adj (f u) (f v) :=
    (G.compl_adj _ _ |>.mp ((map_le_iff_le_comap.mp hf) h)).2
  have hxy : x ≠ y := f.injective.ne (fun h => Bool.false_ne_true (Sum.inl.inj h))
  have hc : (starDominantDoubleStar a).Adj (.inl false) (.inl true) := Bool.false_ne_true
  obtain ⟨p, q, hpq, hxp, hyp, hxq, hyq⟩ := two_unavailable (by omega) c hxy (omits hc)
  have unused {w : Fin (3 * a + 5)} (hxw : G.Adj x w) (hyw : G.Adj y w)
      (u : Bool ⊕ (Fin a ⊕ Fin (2 * a + 2))) : f u ≠ w := by
    intro h
    rcases u with (b | (i | j))
    · cases b
      · exact hxw.ne h
      · exact hyw.ne h
    · exact omits (show (starDominantDoubleStar a).Adj (.inl false) (.inr (.inl i)) from rfl)
        (h ▸ hxw)
    · exact omits (show (starDominantDoubleStar a).Adj (.inl true) (.inr (.inr j)) from rfl)
        (h ▸ hyw)
  let g : Bool → Fin (3 * a + 5) := fun i => if i then q else p
  have hg : Function.Injective g := by
    intro i j h
    cases i <;> cases j <;> simp_all [g, Ne.symm hpq]
  have hdisjoint (u : Bool ⊕ (Fin a ⊕ Fin (2 * a + 2))) (i : Bool) : f u ≠ g i := by
    cases i
    · exact unused hxp hyp u
    · exact unused hxq hyq u
  have hcard := Fintype.card_le_of_injective (Sum.elim f g)
    (f.injective.sumElim hg hdisjoint)
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at hcard
  omega

/-- For every `a ≥ 4` and `b = 2*a+2`, the star threshold is `3*a+5`
and strictly exceeds `a+b+2`. At that threshold there is a three-coloring
excluding every ordinary copy of the double star with an omitted color. -/
theorem star_dominant_counterexamples (a : Nat) (ha : 4 ≤ a) :
    IsLeast {n | StarForces (2 * a + 2 + 1) n} (3 * a + 5) ∧
    a + (2 * a + 2) + 2 < 3 * a + 5 ∧
    ∃ χ : TopEdgeLabeling (Fin (3 * a + 5)) (Fin 3),
      ∀ (c : Fin 3) (f : (Bool ⊕ (Fin a ⊕ Fin (2 * a + 2))) ↪ Fin (3 * a + 5)),
        ¬ (starDominantDoubleStar a).map f ≤ (χ.labelGraph c)ᶜ := by
  refine ⟨?_, by omega, blowup _, blowup_avoids a ha⟩
  have hk : 2 * (a + 1) + 1 = 2 * a + 2 + 1 := by omega
  have hn : 3 * (a + 1) + 2 = 3 * a + 5 := by omega
  simpa only [hk, hn] using star_threshold (a + 1)

end D5.S3.Combinatorics.Graph.DoubleStars
