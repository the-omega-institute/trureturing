/- GID: D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: none
   digest: Three-color counterexamples to the star-dominant double-star formula. -/

module

public import D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette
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
open D5.S3.Combinatorics.Graph.BalancedDoubleStars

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

private theorem two_common_classes {n : Nat} (c : Fin 3) {x y : Fin n}
    (hxy : x ≠ y) (hno : ¬ ((blowup n).labelGraph c).Adj x y) :
    2 ≤ (commonClasses c (residue x) (residue y)).card := by
  by_cases he : residue x = residue y
  · rw [he, same_class_count]
    decide
  · rw [distinct_class_count _ _ _ he (fun h => hno (blowup_adj.mpr ⟨hxy, h⟩))]

private theorem two_unavailable {n : Nat} (hn : 16 ≤ n) (c : Fin 3) {x y : Fin n}
    (hxy : x ≠ y) (hno : ¬ ((blowup n).labelGraph c).Adj x y) :
    ∃ p q : Fin n, p ≠ q ∧
      ((blowup n).labelGraph c).Adj x p ∧ ((blowup n).labelGraph c).Adj y p ∧
      ((blowup n).labelGraph c).Adj x q ∧ ((blowup n).labelGraph c).Adj y q := by
  have hcard : 1 < (commonClasses c (residue x) (residue y)).card :=
    two_common_classes c hxy hno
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

private theorem blowup_avoids (a : Nat) (ha : 4 ≤ a) :
    ¬ AffinePalette.HasCopy (AffinePalette.doubleStar a (2 * a + 2)) (blowup (3 * a + 5)) := by
  rintro ⟨c, f, hf⟩
  let G := (blowup (3 * a + 5)).labelGraph c
  let x := f (.inl false)
  let y := f (.inl true)
  have omits {u v : AffinePalette.DoubleStarVertices a (2 * a + 2)}
      (h : (AffinePalette.doubleStar a (2 * a + 2)).Adj u v) : ¬ G.Adj (f u) (f v) :=
    (G.compl_adj _ _ |>.mp ((map_le_iff_le_comap.mp hf) h)).2
  have hxy : x ≠ y := f.injective.ne (fun h => Bool.false_ne_true (Sum.inl.inj h))
  have hc : (AffinePalette.doubleStar a (2 * a + 2)).Adj (.inl false) (.inl true) := Bool.false_ne_true
  obtain ⟨p, q, hpq, hxp, hyp, hxq, hyq⟩ := two_unavailable (by omega) c hxy (omits hc)
  have unused {w : Fin (3 * a + 5)} (hxw : G.Adj x w) (hyw : G.Adj y w)
      (u : AffinePalette.DoubleStarVertices a (2 * a + 2)) : f u ≠ w := by
    intro h
    rcases u with (b | (i | j))
    · cases b
      · exact hxw.ne h
      · exact hyw.ne h
    · exact omits (show (AffinePalette.doubleStar a (2 * a + 2)).Adj (.inl false) (.inr (.inl i)) from rfl)
        (h ▸ hxw)
    · exact omits (show (AffinePalette.doubleStar a (2 * a + 2)).Adj (.inl true) (.inr (.inr j)) from rfl)
        (h ▸ hyw)
  let g : Bool → Fin (3 * a + 5) := fun i => if i then q else p
  have hg : Function.Injective g := by
    intro i j h
    cases i <;> cases j <;> simp_all [g, Ne.symm hpq]
  have hdisjoint (u : AffinePalette.DoubleStarVertices a (2 * a + 2)) (i : Bool) : f u ≠ g i := by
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
    IsLeast {n | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (2 * a + 2 + 1))) n} (3 * a + 5) ∧
    a + (2 * a + 2) + 2 < 3 * a + 5 ∧
    ∃ χ : TopEdgeLabeling (Fin (3 * a + 5)) (Fin 3),
      ¬ AffinePalette.HasCopy (AffinePalette.doubleStar a (2 * a + 2)) χ := by
  refine ⟨?_, by omega, blowup _, blowup_avoids a ha⟩
  have hk : 2 * (a + 1) + 1 = 2 * a + 2 + 1 := by omega
  have hn : 3 * (a + 1) + 2 = 3 * a + 5 := by omega
  simpa only [hk, hn] using star_threshold (a + 1)

/-- With at least `q` vertices in each of the sixteen residue classes, the
coloring supplies `2 * q` common neighbors in the omitted color for each
eligible pair of centers. -/
theorem exists_coloring_common_neighbors (n q : Nat) (hroom : 16 * q ≤ n) :
    ∃ χ : TopEdgeLabeling (Fin n) (Fin 3), ∀ (c : Fin 3) (x y : Fin n),
      (χ.labelGraph c)ᶜ.Adj x y →
      ∃ W : Finset (Fin n), W.card = 2 * q ∧
        ∀ z ∈ W, (χ.labelGraph c).Adj x z ∧ (χ.labelGraph c).Adj y z := by
  refine ⟨blowup n, ?_⟩
  intro c x y hxy
  let G := (blowup n).labelGraph c
  have hclasses := two_common_classes c hxy.ne hxy.2
  obtain ⟨classes, hcommon⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin 2) ≤ (commonClasses c (residue x) (residue y)).card from hclasses)
  let lift (p : Fin 2 × Fin q) : Fin n :=
    ⟨16 * p.2.val + (classes p.1).val, by
      have := p.2.isLt
      have := (classes p.1).isLt
      omega⟩
  have hres (p : Fin 2 × Fin q) : residue (lift p) = classes p.1 := by
    apply Fin.ext
    change (16 * p.2.val + (classes p.1).val) % 16 = (classes p.1).val
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (classes p.1).isLt]
  have hlift : Function.Injective lift := by
    intro p r h
    have hclass := classes.injective ((hres p).symm.trans ((congrArg residue h).trans (hres r)))
    have hval : 16 * p.2.val + (classes p.1).val = 16 * r.2.val + (classes r.1).val :=
      congrArg Fin.val h
    rw [hclass] at hval
    exact Prod.ext hclass (Fin.ext (by omega))
  let W := (univ : Finset (Fin 2 × Fin q)).map ⟨lift, hlift⟩
  have hW (z : Fin n) (hz : z ∈ W) : G.Adj x z ∧ G.Adj y z := by
    obtain ⟨p, _, rfl⟩ := mem_map.mp hz
    have hp := (mem_filter.mp (hcommon ⟨p.1, rfl⟩)).2
    have adj {w : Fin n} (h : baseAdj c (residue w) (classes p.1)) : G.Adj w (lift p) :=
      blowup_adj.mpr ⟨fun he => h.1 ((congrArg residue he).trans (hres p)), (hres p).symm ▸ h.2⟩
    exact ⟨adj hp.1, adj hp.2⟩
  exact ⟨W, by simp [W], hW⟩

end D5.S3.Combinatorics.Graph.DoubleStars
