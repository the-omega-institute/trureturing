/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: none
   digest: Blowing up a fourteen-vertex coloring gives a linear lower bound. -/

module

public import D5.S3.Combinatorics.Graph.BalancedDoubleStars.SixLeafWitness

/-!
# A blow-up lower bound for balanced double stars

Every eligible pair of centers has a whole color-neighbor class that a
copy omitting that color cannot use. The class is larger than the
number of unused vertices in the host.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars

open SimpleGraph

/-- An ordinary copy, with the same omitted-color graph as in `HasSpanningCopy`. -/
def HasCopy (a : Nat) {n : Nat} (χ : TopEdgeLabeling (Fin n) (Fin 3)) : Prop :=
  ∃ (c : Fin 3) (f : DoubleStarVertices a ↪ Fin n),
    (doubleStar a).map f ≤ (χ.labelGraph c)ᶜ

private def baseVertex {n : Nat} (x : Fin n) : Fin 14 :=
  ⟨x.val % 14, Nat.mod_lt _ (by decide)⟩

private def blowupColor {n : Nat} (χ : Coloring 6) (x y : Fin n) : Fin 3 :=
  if h : baseVertex x ≠ baseVertex y then χ.get (baseVertex x) (baseVertex y) h else 0

private def blowup {n : Nat} (χ : Coloring 6) : TopEdgeLabeling (Fin n) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ => blowupColor χ x y) (by
    intro x y _
    by_cases h : baseVertex x = baseVertex y
    · simp [blowupColor, h]
    · simp only [blowupColor, dite_eq_left h, dite_eq_left (Ne.symm h)]
      exact EdgeLabeling.get_comm _ _ _)

private theorem blowup_adj {n : Nat} {χ : Coloring 6} {c : Fin 3} {x y : Fin n}
    (h : (χ.labelGraph c).Adj (baseVertex x) (baseVertex y)) :
    ((blowup χ).labelGraph c).Adj x y := by
  obtain ⟨hne, hc⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp h
  apply (TopEdgeLabeling.labelGraph_adj _ _).mpr
  refine ⟨fun he => hne (congrArg baseVertex he), ?_⟩
  change blowupColor χ x y = c
  simpa [blowupColor, hne] using hc

private theorem common_base_neighbor {n : Nat} {χ : Coloring 6}
    (hcheck : allPairsTwoSteps χ = true) {c : Fin 3} {x y : Fin n}
    (hxy : ¬ ((blowup χ).labelGraph c).Adj x y) :
    ∃ w, (χ.labelGraph c).Adj (baseVertex x) w ∧
      (χ.labelGraph c).Adj (baseVertex y) w := by
  have hpairs : ∀ (c : Fin 3) (u v : Fin 14), u = v ∨ (χ.labelGraph c).Adj u v ∨
      ∃ w, (χ.labelGraph c).Adj u w ∧ (χ.labelGraph c).Adj v w := by
    unfold allPairsTwoSteps at hcheck
    exact of_decide_eq_true hcheck
  by_cases he : baseVertex x = baseVertex y
  · obtain ⟨v, hv⟩ : ∃ v : Fin 14, baseVertex x ≠ v := exists_ne (baseVertex x) |>.imp
      (fun _ h => h.symm)
    rw [← he]
    rcases (hpairs c (baseVertex x) v).resolve_left hv with h | ⟨w, h, _⟩
    · exact ⟨v, h, h⟩
    · exact ⟨w, h, h⟩
  · exact ((hpairs c (baseVertex x) (baseVertex y)).resolve_left he).resolve_left
      (fun h => hxy (blowup_adj h))

private def liftClass {n t : Nat} (hroom : 14 * t ≤ n) (w : Fin 14) (i : Fin t) : Fin n :=
  ⟨14 * i.val + w.val, by have := i.isLt; have := w.isLt; omega⟩

private theorem baseVertex_liftClass {n t : Nat} (hroom : 14 * t ≤ n)
    (w : Fin 14) (i : Fin t) : baseVertex (liftClass hroom w i) = w := by
  apply Fin.ext
  change (14 * i.val + w.val) % 14 = w.val
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt w.isLt]

private theorem blowup_avoids {a n t : Nat} {χ : Coloring 6}
    (hcheck : allPairsTwoSteps χ = true) (hroom : 14 * t ≤ n)
    (hslack : n < 2 * a + 2 + t) : ¬ HasCopy a (blowup (n := n) χ) := by
  rintro ⟨c, f, hf⟩
  let x := f (.inl false)
  let y := f (.inl true)
  have hom := map_le_iff_le_comap.mp hf
  have omits {u v : DoubleStarVertices a} (h : (doubleStar a).Adj u v) :
      ¬ ((blowup χ).labelGraph c).Adj (f u) (f v) :=
    (((blowup χ).labelGraph c).compl_adj _ _).mp (hom h) |>.2
  have hcenters : (doubleStar a).Adj (.inl false) (.inl true) := Bool.false_ne_true
  obtain ⟨w, hxw, hyw⟩ := common_base_neighbor hcheck (omits hcenters)
  let g := liftClass hroom w
  have disjoint (u : DoubleStarVertices a) (i : Fin t) : f u ≠ g i := by
    have hx : ((blowup χ).labelGraph c).Adj x (g i) :=
      blowup_adj (by simpa only [g, baseVertex_liftClass] using hxw)
    have hy : ((blowup χ).labelGraph c).Adj y (g i) :=
      blowup_adj (by simpa only [g, baseVertex_liftClass] using hyw)
    intro he
    rcases u with (b | (j | j))
    · cases b
      · exact hx.ne (show x = g i from he)
      · exact hy.ne (show y = g i from he)
    · exact omits (show (doubleStar a).Adj (.inl false) (.inr (.inl j)) from rfl) (he ▸ hx)
    · exact omits (show (doubleStar a).Adj (.inl true) (.inr (.inr j)) from rfl) (he ▸ hy)
  have hg : Function.Injective g := by
    intro i j he
    apply Fin.ext
    have hval : 14 * i.val + w.val = 14 * j.val + w.val := congrArg Fin.val he
    omega
  have hcard := Fintype.card_le_of_injective (Sum.elim f g) (f.injective.sumElim hg disjoint)
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at hcard
  omega

/-- At the blow-up order there is a three-coloring with no ordinary copy
of the balanced double star omitting a color. -/
theorem exists_blowup_avoiding (a : Nat) :
    ∃ χ : TopEdgeLabeling (Fin (2 * a + 1 + (2 * a + 1) / 13)) (Fin 3), ¬ HasCopy a χ := by
  obtain ⟨χ, hcheck, _⟩ := exists_six_witness
  exact ⟨blowup χ, blowup_avoids (t := (2 * a + 1) / 13) hcheck (by omega) (by omega)⟩

/-- For every balanced leaf count at least six, the spanning order
admits a coloring avoiding every copy that uses at most two colors. -/
theorem exists_no_spanning_copy (a : Nat) (ha : 6 ≤ a) :
    ∃ χ : Coloring a, ¬ HasSpanningCopy χ := by
  obtain ⟨χ, hχ⟩ := exists_blowup_avoiding a
  have hmn : 2 * a + 2 ≤ 2 * a + 1 + (2 * a + 1) / 13 := by omega
  let restricted := χ.pullback (Fin.castLEEmb hmn)
  refine ⟨restricted, ?_⟩
  rintro ⟨c, f, hf⟩
  refine hχ ⟨c, f.toEmbedding.trans (Fin.castLEEmb hmn), map_le_iff_le_comap.mpr ?_⟩
  intro u v huv
  have h := (map_le_iff_le_comap.mp hf) huv
  obtain ⟨hne, hc⟩ := (restricted.labelGraph c).compl_adj _ _ |>.mp h
  apply (χ.labelGraph c).compl_adj _ _ |>.mpr
  refine ⟨fun he => hne (Fin.castLE_injective hmn he), ?_⟩
  intro hadj
  exact hc ((TopEdgeLabeling.labelGraph_adj _ _).mpr
    ⟨hne, ((TopEdgeLabeling.labelGraph_adj _ _).mp hadj).2⟩)

/-- The linear-excess subquestion of Problem 9.2. For every `a ≥ 13`, the
construction avoids a color-omitting copy on more than the spanning order.
The integer inequality gives the lower-bound coefficient `2 + 2/13`. -/
theorem exists_blowup_linear_excess (a : Nat) (ha : 13 ≤ a) :
    let n := 2 * a + 1 + (2 * a + 1) / 13
    2 * a + 2 < n ∧ 28 * a < 13 * (n + 1) ∧
      ∃ χ : TopEdgeLabeling (Fin n) (Fin 3), ¬ HasCopy a χ := by
  dsimp
  exact ⟨by omega, by omega, exists_blowup_avoiding a⟩

end D5.S3.Combinatorics.Graph.BalancedDoubleStars
