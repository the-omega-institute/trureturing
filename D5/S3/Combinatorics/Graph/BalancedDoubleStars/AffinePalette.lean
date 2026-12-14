/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: none
   digest: Two affine directions per color obstruct spanning double stars. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Affine palette counterexamples for double stars

Two designated directions for each color give an omitted-color common neighbor
for every eligible center edge. At the spanning order this blocks a double star.
A local degree count gives the star conclusion of Khamseh and Safareh,
arXiv:2612.18292v1, Lemma 2.1 at the same order. Together these resolve the
four-or-more-color clause of Problem 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette

open SimpleGraph

/-- The centers followed by the leaves at the two centers. -/
abbrev DoubleStarVertices (a b : ℕ) := Bool ⊕ (Fin a ⊕ Fin b)

/-- The central edge and the pendant edges on each side. -/
def doubleStar (a b : ℕ) : SimpleGraph (DoubleStarVertices a b) where
  Adj u v :=
    match u, v with
    | .inl c, .inl d => c ≠ d
    | .inl c, .inr (.inl _) | .inr (.inl _), .inl c => c = false
    | .inl c, .inr (.inr _) | .inr (.inr _), .inl c => c = true
    | .inr _, .inr _ => False
  symm := ⟨by
    intro u v
    rcases u with (u | (u | u)) <;> rcases v with (v | (v | v))
    all_goals first | exact Ne.symm | exact id⟩
  loopless := ⟨by rintro (c | (i | i)) <;> simp⟩

/-- An ordinary copy whose edges all omit the same color. -/
def HasCopy {U V : Type} {t : ℕ} (G : SimpleGraph U) (χ : TopEdgeLabeling V (Fin t)) : Prop :=
  ∃ (c : Fin t) (f : U ↪ V), G.map f ≤ (χ.labelGraph c)ᶜ

/-- The star with the given number of leaves. -/
abbrev star (k : ℕ) : SimpleGraph (Option (Fin k)) := starGraph none

/-- The forcing property defining the weakened Ramsey threshold. -/
def Forces {U : Type} (t : ℕ) (G : SimpleGraph U) (n : ℕ) : Prop :=
  ∀ χ : TopEdgeLabeling (Fin n) (Fin t), HasCopy G χ

private abbrev Plane (p : ℕ) := ZMod p × ZMod p

private def slopeColor {p t : ℕ} (ht : 0 < t) (m : ZMod p) : Fin t :=
  if h : m.val / 2 < t then ⟨m.val / 2, h⟩ else ⟨0, ht⟩

private def affineColor {p t : ℕ} [Fact p.Prime] (ht : 0 < t) (x y : Plane p) : Fin t :=
  if x.1 = y.1 then ⟨0, ht⟩ else slopeColor ht ((y.2 - x.2) / (y.1 - x.1))

private theorem affineColor_comm {p t : ℕ} [Fact p.Prime] (ht : 0 < t) (x y : Plane p) :
    affineColor ht x y = affineColor ht y x := by
  by_cases h : x.1 = y.1
  · simp only [affineColor, ite_eq_left h, ite_eq_left h.symm]
  · simp only [affineColor, ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [← neg_sub (y.2) (x.2), ← neg_sub (y.1) (x.1), neg_div_neg_eq]

private theorem slopeColor_designated {p t : ℕ} (ht : 0 < t) (hpt : 2 * t ≤ p)
    (c : Fin t) {i : ℕ} (hi : i < 2) :
    slopeColor ht ((2 * c.val + i : ℕ) : ZMod p) = c := by
  have hcp : 2 * c.val + i < p := by have := c.isLt; omega
  have hs : (2 * c.val + i) / 2 = c.val := by omega
  simp only [slopeColor, ZMod.val_natCast_of_lt hcp, hs, dite_eq_left c.isLt]

private theorem color_of_line {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    {m : ZMod p} {x y : Plane p} (hxy : x ≠ y)
    (hline : y.2 - x.2 = m * (y.1 - x.1)) :
    affineColor ht x y = slopeColor ht m := by
  have hx : x.1 ≠ y.1 := by
    intro h
    have hy : y.2 = x.2 := sub_eq_zero.mp (by simpa [h] using hline)
    exact hxy (Prod.ext h hy.symm)
  have hd : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr hx.symm
  simp [affineColor, hx, hline, hd]

private theorem distinct_line_intersection {p : ℕ} [Fact p.Prime]
    (x y : Plane p) (m n : ZMod p) (hmn : m ≠ n) :
    ∃! w : Plane p, w.2 - x.2 = m * (w.1 - x.1) ∧ w.2 - y.2 = n * (w.1 - y.1) := by
  have hden : m - n ≠ 0 := sub_ne_zero.mpr hmn
  let r := (y.2 - x.2 + m * x.1 - n * y.1) / (m - n)
  have hr : r * (m - n) = y.2 - x.2 + m * x.1 - n * y.1 :=
    (div_mul_cancel₀ _ hden)
  refine ⟨(r, x.2 + m * (r - x.1)), ⟨by ring, ?_⟩, ?_⟩
  · change x.2 + m * (r - x.1) - y.2 = n * (r - y.1)
    linear_combination hr
  · rintro w ⟨hx, hy⟩
    have hfirst : w.1 = r := (eq_div_iff hden).mpr (by linear_combination hy - hx)
    refine Prod.ext hfirst ?_
    change w.2 = x.2 + m * (r - x.1)
    rw [← hfirst]
    linear_combination hx

private theorem affine_common_neighbor {p t : ℕ} [Fact p.Prime] (ht : 0 < t) (hpt : 2 * t ≤ p)
    {x y : Plane p} (hxy : x ≠ y) (c : Fin t) (hc : affineColor ht x y ≠ c) :
    ∃ w : Plane p, w ≠ x ∧ w ≠ y ∧ affineColor ht x w = c ∧ affineColor ht y w = c := by
  let m : ZMod p := ((2 * c.val + 0 : ℕ) : ZMod p)
  let n : ZMod p := ((2 * c.val + 1 : ℕ) : ZMod p)
  have hcp : 2 * c.val + 1 < p := by have := c.isLt; omega
  have hmn : m ≠ n := by
    intro he
    have hv := congrArg ZMod.val he
    change ((2 * c.val + 0 : ℕ) : ZMod p).val = ((2 * c.val + 1 : ℕ) : ZMod p).val at hv
    rw [ZMod.val_natCast_of_lt (by omega : 2 * c.val + 0 < p),
      ZMod.val_natCast_of_lt hcp] at hv
    omega
  have hm : slopeColor ht m = c := slopeColor_designated ht hpt c (i := 0) (by decide)
  have hn : slopeColor ht n = c := slopeColor_designated ht hpt c (i := 1) (by decide)
  obtain ⟨w, ⟨hx, hy⟩, _⟩ := distinct_line_intersection x y m n hmn
  have hwx : w ≠ x := by
    intro he
    rw [he] at hy
    exact hc ((affineColor_comm ht x y).trans ((color_of_line ht hxy.symm hy).trans hn))
  have hwy : w ≠ y := by
    intro he
    rw [he] at hx
    exact hc ((color_of_line ht hxy hx).trans hm)
  exact ⟨w, hwx, hwy, (color_of_line ht hwx.symm hx).trans hm,
    (color_of_line ht hwy.symm hy).trans hn⟩

private def affineLabeling {p t N : ℕ} [Fact p.Prime] (ht : 0 < t) (e : Fin N ≃ Plane p) :
    TopEdgeLabeling (Fin N) (Fin t) :=
  EdgeLabeling.mk (fun x y _ => affineColor ht (e x) (e y))
    (fun x y _ => affineColor_comm ht (e y) (e x))

/-- Every center edge avoiding a color has a common neighbor in that color. -/
def EligibleCommonNeighbors {t N : ℕ} (χ : TopEdgeLabeling (Fin N) (Fin t)) : Prop :=
  ∀ (c : Fin t) (x y : Fin N), (χ.labelGraph c)ᶜ.Adj x y →
    ∃ w, (χ.labelGraph c).Adj x w ∧ (χ.labelGraph c).Adj y w

/-- The finite test of the common-neighbor property on the complete host. -/
def commonNeighborCheck {t N : ℕ} (χ : TopEdgeLabeling (Fin N) (Fin t)) : Bool :=
  @decide (EligibleCommonNeighbors χ) (by unfold EligibleCommonNeighbors; infer_instance)

private theorem spanning_doubleStar_obstruction {t a b N : ℕ}
    (χ : TopEdgeLabeling (Fin N) (Fin t)) (hN : a + b + 2 = N)
    (hcommon : EligibleCommonNeighbors χ) :
    ¬ HasCopy (doubleStar a b) χ := by
  rintro ⟨c, f, hf⟩
  have preserves := map_le_iff_le_comap.mp hf
  have hcentral : (doubleStar a b).Adj (.inl false) (.inl true) := Bool.false_ne_true
  obtain ⟨w, hx, hy⟩ := hcommon c _ _ (preserves hcentral)
  have hcard : Fintype.card (DoubleStarVertices a b) = Fintype.card (Fin N) := by
    simp [DoubleStarVertices]
    omega
  have hsurj := ((Fintype.bijective_iff_injective_and_card
    (f : DoubleStarVertices a b → Fin N)).2 ⟨f.injective, hcard⟩).2
  obtain ⟨v, rfl⟩ := hsurj w
  rcases v with (center | (left | right))
  · cases center
    · exact (χ.labelGraph c).loopless.irrefl _ hx
    · exact (χ.labelGraph c).loopless.irrefl _ hy
  · have hleaf : (doubleStar a b).Adj (.inl false) (.inr (.inl left)) := rfl
    exact ((χ.labelGraph c).compl_adj _ _).mp (preserves hleaf) |>.2 hx
  · have hleaf : (doubleStar a b).Adj (.inl true) (.inr (.inr right)) := rfl
    exact ((χ.labelGraph c).compl_adj _ _).mp (preserves hleaf) |>.2 hy

/-- Two designated affine slopes in each color give the common-neighbor property. -/
theorem exists_affine_labeling (p t : ℕ) (hp : p.Prime) (ht : 0 < t) (hpt : 2 * t ≤ p) :
    ∃ χ : TopEdgeLabeling (Fin (p ^ 2)) (Fin t), commonNeighborCheck χ = true := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let e : Fin (p ^ 2) ≃ Plane p :=
    (Fintype.equivFinOfCardEq (by simp [Plane, pow_two, ZMod.card])).symm
  refine ⟨affineLabeling ht e, ?_⟩
  simp only [commonNeighborCheck, decide_eq_true_eq]
  intro c x y hxy
  obtain ⟨hne, hc⟩ := ((affineLabeling ht e).labelGraph c).compl_adj x y |>.mp hxy
  have hcolor : affineColor ht (e x) (e y) ≠ c :=
    fun h => hc ((TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hne, h⟩)
  obtain ⟨w, hx, hy, cx, cy⟩ :=
    affine_common_neighbor ht hpt (fun h => hne (e.injective h)) c hcolor
  refine ⟨e.symm w, (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨?_, ?_⟩,
    (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨?_, ?_⟩⟩
  · exact fun h => hx (by simpa using (congrArg e h).symm)
  · change affineColor ht (e x) (e (e.symm w)) = c
    simpa using cx
  · exact fun h => hy (by simpa using (congrArg e h).symm)
  · change affineColor ht (e y) (e (e.symm w)) = c
    simpa using cy

private theorem forces_mono {U : Type} {t m n : ℕ} {G : SimpleGraph U}
    (hmn : m ≤ n) (h : Forces t G m) : Forces t G n := by
  intro χ
  let e := Fin.castLEEmb hmn
  obtain ⟨c, f, hf⟩ := h (χ.pullback e)
  refine ⟨c, f.trans e, map_le_iff_le_comap.mpr ?_⟩
  intro u v huv
  have hadj := map_le_iff_le_comap.mp hf huv
  obtain ⟨hne, hcolor⟩ := ((χ.pullback e).labelGraph c).compl_adj _ _ |>.mp hadj
  refine ((χ.labelGraph c).compl_adj _ _).mpr ⟨fun he => hne (e.injective he), ?_⟩
  rintro hbad
  obtain ⟨_, hbad⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp hbad
  exact hcolor ((TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hne, hbad⟩)

private theorem forces_star {t k N : ℕ} (ht : 0 < t) (hN : 0 < N) {d : ℕ}
    (havg : N - 1 ≤ t * d) (hleaves : k + d ≤ N - 1) : Forces t (star k) N := by
  classical
  intro χ
  let x : Fin N := ⟨0, hN⟩
  let zeroColor : Fin t := ⟨0, ht⟩
  let s := Finset.univ.erase x
  let color (y : Fin N) : Fin t := if h : x ≠ y then χ.get x y h else zeroColor
  have hs : s.card = N - 1 := by simp [s, Finset.card_erase_of_mem]
  obtain ⟨c, _, hc⟩ := Finset.exists_card_fiber_le_of_card_le_mul (f := color)
    (s := s) (t := Finset.univ) ⟨zeroColor, Finset.mem_univ _⟩ (by simpa [hs] using havg)
  let allowed := s.filter fun y => color y ≠ c
  have hsum : (s.filter fun y => color y = c).card + allowed.card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s) (fun y => color y = c)
  have hallow : k ≤ allowed.card := by omega
  obtain ⟨leaves, hsubset, hcard⟩ := Finset.exists_subset_card_eq hallow
  let leaf : Fin k ≃ leaves := (Finset.equivFinOfCardEq hcard).symm
  have leaf_adj (i : Fin k) : (χ.labelGraph c)ᶜ.Adj x (leaf i).val := by
    obtain ⟨hmem, hval⟩ := Finset.mem_filter.mp (hsubset (leaf i).property)
    have hne : x ≠ (leaf i).val := (Finset.ne_of_mem_erase hmem).symm
    refine ((χ.labelGraph c).compl_adj _ _).mpr ⟨hne, ?_⟩
    intro hbad
    exact hval (by simpa only [color, dite_eq_left hne] using
      ((TopEdgeLabeling.labelGraph_adj _ _).mp hbad).choose_spec)
  let f : Option (Fin k) ↪ Fin N := ⟨fun v => v.elim x (fun i => (leaf i).val), by
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some j => exact ((leaf_adj j).ne huv).elim
    | some i =>
      cases v with
      | none => exact ((leaf_adj i).ne huv.symm).elim
      | some j => exact congrArg some (leaf.injective (Subtype.ext huv))⟩
  refine ⟨c, f, map_le_iff_le_comap.mpr ?_⟩
  intro u v huv
  change (χ.labelGraph c)ᶜ.Adj (f u) (f v)
  obtain ⟨hne, hcenter⟩ := starGraph_adj.mp huv
  rcases hcenter with rfl | rfl
  · cases v with
    | none => exact (hne rfl).elim
    | some j => exact leaf_adj j
  · cases u with
    | none => exact (hne rfl).elim
    | some i => exact (leaf_adj i).symm

/-- The two leaf counts and their common comparison order at prime p. -/
def Counterexample (t p : ℕ) : Prop :=
  let a := (p ^ 2 - 3) / 2
  let b := a + 1
  1 ≤ a ∧ a ≤ b ∧ a + b + 2 = p ^ 2 ∧
    (∃ χ : TopEdgeLabeling (Fin (p ^ 2)) (Fin t), ¬ HasCopy (doubleStar a b) χ) ∧
    Forces t (star (b + 1)) (p ^ 2) ∧
    ∃ r, IsLeast {n | Forces t (star (b + 1)) n} r ∧
      ∀ n, Forces t (doubleStar a b) n → max r (a + b + 2) < n

private theorem counterexample_of_prime {t p : ℕ} (ht : 4 ≤ t)
    (hp : p.Prime) (hodd : Odd p) (hpt : 2 * t ≤ p) : Counterexample t p := by
  classical
  let a := (p ^ 2 - 3) / 2
  let b := a + 1
  have hpSq : p ≤ p ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hp.pos
  have hmod : p ^ 2 % 2 = 1 := by
    obtain ⟨k, hk⟩ : Odd (p ^ 2) := hodd.pow
    omega
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hN : a + b + 2 = p ^ 2 := by dsimp [a, b]; omega
  obtain ⟨χ, hcheck⟩ := exists_affine_labeling p t hp (by omega) hpt
  have hcommon : EligibleCommonNeighbors χ := by
    simpa only [commonNeighborCheck, decide_eq_true_eq] using hcheck
  have hχ := spanning_doubleStar_obstruction χ hN hcommon
  have hstar : Forces t (star (b + 1)) (p ^ 2) := by
    apply forces_star (d := a) (by omega) (by omega)
    · have hmul : 4 * a ≤ t * a := Nat.mul_le_mul_right a ht
      dsimp [b] at hN
      omega
    · omega
  have hex : ∃ n, Forces t (star (b + 1)) n := ⟨p ^ 2, hstar⟩
  let r := Nat.find hex
  have hr : IsLeast {n | Forces t (star (b + 1)) n} r :=
    ⟨Nat.find_spec hex, fun _ hn => Nat.find_min' hex hn⟩
  have hrle : r ≤ p ^ 2 := hr.2 hstar
  refine ⟨ha, by omega, hN, ⟨χ, hχ⟩, hstar, r, hr, ?_⟩
  intro n hn
  have hnlt : p ^ 2 < n := by
    by_contra! hle
    exact hχ (forces_mono hle hn χ)
  change max r (a + b + 2) < n
  rw [hN, max_eq_right hrle]
  exact hnlt

/-- For every palette of at least four colors, Question 1.2 fails at the stated leaf counts
for every eligible prime. These primes are unbounded. -/
theorem result (t : ℕ) (ht : 4 ≤ t) :
    (∀ p, p.Prime → Odd p → 2 * t ≤ p → Counterexample t p) ∧
      ∀ M, ∃ p, M ≤ p ∧ p.Prime ∧ Odd p ∧ 2 * t ≤ p ∧ Counterexample t p := by
  refine ⟨fun _ hp ho hpt => counterexample_of_prime ht hp ho hpt, ?_⟩
  intro M
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max M (2 * t))
  have hpt := (le_max_right M (2 * t)).trans hpge
  have hodd := hp.odd_of_ne_two (by omega)
  exact ⟨p, (le_max_left M (2 * t)).trans hpge, hp, hodd, hpt,
    counterexample_of_prime ht hp hodd hpt⟩

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette
