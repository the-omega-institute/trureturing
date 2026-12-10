/- GID: D5/S3/Geometry/MetricSparsification/PackingExpansion
   generality: G
   mirror-B: D5/B/S3/Geometry/MetricSparsification/PackingExpansion
   mirror-E: none(waiver:registration-template-not-established)
   anchors: [mathlib/module/Mathlib.Data.Finset.Max]
   utility: none
   digest: Uniform finite sparsification forces expansion of maximum packing complements. -/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! The finite replacement step of Guo–Li–Zhang–Zhu, Lemma 2.4.
The counting hypothesis is uniform in the finite subset; zero parameters
and empty carriers are included. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace D5.S3.Geometry.MetricSparsification
variable {X : Type*} [MetricSpace X]

/-- Points covered by a finite family of blocks. -/
def covered (U : Finset (Finset X)) : Finset X := by
  classical
  exact U.biUnion id

/-- Nonempty blocks in `Y`, with diameter at most `S` and separation greater than `R`. -/
structure Packing (R S : ℝ) (Y : Finset X) (U : Finset (Finset X)) : Prop where
  nonempty : ∀ A ∈ U, A.Nonempty
  subset : ∀ A ∈ U, A ⊆ Y
  diameter : ∀ A ∈ U, ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ S
  separated : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, R < dist a b

/-- A closed finite neighborhood with an actual point witness. -/
def neighborhood (Y : Finset X) (D : ℝ) (F : Finset X) : Finset X := by
  classical
  exact Y.filter (fun y => ∃ f ∈ F, dist y f ≤ D)

/-- A packing attaining the largest covered cardinality in the same finite ambient set. -/
def IsMaximizer (R S : ℝ) (Y : Finset X) (U : Finset (Finset X)) : Prop :=
  Packing R S Y U ∧ ∀ W, Packing R S Y W → (covered W).card ≤ (covered U).card

omit [MetricSpace X] in
private theorem mem_covered {U : Finset (Finset X)} {x : X} :
    x ∈ covered U ↔ ∃ A ∈ U, x ∈ A := by
  classical
  simp [covered]

private theorem covered_subset {R S : ℝ} {Y : Finset X} {U : Finset (Finset X)}
    (h : Packing R S Y U) : covered U ⊆ Y := by
  intro x hx
  obtain ⟨A, hA, hx⟩ := mem_covered.mp hx
  exact h.subset A hA hx

private theorem mem_neighborhood {Y F : Finset X} {D : ℝ} {x : X} :
    x ∈ neighborhood Y D F ↔ x ∈ Y ∧ ∃ f ∈ F, dist x f ≤ D := by
  classical
  simp [neighborhood]

private theorem neighborhood_mono {Y F : Finset X} {a b : ℝ} (h : a ≤ b) :
    neighborhood Y a F ⊆ neighborhood Y b F := by
  intro x hx
  obtain ⟨hy, f, hf, hd⟩ := mem_neighborhood.mp hx
  exact mem_neighborhood.mpr ⟨hy, f, hf, hd.trans h⟩

/-- The finite powerset of the finite powerset contains every candidate packing. -/
theorem exists_maximizer (R S : ℝ) (Y : Finset X) :
    ∃ U, IsMaximizer R S Y U := by
  classical
  let C := Y.powerset.powerset.filter (Packing R S Y)
  have he : Packing R S Y ∅ := ⟨by simp, by simp, by simp, by simp⟩
  have hC : ∅ ∈ C := by simp [C, he]
  obtain ⟨U, hU, hm⟩ := C.exists_max_image (fun W => (covered W).card) ⟨∅, hC⟩
  refine ⟨U, (mem_filter.mp hU).2, fun W hW => hm W ?_⟩
  simp only [C, mem_filter, mem_powerset]
  exact ⟨fun A hA => mem_powerset.mpr (hW.subset A hA), hW⟩

omit [MetricSpace X] in
private theorem small_shell (T : ℕ → Finset X) (hT : Monotone T) (k f : ℕ)
    (hbound : (T (4 * k)).card < k * f) :
    ∃ j < 4 * k, 4 * (T (j + 1) \ T j).card < f := by
  classical
  by_contra! hn
  have htel := Finset.sum_range_sub (fun n => ((T n).card : ℤ)) (4 * k)
  have hge : (∑ _j ∈ range (4 * k), (f : ℤ)) ≤
      ∑ j ∈ range (4 * k), 4 * (((T (j + 1)).card : ℤ) - (T j).card) := by
    apply Finset.sum_le_sum
    intro j hj
    have he : ((T (j + 1) \ T j).card : ℤ) + (T j).card = (T (j + 1)).card := by
      exact_mod_cast card_sdiff_add_card_eq_card (hT (Nat.le_succ j))
    have hh : (f : ℤ) ≤ 4 * ((T (j + 1) \ T j).card : ℤ) := by
      exact_mod_cast hn j (mem_range.mp hj)
    linarith
  rw [← Finset.mul_sum, htel] at hge
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hge
  have hb : ((T (4 * k)).card : ℤ) < (k : ℤ) * f := by exact_mod_cast hbound
  have hz : (0 : ℤ) ≤ (T 0).card := Int.natCast_nonneg _
  nlinarith

/-- Every coverage maximum expands every uncovered finite subset, at the same radius. -/
theorem every_maximizer_expands (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (k : ℕ)
    (sparsify : ∀ Z : Finset X, ∃ V, Packing R S Z V ∧
      (4 * k) * Z.card ≤ (4 * k) * (covered V).card + Z.card)
    (Y : Finset X) (U : Finset (Finset X)) (hU : IsMaximizer R S Y U)
    (F : Finset X) (hF : F ⊆ Y \ covered U) :
    k * F.card ≤ (neighborhood Y (4 * (k:ℝ) * (R + S)) F).card := by
  classical
  by_cases hk : k = 0
  · simp [hk]
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  by_contra! hdef
  have hf : 0 < F.card := by nlinarith
  have hFY : F ⊆ Y := fun x hx => (mem_sdiff.mp (hF hx)).1
  have hFU : Disjoint F (covered U) := disjoint_left.mpr (fun x hx hu =>
    (mem_sdiff.mp (hF hx)).2 hu)
  let T (j : ℕ) := neighborhood Y ((j:ℝ) * (R + S)) F
  have hT : Monotone T := by
    intro i j hij
    apply neighborhood_mono
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (add_nonneg hR hS)
  have hFT (j : ℕ) : F ⊆ T j := by
    intro x hx
    apply mem_neighborhood.mpr
    exact ⟨hFY hx, x, hx, by simpa using mul_nonneg (Nat.cast_nonneg j) (add_nonneg hR hS)⟩
  have hlast : (T (4 * k)).card < k * F.card := by simpa [T, Nat.cast_mul] using hdef
  obtain ⟨j, hj, hshell⟩ := small_shell T hT k F.card hlast
  obtain ⟨V, hV, hnear⟩ := sparsify (T j)
  let K := U.filter (fun A => ∀ a ∈ A, ∀ v ∈ covered V, R < dist a v)
  let L := U \ K
  let W := V ∪ K
  have hKU : K ⊆ U := filter_subset _ _
  have hKcross : ∀ A ∈ K, ∀ a ∈ A, ∀ v ∈ covered V, R < dist a v := by
    intro A hA
    exact (mem_filter.mp hA).2
  have hW : Packing R S Y W := by
    constructor
    · intro A hA
      rcases mem_union.mp hA with hA | hA
      · exact hV.nonempty A hA
      · exact hU.1.nonempty A (hKU hA)
    · intro A hA
      rcases mem_union.mp hA with hA | hA
      · exact (hV.subset A hA).trans (fun x hx => (mem_neighborhood.mp hx).1)
      · exact hU.1.subset A (hKU hA)
    · intro A hA
      rcases mem_union.mp hA with hA | hA
      · exact hV.diameter A hA
      · exact hU.1.diameter A (hKU hA)
    · intro A hA B hB hAB a ha b hb
      rcases mem_union.mp hA with hA | hA <;> rcases mem_union.mp hB with hB | hB
      · exact hV.separated A hA B hB hAB a ha b hb
      · simpa [dist_comm] using hKcross B hB b hb a (mem_covered.mpr ⟨A, hA, ha⟩)
      · exact hKcross A hA a ha b (mem_covered.mpr ⟨B, hB, hb⟩)
      · exact hU.1.separated A (hKU hA) B (hKU hB) hAB a ha b hb
  have hL : covered L ⊆ T (j + 1) \ F := by
    intro z hz
    obtain ⟨A, hAL, hzA⟩ := mem_covered.mp hz
    obtain ⟨hAU, hAK⟩ := mem_sdiff.mp hAL
    have hbad : ¬ (∀ a ∈ A, ∀ v ∈ covered V, R < dist a v) := by
      intro hh
      exact hAK (mem_filter.mpr ⟨hAU, hh⟩)
    push Not at hbad
    obtain ⟨a, ha, v, hv, hav⟩ := hbad
    obtain ⟨hvY, f, hff, hvf⟩ := mem_neighborhood.mp (covered_subset hV hv)
    have hza := hU.1.diameter A hAU z hzA a ha
    have hdist : dist z f ≤ dist z a + (dist a v + dist v f) := by
      linarith [dist_triangle z a f, dist_triangle a v f]
    have hznext : z ∈ T (j + 1) := by
      apply mem_neighborhood.mpr
      refine ⟨hU.1.subset A hAU hzA, f, hff, ?_⟩
      push_cast
      linarith
    exact mem_sdiff.mpr ⟨hznext, fun hzF =>
      (disjoint_left.mp hFU) hzF (mem_covered.mpr ⟨A, hAU, hzA⟩)⟩
  have hcount : (covered L).card + F.card ≤ (T j).card + (T (j + 1) \ T j).card := by
    have hd : Disjoint (covered L) F :=
      disjoint_left.mpr (fun x hx hf => (mem_sdiff.mp (hL hx)).2 hf)
    have hsub : covered L ∪ F ⊆ T (j + 1) := union_subset
      (fun x hx => (mem_sdiff.mp (hL hx)).1) (hFT (j + 1))
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd] at hc
    have he := card_sdiff_add_card_eq_card (hT (Nat.le_succ j))
    change (T (j + 1) \ T j).card + (T j).card = (T (j + 1)).card at he
    omega
  have hinner : (T j).card < k * F.card :=
    (card_le_card (hT (by omega : j ≤ 4 * k))).trans_lt hlast
  have hgain : (covered L).card < (covered V).card := by
    by_contra! hn
    have hmul := Nat.mul_le_mul_left (4 * k) hcount
    have hb := Nat.mul_lt_mul_of_pos_left hshell hkpos
    nlinarith
  have hdis : Disjoint (covered V) (covered K) := by
    apply disjoint_left.mpr
    intro x hxV hxK
    obtain ⟨A, hA, hxA⟩ := mem_covered.mp hxK
    have hh := hKcross A hA x hxA x hxV
    simpa using (lt_of_le_of_lt hR hh)
  have hcovW : covered W = covered V ∪ covered K := by
    ext x
    simp only [mem_covered, W, mem_union]
    aesop
  have hcovU : covered U ⊆ covered L ∪ covered K := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_covered.mp hx
    by_cases hAK : A ∈ K
    · exact mem_union_right _ (mem_covered.mpr ⟨A, hAK, hxA⟩)
    · exact mem_union_left _ (mem_covered.mpr ⟨A, mem_sdiff.mpr ⟨hA, hAK⟩, hxA⟩)
  have hold : (covered U).card ≤ (covered L).card + (covered K).card :=
    (card_le_card hcovU).trans (card_union_le _ _)
  have hnew : (covered W).card = (covered V).card + (covered K).card := by
    rw [hcovW, card_union_of_disjoint hdis]
  have himprove : (covered U).card < (covered W).card := by omega
  exact (not_lt_of_ge (hU.2 W hW)) himprove

/-- A maximum and its simultaneous expansion exist for every finite ambient set. -/
theorem exists_expanding_maximizer (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (k : ℕ)
    (sparsify : ∀ Z : Finset X, ∃ V, Packing R S Z V ∧
      (4 * k) * Z.card ≤ (4 * k) * (covered V).card + Z.card) (Y : Finset X) :
    ∃ U, IsMaximizer R S Y U ∧ ∀ F : Finset X, F ⊆ Y \ covered U →
      k * F.card ≤ (neighborhood Y (4 * (k:ℝ) * (R + S)) F).card := by
  obtain ⟨U, hU⟩ := exists_maximizer R S Y
  exact ⟨U, hU, fun F hF => every_maximizer_expands R S hR hS k sparsify Y U hU F hF⟩

end D5.S3.Geometry.MetricSparsification
