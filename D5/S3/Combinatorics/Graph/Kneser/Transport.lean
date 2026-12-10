/- GID: D5/S3/Combinatorics/Graph/Kneser/Transport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/Transport
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Controlled transport and strong tameness for Kneser Question 9.1. -/

import D5.S3.Combinatorics.Graph.Kneser.Tameness
import Mathlib.Basic.Real.Basic

/-!
# Controlled transport for Kneser Question 9.1

Mijailovic–Petrache, arXiv:2612.06772v1, Definitions 4.2, 5.1 and 5.3,
and Lemma 5.2. On each matching layer, a nonnegative function on edges
is represented by its zero extension to the product of the two parts.
-/

open Finset

namespace D5.S3.Combinatorics.Graph.Kneser
namespace Transport

open MatchingLayers

section FiniteTransport

variable {L R : Type*}

/-- Zero extension of nonnegative weights on the edges of a bipartite relation. -/
structure SupportedWeights (edge : L → R → Prop) where
  weight : L → R → ℝ
  nonneg : ∀ a b, 0 ≤ weight a b
  zero_off_edge : ∀ a b, ¬ edge a b → weight a b = 0

variable [Fintype L] [Fintype R] {edge : L → R → Prop}

def SupportedWeights.rowMass (plan : SupportedWeights edge) (a : L) : ℝ :=
  ∑ b, plan.weight a b

def SupportedWeights.colMass (plan : SupportedWeights edge) (b : R) : ℝ :=
  ∑ a, plan.weight a b

/-- The two orientations in Definition 4.2. Each mass is a per-vertex marginal. -/
def ControlledPlan (edge : L → R → Prop) (leftMass rightMass : ℝ) : Prop :=
  ∃ plan : SupportedWeights edge,
    ((∀ a, plan.rowMass a = leftMass) ∧ (∀ b, rightMass ≤ plan.colMass b)) ∨
    ((∀ b, plan.colMass b = rightMass) ∧ (∀ a, leftMass ≤ plan.rowMass a))

private theorem sum_rowMass_eq_sum_colMass (plan : SupportedWeights edge) :
    ∑ a, plan.rowMass a = ∑ b, plan.colMass b := by
  unfold SupportedWeights.rowMass SupportedWeights.colMass
  exact Finset.sum_comm

/-- The weak marginals in either orientation are exact when the totals agree. -/
private theorem controlledPlan_iff_exact {leftMass rightMass : ℝ}
    (total : (Fintype.card L : ℝ) * leftMass = (Fintype.card R : ℝ) * rightMass) :
    ControlledPlan edge leftMass rightMass ↔
      ∃ plan : SupportedWeights edge,
        (∀ a, plan.rowMass a = leftMass) ∧ (∀ b, plan.colMass b = rightMass) := by
  classical
  constructor
  · rintro ⟨plan, ⟨rows, cols⟩ | ⟨cols, rows⟩⟩
    · refine ⟨plan, rows, ?_⟩
      have sums : ∑ _b : R, rightMass = ∑ b, plan.colMass b := by
        rw [← sum_rowMass_eq_sum_colMass, show (∑ a, plan.rowMass a) = ∑ _a : L, leftMass
          from sum_congr rfl (fun a _ => rows a)]
        simpa [nsmul_eq_mul] using total.symm
      exact fun b => (Finset.sum_eq_sum_iff_of_le (fun b _ => cols b)).mp sums b (mem_univ b) |>.symm
    · refine ⟨plan, ?_, cols⟩
      have sums : ∑ _a : L, leftMass = ∑ a, plan.rowMass a := by
        rw [sum_rowMass_eq_sum_colMass, show (∑ b, plan.colMass b) = ∑ _b : R, rightMass
          from sum_congr rfl (fun b _ => cols b)]
        simpa [nsmul_eq_mul] using total
      exact fun a => (Finset.sum_eq_sum_iff_of_le (fun a _ => rows a)).mp sums a (mem_univ a) |>.symm
  · rintro ⟨plan, rows, cols⟩
    exact ⟨plan, Or.inl ⟨rows, fun b => (cols b).ge⟩⟩

private theorem exists_equiv_of_exact {mass : ℝ} (positive : 0 < mass)
    (plan : SupportedWeights edge) (rows : ∀ a, plan.rowMass a = mass)
    (cols : ∀ b, plan.colMass b = mass) :
    ∃ e : L ≃ R, ∀ a, edge a (e a) := by
  classical
  have sameCard : Fintype.card L = Fintype.card R := by
    have total := sum_rowMass_eq_sum_colMass plan
    simp only [rows, cols, sum_const, card_univ, nsmul_eq_mul] at total
    exact_mod_cast mul_right_cancel₀ positive.ne' total
  obtain ⟨f, injective, respects⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp (by
      intro S
      let N := univ.filter fun b => ∃ a ∈ S, edge a b
      have mass_le : (S.card : ℝ) * mass ≤ (N.card : ℝ) * mass := calc
        _ = ∑ a ∈ S, plan.rowMass a := by simp [rows, nsmul_eq_mul]
        _ = ∑ a ∈ S, ∑ b ∈ N, plan.weight a b := by
          apply sum_congr rfl
          intro a ha
          symm
          apply sum_subset (subset_univ N)
          intro b _ hb
          exact plan.zero_off_edge a b (fun h => hb (mem_filter.mpr ⟨mem_univ b, a, ha, h⟩))
        _ = ∑ b ∈ N, ∑ a ∈ S, plan.weight a b := Finset.sum_comm
        _ ≤ ∑ b ∈ N, plan.colMass b := by
          apply sum_le_sum
          intro b _
          exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun a _ _ => plan.nonneg a b)
        _ = _ := by simp [cols, nsmul_eq_mul]
      exact_mod_cast le_of_mul_le_mul_right mass_le positive)
  have bijective := (Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, sameCard⟩
  exact ⟨Equiv.ofBijective f bijective, respects⟩

private theorem exact_of_equiv {mass : ℝ} (nonneg : 0 ≤ mass)
    (e : L ≃ R) (respects : ∀ a, edge a (e a)) :
    ∃ plan : SupportedWeights edge,
      (∀ a, plan.rowMass a = mass) ∧ (∀ b, plan.colMass b = mass) := by
  classical
  let plan : SupportedWeights edge :=
    { weight := fun a b => if e a = b then mass else 0
      nonneg := fun a b => by split <;> simp_all
      zero_off_edge := fun a b h => by
        apply ite_eq_right
        intro eq
        apply h
        rw [← eq]
        exact respects a }
  refine ⟨plan, ?_, ?_⟩
  · intro a
    simp [plan, SupportedWeights.rowMass]
  · intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    simp [plan, SupportedWeights.colMass]

/-- Lemma 5.2 on a finite relation with a common positive per-vertex mass. -/
private theorem controlledPlan_and_card_eq_iff_equiv {mass : ℝ} (positive : 0 < mass) :
    (ControlledPlan edge mass mass ∧ Fintype.card L = Fintype.card R) ↔
      ∃ e : L ≃ R, ∀ a, edge a (e a) := by
  constructor
  · rintro ⟨controlled, sameCard⟩
    have total : (Fintype.card L : ℝ) * mass = (Fintype.card R : ℝ) * mass := by rw [sameCard]
    obtain ⟨plan, rows, cols⟩ := (controlledPlan_iff_exact total).mp controlled
    exact exists_equiv_of_exact positive plan rows cols
  · rintro ⟨e, respects⟩
    have sameCard := Fintype.card_congr e
    have total : (Fintype.card L : ℝ) * mass = (Fintype.card R : ℝ) * mass := by rw [sameCard]
    exact ⟨(controlledPlan_iff_exact total).mpr (exact_of_equiv positive.le e respects), sameCard⟩

end FiniteTransport

section GraphLayers

variable {V : Type*} (G : SimpleGraph V) (x y : V)

def layerOffset : Layer → ℤ
  | .neg => -1
  | .zero => 0
  | .one => 1

/-- On distinct reachable centers, the layer targets implement the signed offsets
in the paper's edge definition for Bⁱ(x,y). -/
private theorem target_as_int (hne : x ≠ y) (hreach : G.Reachable x y) (i : Layer) :
    (target G x y i : ℤ) = (G.dist x y : ℤ) + layerOffset i := by
  have hd : G.dist x y ≠ 0 := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne, hreach⟩
  cases i <;> simp only [target, layerOffset] <;> omega

/-- The left part of Bⁱ(x,y) is Γⁱ_y(x), a layer of neighbors of x.
The right part is Γⁱ_x(y). The tags keep the two copies distinct. -/
def LayerEdge (i : Layer) (a : layerSet G x y i) (b : layerSet G y x i) : Prop :=
  (layerGraph G x y i).Adj (.inl a) (.inr b)

private theorem layerEdge_iff_dist (i : Layer) (a : layerSet G x y i) (b : layerSet G y x i) :
    LayerEdge G x y i a b ↔ G.dist a.val b.val = target G x y i :=
  Iff.rfl

theorem layerEdge_iff_dist_offset (hne : x ≠ y) (hreach : G.Reachable x y)
    (i : Layer) (a : layerSet G x y i) (b : layerSet G y x i) :
    LayerEdge G x y i a b ↔
      (G.dist a.val b.val : ℤ) = (G.dist x y : ℤ) + layerOffset i := by
  rw [layerEdge_iff_dist, ← target_as_int G x y hne hreach i]
  exact Int.ofNat_inj.symm

variable [Finite V]

/-- One layer of Definition 4.2, with reciprocal degrees as exact real masses. -/
def LayerControlledPlan (i : Layer) : Prop :=
  let : Fintype (layerSet G x y i) := Fintype.ofFinite _
  let : Fintype (layerSet G y x i) := Fintype.ofFinite _
  ControlledPlan (LayerEdge G x y i)
    (1 / (Nat.card (G.neighborSet x) : ℝ)) (1 / (Nat.card (G.neighborSet y) : ℝ))

/-- Definition 4.2 at distinct centers. -/
def ControlledAt : Prop :=
  x ≠ y ∧ ∀ i : Layer, LayerControlledPlan G x y i

/-- Definition 5.1 in terms of controlled transport. -/
def SourceTameAt : Prop :=
  ControlledAt G x y ∧
    (∀ i : Layer, Nat.card (layerSet G x y i) = Nat.card (layerSet G y x i)) ∧
    Nat.card (G.neighborSet x) = Nat.card (G.neighborSet y)

/-- Definition 5.3 adds the tagged minimum-cover condition. -/
def SourceStronglyTameAt : Prop :=
  SourceTameAt G x y ∧ CoveringCondition G x y

private theorem layerControlledPlan_and_card_eq_iff_matching (i : Layer)
    (degreeEq : Nat.card (G.neighborSet x) = Nat.card (G.neighborSet y))
    (degreePos : 0 < Nat.card (G.neighborSet x)) :
    (LayerControlledPlan G x y i ∧
      Nat.card (layerSet G x y i) = Nat.card (layerSet G y x i)) ↔
    LayerPerfectMatching G x y i := by
  let : Fintype (layerSet G x y i) := Fintype.ofFinite _
  let : Fintype (layerSet G y x i) := Fintype.ofFinite _
  have massPos : 0 < 1 / (Nat.card (G.neighborSet x) : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr degreePos)
  unfold LayerControlledPlan
  rw [← degreeEq, Nat.card_eq_fintype_card (α := layerSet G x y i),
    Nat.card_eq_fintype_card (α := layerSet G y x i)]
  exact (controlledPlan_and_card_eq_iff_equiv massPos).trans
    (layerPerfectMatching_iff_equiv G x y i).symm

/-- Lemma 5.2 identifies controlled tameness with equal degrees and layer matchings. -/
theorem sourceTameAt_iff_tameAt (hne : x ≠ y) (hreach : G.Reachable x y) :
    SourceTameAt G x y ↔ TameAt G x y := by
  have degreePos : 0 < Nat.card (G.neighborSet x) := by
    obtain ⟨z, hz⟩ := hreach.nonempty_neighborSet_left hne
    let : Nonempty (G.neighborSet x) := ⟨⟨z, hz⟩⟩
    exact Nat.card_pos
  constructor
  · rintro ⟨⟨_, controlled⟩, cards, degrees⟩
    exact ⟨degrees, fun i =>
      (layerControlledPlan_and_card_eq_iff_matching G x y i degrees degreePos).mp
        ⟨controlled i, cards i⟩⟩
  · rintro ⟨degrees, matching⟩
    have layers i :=
      (layerControlledPlan_and_card_eq_iff_matching G x y i degrees degreePos).mpr (matching i)
    exact ⟨⟨hne, fun i => (layers i).1⟩, fun i => (layers i).2, degrees⟩

theorem sourceStronglyTameAt_iff_stronglyTameAt (hne : x ≠ y) (hreach : G.Reachable x y) :
    SourceStronglyTameAt G x y ↔ StronglyTameAt G x y :=
  and_congr_left' (sourceTameAt_iff_tameAt G x y hne hreach)

end GraphLayers

section KneserQuestion

variable {n k : ℕ}

/-- Definition 5.1 at every distinct Kneser pair in the range of Question 9.1. -/
theorem kneser_sourceTame_iff (hmin : 2 * k + 1 ≤ n) (hmax : n ≤ 3 * k - 2) :
    (∀ A B : Vertex n k, A ≠ B → SourceTameAt (graph (by omega : 0 < k)) A B) ↔
      width n k = 1 ∨ (width n k = 2 ∧ k % 4 ≠ 3) := by
  refine Iff.trans ?_ (kneser_tame_iff hmin hmax)
  exact forall_congr' fun A => forall_congr' fun B => forall_congr' fun hne =>
    sourceTameAt_iff_tameAt _ A B hne (reachable (by omega) (by omega) A B)

/-- Definition 5.3 at every distinct Kneser pair in the range of Question 9.1. -/
theorem kneser_sourceStronglyTame_iff (hmin : 2 * k + 1 ≤ n) (hmax : n ≤ 3 * k - 2) :
    (∀ A B : Vertex n k, A ≠ B → SourceStronglyTameAt (graph (by omega : 0 < k)) A B) ↔
      width n k = 1 ∨ (width n k = 2 ∧ k % 4 ≠ 3) := by
  refine Iff.trans ?_ (kneser_stronglyTame_iff hmin hmax)
  exact forall_congr' fun A => forall_congr' fun B => forall_congr' fun hne =>
    sourceStronglyTameAt_iff_stronglyTameAt _ A B hne (reachable (by omega) (by omega) A B)

end KneserQuestion

end Transport
end D5.S3.Combinatorics.Graph.Kneser
