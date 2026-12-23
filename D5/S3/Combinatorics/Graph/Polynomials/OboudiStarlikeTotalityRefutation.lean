/- GID: D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation.claim; result=D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation.result; claim=D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation.claim
   digest: Two starlike trees of order fourteen and maximum degree four are incomparable. -/

import D5.S3.Combinatorics.Graph.Polynomials.OboudiStarlikeOrderRefutation
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Counterexample to the totality guess before Conjecture 3 in §6 of
Oboudi, arXiv:1303.3222v1. The weak order is defined in §3. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Polynomials.OboudiStarlikeTotalityRefutation

open Finset Polynomial SimpleGraph
open D5.S3.Combinatorics.Graph.Polynomials.OboudiStarlikeOrderRefutation
  (ArmVertex HasArms independencePolynomial)
open scoped Polynomial

private def HasEndpointArms {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin k → ℕ) : Prop :=
  ∃ label : Option (ArmVertex a) ≃ Fin n,
    G.degree (label none) = k ∧
    (∀ u : ArmVertex a, G.Adj (label none) (label (some u)) ↔ u.2.val = 0) ∧
    ∀ u v : ArmVertex a,
      G.Adj (label (some u)) (label (some v)) ↔
        u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)

/-- The interval clause of `GraphGreater` gives Oboudi's weak comparison.
The greatest root belongs to the first tree. -/
def GraphAtLeast {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∃ ξ : ℝ, IsGreatest {x | (independencePolynomial G).eval x = 0} ξ ∧
    ∀ x ∈ Set.Icc ξ 0, (independencePolynomial G).eval x ≤ (independencePolynomial H).eval x

/-- Totality on starlike trees of each fixed vertex order and maximum degree. -/
def claim : Prop := by
  classical
  exact ∀ (n k : ℕ) (a b : Fin k → ℕ) (G H : SimpleGraph (Fin n)),
    Antitone a → Antitone b → (∀ i, 2 ≤ a i) → (∀ i, 2 ≤ b i) →
    G.IsTree → H.IsTree → G.maxDegree = k → H.maxDegree = k →
    HasEndpointArms G a → HasEndpointArms H b → (GraphAtLeast G H ∨ GraphAtLeast H G)

private def a : Fin 4 → ℕ := ![8, 3, 3, 3]
private def b : Fin 4 → ℕ := ![5, 5, 5, 2]

private def graph (parent : Fin 14 → Fin 14) : SimpleGraph (Fin 14) where
  Adj u v := (u < v ∧ parent v = u) ∨ (v < u ∧ parent u = v)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.1)⟩

private instance graphDecidable (parent : Fin 14 → Fin 14) : DecidableRel (graph parent).Adj :=
  fun u v => inferInstanceAs (Decidable ((u < v ∧ parent v = u) ∨ (v < u ∧ parent u = v)))

private def parentA : Fin 14 → Fin 14 := ![0, 0, 1, 2, 3, 4, 5, 6, 0, 8, 0, 10, 0, 12]
private def parentB : Fin 14 → Fin 14 := ![0, 0, 1, 2, 3, 0, 5, 6, 7, 0, 9, 10, 11, 0]

private theorem parentA_lt : ∀ v, v ≠ 0 → parentA v < v := by decide
private theorem parentB_lt : ∀ v, v ≠ 0 → parentB v < v := by decide

private theorem connected_graph (parent : Fin 14 → Fin 14)
    (hparent : ∀ v, v ≠ 0 → parent v < v) : (graph parent).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, fun v => Reachable.symm ?_⟩
  generalize h : v.val = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    by_cases hv : v = 0
    · subst v
      exact Reachable.rfl
    · have hp := hparent v hv
      have he : (graph parent).Adj v (parent v) := Or.inr ⟨hp, rfl⟩
      exact he.reachable.trans (ih _ (h ▸ hp) _ rfl)

private theorem treeA : (graph parentA).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected_graph parentA parentA_lt, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  decide

private theorem treeB : (graph parentB).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected_graph parentB parentB_lt, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  decide

private def labelA : Option (ArmVertex a) → Fin 14
  | none => 0
  | some ⟨i, j⟩ => (![1, 8, 10, 12] : Fin 4 → Fin 14) i + Fin.ofNat 14 j.val

private def labelB : Option (ArmVertex b) → Fin 14
  | none => 0
  | some ⟨i, j⟩ => (![1, 5, 9, 13] : Fin 4 → Fin 14) i + Fin.ofNat 14 j.val

private theorem endpointArmsA : HasEndpointArms (graph parentA) a := by
  have hlabel : Function.Bijective labelA := ⟨by decide, by decide⟩
  refine ⟨Equiv.ofBijective labelA hlabel, ?_, ?_, ?_⟩
  · change (graph parentA).degree 0 = 4
    decide
  · change ∀ u : ArmVertex a, (graph parentA).Adj 0 (labelA (some u)) ↔ u.2.val = 0
    decide
  · change ∀ u v : ArmVertex a, (graph parentA).Adj (labelA (some u)) (labelA (some v)) ↔ _
    decide

private theorem endpointArmsB : HasEndpointArms (graph parentB) b := by
  have hlabel : Function.Bijective labelB := ⟨by decide, by decide⟩
  refine ⟨Equiv.ofBijective labelB hlabel, ?_, ?_, ?_⟩
  · change (graph parentB).degree 0 = 4
    decide
  · change ∀ u : ArmVertex b, (graph parentB).Adj 0 (labelB (some u)) ↔ u.2.val = 0
    decide
  · change ∀ u v : ArmVertex b, (graph parentB).Adj (labelB (some u)) (labelB (some v)) ↔ _
    decide

private theorem maxDegreeA : (graph parentA).maxDegree = 4 := by decide
private theorem maxDegreeB : (graph parentB).maxDegree = 4 := by decide

-- The deletion and disjoint-union bijections follow ConsecutiveViolationTree.
section Counting

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def independentSubsets (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter (fun S => G.IsIndepSet (S : Set V))

private theorem mem_independentSubsets (U S : Finset V) :
    S ∈ independentSubsets G U ↔ S ⊆ U ∧ G.IsIndepSet (S : Set V) := by
  simp [independentSubsets]

/-- The independence polynomial of the induced domain, evaluated at `x`. -/
private noncomputable def evalWithin (U : Finset V) (x : ℝ) : ℝ :=
  ∑ S ∈ independentSubsets G U, x ^ S.card

private def away (U : Finset V) (v : V) : Finset V :=
  (U.erase v).filter fun u => ¬G.Adj v u

private theorem evalWithin_delete (U : Finset V) {v : V} (hv : v ∈ U) (x : ℝ) :
    evalWithin G U x = evalWithin G (U.erase v) x + x * evalWithin G (away G U v) x := by
  have hout : (independentSubsets G U).filter (v ∉ ·) = independentSubsets G (U.erase v) := by
    ext S
    simp only [mem_filter, mem_independentSubsets, subset_erase]
    tauto
  have hmap :
      ∑ S ∈ (independentSubsets G U).filter (v ∈ ·), x ^ S.card =
        ∑ T ∈ independentSubsets G (away G U v), x ^ (T.card + 1) := by
    refine sum_nbij' (·.erase v) (insert v) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hs, hvs⟩ := mem_filter.mp hS
      obtain ⟨hsub, hi⟩ := (mem_independentSubsets G U S).mp hs
      refine (mem_independentSubsets G _ _).mpr ⟨?_, hi.mono (erase_subset _ _)⟩
      intro u hu
      obtain ⟨hne, huS⟩ := mem_erase.mp hu
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hsub huS⟩, hi hvs huS hne.symm⟩
    · intro T hT
      obtain ⟨hsub, hi⟩ := (mem_independentSubsets G _ _).mp hT
      have haway (u : V) (hu : u ∈ T) := mem_filter.mp (hsub hu)
      refine mem_filter.mpr ⟨(mem_independentSubsets G _ _).mpr ⟨?_, ?_⟩, mem_insert_self ..⟩
      · exact insert_subset_iff.mpr ⟨hv, fun u hu => mem_of_mem_erase (haway u hu).1⟩
      · rw [SimpleGraph.isIndepSet_iff, coe_insert, Set.pairwise_insert]
        exact ⟨hi, fun u hu _ => ⟨(haway u hu).2, fun h => (haway u hu).2 h.symm⟩⟩
    · exact fun S hS => insert_erase (mem_filter.mp hS).2
    · intro T hT
      exact erase_insert (fun h => (notMem_erase v U) (mem_filter.mp
        ((mem_independentSubsets G _ _).mp hT |>.1 h)).1)
    · intro S hS
      rw [card_erase_add_one (mem_filter.mp hS).2]
  unfold evalWithin
  rw [← sum_filter_add_sum_filter_not (s := independentSubsets G U) (p := (v ∈ ·)),
    hout, hmap, add_comm, mul_sum]
  simp [pow_succ, mul_comm]

private theorem evalWithin_union (U T : Finset V) (hd : Disjoint U T)
    (hn : ∀ u ∈ U, ∀ v ∈ T, ¬G.Adj u v) (x : ℝ) :
    evalWithin G (U ∪ T) x = evalWithin G U x * evalWithin G T x := by
  classical
  unfold evalWithin
  rw [sum_mul_sum, ← sum_product (f := fun p : Finset V × Finset V =>
    x ^ p.1.card * x ^ p.2.card)]
  refine sum_nbij' (fun S => (S ∩ U, S ∩ T)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hi := ((mem_independentSubsets G _ _).mp hS).2
    exact mem_product.mpr ⟨
      (mem_independentSubsets G _ _).mpr ⟨inter_subset_right, hi.mono inter_subset_left⟩,
      (mem_independentSubsets G _ _).mpr ⟨inter_subset_right, hi.mono inter_subset_left⟩⟩
  · intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    obtain ⟨hpu, hi₁⟩ := (mem_independentSubsets G _ _).mp h₁
    obtain ⟨hpt, hi₂⟩ := (mem_independentSubsets G _ _).mp h₂
    refine (mem_independentSubsets G _ _).mpr ⟨union_subset_union hpu hpt, ?_⟩
    rw [SimpleGraph.isIndepSet_iff, coe_union, Set.pairwise_union]
    exact ⟨hi₁, hi₂, fun x hx y hy _ => ⟨hn x (hpu hx) y (hpt hy),
      fun h => hn x (hpu hx) y (hpt hy) h.symm⟩⟩
  · intro S hS
    rw [← inter_union_distrib_left, inter_eq_left.mpr ((mem_independentSubsets G _ _).mp hS).1]
  · intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    have hpu := ((mem_independentSubsets G _ _).mp h₁).1
    have hpt := ((mem_independentSubsets G _ _).mp h₂).1
    have hd₁ := disjoint_of_subset_left hpu hd
    have hd₂ := disjoint_of_subset_left hpt hd.symm
    exact Prod.ext
      (by change (p.1 ∪ p.2) ∩ U = p.1
          rw [union_inter_distrib_right, inter_eq_left.mpr hpu, disjoint_iff_inter_eq_empty.mp hd₂,
          union_empty])
      (by change (p.1 ∪ p.2) ∩ T = p.2
          rw [union_inter_distrib_right, inter_eq_left.mpr hpt, disjoint_iff_inter_eq_empty.mp hd₁,
          empty_union])
  · intro S hS
    have hsu : S ∩ U ∪ S ∩ T = S := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr ((mem_independentSubsets G _ _).mp hS).1]
    rw [← pow_add, ← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right), hsu]

private def independentOfSize (U : Finset V) (r : ℕ) : Finset (Finset V) :=
  (U.powersetCard r).filter (fun S => G.IsIndepSet (S : Set V))

private theorem evalWithin_by_size (U : Finset V) {n : ℕ} (hn : U.card ≤ n) (x : ℝ) :
    evalWithin G U x = ∑ r ∈ range (n + 1), ((independentOfSize G U r).card : ℝ) * x ^ r := by
  have hsize (S : Finset V) (hS : S ∈ independentSubsets G U) : S.card ∈ range (n + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card ((mem_independentSubsets G U S).mp hS).1).trans hn))
  unfold evalWithin
  rw [← sum_fiberwise_of_maps_to' hsize (fun r => x ^ r)]
  apply sum_congr rfl
  intro r _
  have hfilter : (independentSubsets G U).filter (fun S => S.card = r) =
      independentOfSize G U r := by
    ext S
    simp only [mem_filter, mem_independentSubsets, independentOfSize, mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [hfilter, sum_const, nsmul_eq_mul]

end Counting

private theorem eval_independencePolynomial {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x : ℝ) :
    (independencePolynomial G).eval x = evalWithin G univ x := by
  rw [evalWithin_by_size G univ (n := n) (by simp)]
  simp only [independencePolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply sum_congr rfl
  intro r _
  have hsets : G.indepSetFinset r = independentOfSize G univ r := by
    ext S
    simp only [mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff, independentOfSize,
      mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
  rw [hsets]

-- The first four sets are the arms. The last four omit the center's neighbors.
private def armSetsA : Fin 8 → Finset (Fin 14) :=
  ![{1, 2, 3, 4, 5, 6, 7}, {8, 9}, {10, 11}, {12, 13},
    {2, 3, 4, 5, 6, 7}, {9}, {11}, {13}]

private def armCountsA : Fin 8 → Fin 8 → ℕ :=
  ![![1, 7, 15, 10, 1, 0, 0, 0],
    ![1, 2, 0, 0, 0, 0, 0, 0],
    ![1, 2, 0, 0, 0, 0, 0, 0],
    ![1, 2, 0, 0, 0, 0, 0, 0],
    ![1, 6, 10, 4, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem armCountsA_correct (i r : Fin 8) :
    (independentOfSize (graph parentA) (armSetsA i) r.val).card = armCountsA i r := by
  fin_cases i <;> fin_cases r <;> decide

private theorem evalArmA (i : Fin 8) (x : ℝ) :
    evalWithin (graph parentA) (armSetsA i) x =
      ∑ r : Fin 8, (armCountsA i r : ℝ) * x ^ r.val := by
  have hsize : ∀ j : Fin 8, (armSetsA j).card ≤ 7 := by decide
  rw [evalWithin_by_size _ _ (hsize i), ← Fin.sum_univ_eq_sum_range]
  simp only [armCountsA_correct]

private theorem evalA (x : ℝ) : (independencePolynomial (graph parentA)).eval x =
    1 + 14*x + 78*x^2 + 223*x^3 + 350*x^4 + 294*x^5 + 114*x^6 + 12*x^7 := by
  rw [eval_independencePolynomial, evalWithin_delete _ univ (v := 0) (mem_univ _) x]
  have hout : (univ : Finset (Fin 14)).erase 0 =
      armSetsA 0 ∪ armSetsA 1 ∪ armSetsA 2 ∪ armSetsA 3 := by decide
  have hin : away (graph parentA) univ 0 =
      armSetsA 4 ∪ armSetsA 5 ∪ armSetsA 6 ∪ armSetsA 7 := by decide
  rw [hout, hin]
  rw [evalWithin_union (graph parentA) (armSetsA 0 ∪ armSetsA 1 ∪ armSetsA 2)
    (armSetsA 3) (by decide) (by decide) x]
  rw [evalWithin_union (graph parentA) (armSetsA 0 ∪ armSetsA 1)
    (armSetsA 2) (by decide) (by decide) x]
  rw [evalWithin_union (graph parentA) (armSetsA 0)
    (armSetsA 1) (by decide) (by decide) x]
  rw [evalWithin_union (graph parentA) (armSetsA 4 ∪ armSetsA 5 ∪ armSetsA 6)
    (armSetsA 7) (by decide) (by decide) x]
  rw [evalWithin_union (graph parentA) (armSetsA 4 ∪ armSetsA 5)
    (armSetsA 6) (by decide) (by decide) x]
  rw [evalWithin_union (graph parentA) (armSetsA 4)
    (armSetsA 5) (by decide) (by decide) x]
  simp only [evalArmA, armCountsA, Fin.sum_univ_succ, Fin.val_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num
  ring

private def armSetsB : Fin 8 → Finset (Fin 14) :=
  ![{1, 2, 3, 4}, {5, 6, 7, 8}, {9, 10, 11, 12}, {13},
    {2, 3, 4}, {6, 7, 8}, {10, 11, 12}, ∅]

private def armCountsB : Fin 8 → Fin 8 → ℕ :=
  ![![1, 4, 3, 0, 0, 0, 0, 0],
    ![1, 4, 3, 0, 0, 0, 0, 0],
    ![1, 4, 3, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0],
    ![1, 3, 1, 0, 0, 0, 0, 0],
    ![1, 3, 1, 0, 0, 0, 0, 0],
    ![1, 3, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem armCountsB_correct (i r : Fin 8) :
    (independentOfSize (graph parentB) (armSetsB i) r.val).card = armCountsB i r := by
  fin_cases i <;> fin_cases r <;> decide

private theorem evalArmB (i : Fin 8) (x : ℝ) :
    evalWithin (graph parentB) (armSetsB i) x =
      ∑ r : Fin 8, (armCountsB i r : ℝ) * x ^ r.val := by
  have hsize : ∀ j : Fin 8, (armSetsB j).card ≤ 7 := by decide
  rw [evalWithin_by_size _ _ (hsize i), ← Fin.sum_univ_eq_sum_range]
  simp only [armCountsB_correct]

private theorem evalB (x : ℝ) : (independencePolynomial (graph parentB)).eval x =
    1 + 14*x + 78*x^2 + 223*x^3 + 352*x^4 + 309*x^5 + 144*x^6 + 28*x^7 := by
  rw [eval_independencePolynomial, evalWithin_delete _ univ (v := 0) (mem_univ _) x]
  have hout : (univ : Finset (Fin 14)).erase 0 =
      armSetsB 0 ∪ armSetsB 1 ∪ armSetsB 2 ∪ armSetsB 3 := by decide
  have hin : away (graph parentB) univ 0 =
      armSetsB 4 ∪ armSetsB 5 ∪ armSetsB 6 ∪ armSetsB 7 := by decide
  rw [hout, hin]
  rw [evalWithin_union (graph parentB) (armSetsB 0 ∪ armSetsB 1 ∪ armSetsB 2)
    (armSetsB 3) (by decide) (by decide) x]
  rw [evalWithin_union (graph parentB) (armSetsB 0 ∪ armSetsB 1)
    (armSetsB 2) (by decide) (by decide) x]
  rw [evalWithin_union (graph parentB) (armSetsB 0)
    (armSetsB 1) (by decide) (by decide) x]
  rw [evalWithin_union (graph parentB) (armSetsB 4 ∪ armSetsB 5 ∪ armSetsB 6)
    (armSetsB 7) (by decide) (by decide) x]
  rw [evalWithin_union (graph parentB) (armSetsB 4 ∪ armSetsB 5)
    (armSetsB 6) (by decide) (by decide) x]
  rw [evalWithin_union (graph parentB) (armSetsB 4)
    (armSetsB 5) (by decide) (by decide) x]
  simp only [evalArmB, armCountsB, Fin.sum_univ_succ, Fin.val_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num
  ring

private theorem evalA_pos (x : ℝ) (hx : -(2 / 9 : ℝ) ≤ x) :
    0 < (independencePolynomial (graph parentA)).eval x := by
  let t : ℝ := 9*x + 2
  have ht : 0 ≤ t := by
    dsimp [t]
    linarith
  have hshift : (9 : ℝ)^7 * (independencePolynomial (graph parentA)).eval x =
      5565 + 122826*t + 283860*t^2 + 217023*t^3 +
        75210*t^4 + 12510*t^5 + 858*t^6 + 12*t^7 := by
    rw [evalA]
    dsimp [t]
    ring
  apply pos_of_mul_pos_right (a := (9 : ℝ)^7)
  · rw [hshift]
    positivity
  · norm_num

private theorem evalB_pos (x : ℝ) (hx : -(2 / 9 : ℝ) ≤ x) :
    0 < (independencePolynomial (graph parentB)).eval x := by
  let t : ℝ := 9*x + 2
  have ht : 0 ≤ t := by
    dsimp [t]
    linarith
  have hshift : (9 : ℝ)^7 * (independencePolynomial (graph parentB)).eval x =
      5245 + 128698*t + 275700*t^2 + 219719*t^3 +
        76238*t^4 + 11829*t^5 + 904*t^6 + 28*t^7 := by
    rw [evalB]
    dsimp [t]
    ring
  apply pos_of_mul_pos_right (a := (9 : ℝ)^7)
  · rw [hshift]
    positivity
  · norm_num

private theorem greatestRoot (p : ℝ[X]) (hneg : p.eval (-(1 / 4 : ℝ)) < 0)
    (hpos : ∀ x : ℝ, -(2 / 9 : ℝ) ≤ x → 0 < p.eval x) :
    ∃ ξ : ℝ, IsGreatest {x | p.eval x = 0} ξ ∧ ξ ∈ Set.Ioo (-(1 / 4 : ℝ)) (-(2 / 9 : ℝ)) := by
  classical
  have hp : p ≠ 0 := by
    intro heq
    rw [heq, eval_zero] at hneg
    exact lt_irrefl _ hneg
  have hab : -(1 / 4 : ℝ) ≤ -(2 / 9 : ℝ) := by norm_num
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hab p.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hneg.le, (hpos _ le_rfl).le⟩)
  have hmem (x : ℝ) : x ∈ p.roots.toFinset ↔ p.eval x = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    rfl
  have hnonempty : p.roots.toFinset.Nonempty := ⟨r, (hmem r).mpr hr0⟩
  obtain ⟨hm, hle⟩ := Finset.isGreatest_max' p.roots.toFinset hnonempty
  have hξ0 := (hmem _).mp hm
  refine ⟨_, ⟨hξ0, fun x hx => hle ((hmem x).mpr hx)⟩, ?_, ?_⟩
  · have hleft : -(1 / 4 : ℝ) < r := by
      refine lt_of_le_of_ne hr.1 ?_
      intro heq
      rw [← heq] at hr0
      exact (ne_of_lt hneg) hr0
    exact hleft.trans_le (hle ((hmem r).mpr hr0))
  · by_contra! hbound
    exact (ne_of_gt (hpos _ hbound)) hξ0

private theorem difference (x : ℝ) :
    (independencePolynomial (graph parentB)).eval x -
      (independencePolynomial (graph parentA)).eval x = x^4 * (2*x + 1) * (8*x^2 + 11*x + 2) := by
  rw [evalA, evalB]
  ring

private theorem notGraphAtLeast_of_eval {n : ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {ξ x : ℝ}
    (hξ : IsGreatest {y | (independencePolynomial G).eval y = 0} ξ)
    (hx : x ∈ Set.Icc ξ 0)
    (hval : (independencePolynomial H).eval x < (independencePolynomial G).eval x) :
    ¬ GraphAtLeast G H := by
  intro h
  obtain ⟨η, hη, hle⟩ := h
  have heq : η = ξ := le_antisymm (hξ.2 hη.1) (hη.2 hξ.1)
  subst η
  exact (not_lt_of_ge (hle x hx)) hval

/-- The literal negation of the fixed-order, fixed-degree totality guess. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨ξA, hξA, hintervalA⟩ :=
    greatestRoot (independencePolynomial (graph parentA)) (by rw [evalA]; norm_num) evalA_pos
  obtain ⟨ξB, hξB, hintervalB⟩ :=
    greatestRoot (independencePolynomial (graph parentB)) (by rw [evalB]; norm_num) evalB_pos
  have hAB : ¬ GraphAtLeast (graph parentA) (graph parentB) := by
    refine notGraphAtLeast_of_eval (x := -(2 / 9 : ℝ)) hξA
      ⟨hintervalA.2.le, by norm_num⟩ ?_
    apply sub_neg.mp
    rw [difference]
    norm_num
  have hBA : ¬ GraphAtLeast (graph parentB) (graph parentA) := by
    refine notGraphAtLeast_of_eval (x := -(1 / 5 : ℝ)) hξB
      ⟨hintervalB.2.le.trans (by norm_num), by norm_num⟩ ?_
    apply sub_pos.mp
    rw [difference]
    norm_num
  have ha : (fun u v => Classical.propDecidable ((graph parentA).Adj u v)) =
      graphDecidable parentA := Subsingleton.elim _ _
  have hb : (fun u v => Classical.propDecidable ((graph parentB).Adj u v)) =
      graphDecidable parentB := Subsingleton.elim _ _
  have htotal := h 14 4 a b (graph parentA) (graph parentB)
  rw [ha, hb] at htotal
  exact (htotal (by decide) (by decide) (by decide) (by decide)
    treeA treeB maxDegreeA maxDegreeB endpointArmsA endpointArmsB).elim hAB hBA

end D5.S3.Combinatorics.Graph.Polynomials.OboudiStarlikeTotalityRefutation
