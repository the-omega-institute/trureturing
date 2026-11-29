/- GID: D5/S3/Quantum/AURICOmega/FiniteGroupHeapDiscrepancy
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteGroupHeapDiscrepancy
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Bound the heap discrepancy of finite groups with different involution counts. -/

module

import OmegaBuild.Commands
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
A bijection between finite groups with different numbers of nonidentity involutions
disagrees with the heap operation on at least one quarter of all ordered triples.
-/

compile_only_with_mathlib

public section

namespace D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy

open Finset
open scoped BigOperators

private noncomputable def satisfying {α : Type*} [Fintype α] (P : α → Prop) : Finset α :=
  @Finset.filter α P (fun a => Classical.propDecidable (P a)) univ

private noncomputable def count {α : Type*} [Fintype α] (P : α → Prop) : ℕ :=
  (satisfying P).card

/-- The number of elements of order two. -/
@[expose] noncomputable def nonidentityInvolutionCount (G : Type*) [Group G] [Fintype G] : ℕ :=
  let P := fun h : G => h ≠ 1 ∧ h * h = 1
  (@Finset.filter G P (fun h => Classical.propDecidable (P h)) univ).card

/-- The number of ordered triples on which the bijection fails to preserve `x * y⁻¹ * z`. -/
@[expose] noncomputable def heapDiscrepancyCount {G H : Type*} [Group G] [Group H]
    [Fintype G] (p : G ≃ H) : ℕ :=
  let P := fun t : G × G × G =>
    p (t.1 * t.2.1⁻¹ * t.2.2) ≠ p t.1 * (p t.2.1)⁻¹ * p t.2.2
  (@Finset.filter (G × G × G) P (fun t => Classical.propDecidable (P t)) univ).card

private theorem count_congr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {P : α → Prop} {Q : β → Prop} (h : ∀ a, P a ↔ Q (e a)) : count P = count Q := by
  classical
  apply card_equiv e
  simpa only [satisfying, mem_filter, mem_univ, true_and] using h

private theorem count_not {α : Type*} [Fintype α] (P : α → Prop) :
    count P + count (fun a => ¬ P a) = Fintype.card α := by
  exact @card_filter_add_card_filter_not α univ P
    (fun a => Classical.propDecidable (P a)) (fun a => Classical.propDecidable (¬ P a))

private theorem count_prod {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop) :
    count (fun t : α × β => P t.1 t.2) = ∑ a : α, count (P a) := by
  simp only [count, satisfying, Finset.card_filter, Fintype.sum_prod_type]

private theorem count_le_add_count {α : Type*} [Fintype α] (P Q R : α → Prop)
    (h : ∀ a, P a → Q a ∨ R a) : count P ≤ count Q + count R := by
  classical
  have hsub : satisfying P ⊆ satisfying Q ∪ satisfying R := by
    simpa only [satisfying, subset_iff, mem_filter, mem_univ, true_and, mem_union] using h
  exact (card_le_card hsub).trans (card_union_le _ _)

private theorem exists_common_of_majority {α : Type*} [Fintype α] {P Q : α → Prop}
    (hP : Fintype.card α < 2 * count P) (hQ : Fintype.card α < 2 * count Q) :
    ∃ a, P a ∧ Q a := by
  classical
  by_contra! h
  have hsub : satisfying P ⊆ satisfying (fun a => ¬ Q a) := by
    simpa only [satisfying, subset_iff, mem_filter, mem_univ, true_and] using h
  have hle : count P ≤ count (fun a => ¬ Q a) := card_le_card hsub
  have hsum := count_not Q
  omega

variable {G H : Type*} [Group G] [Group H]

private def leftRow (p : G ≃ H) (h y : G) : H := p (h * y) * (p y)⁻¹

private def rightRow (p : G ≃ H) (g y : G) : H := (p y)⁻¹ * p (y * g)

private theorem leftRow_mul_of_sq_one (p : G ≃ H) {h : G} (hh : h * h = 1) (y : G) :
    leftRow p h (h * y) = (leftRow p h y)⁻¹ := by
  simp only [leftRow, ← mul_assoc, hh, one_mul, mul_inv_rev, inv_inv]

private theorem leftRow_injective (p : G ≃ H) (y : G) :
    Function.Injective (fun h => leftRow p h y) := by
  intro h k heq
  exact mul_right_cancel (p.injective (mul_right_cancel heq))

private theorem leftRow_majority_involution [Fintype G] (p : G ≃ H) {h : G} {d : H}
    (hne : h ≠ 1) (hh : h * h = 1)
    (hd : Fintype.card G < 2 * count (fun y => leftRow p h y = d)) :
    d ≠ 1 ∧ d * d = 1 := by
  have hcount : count (fun y => leftRow p h y = d) =
      count (fun y => leftRow p h y = d⁻¹) :=
    count_congr (Equiv.mulLeft h) fun y => by
      change leftRow p h y = d ↔ leftRow p h (h * y) = d⁻¹
      rw [leftRow_mul_of_sq_one p hh, inv_inj]
  have hd' : Fintype.card G < 2 * count (fun y => leftRow p h y = d⁻¹) := hcount ▸ hd
  obtain ⟨y, hy, hy'⟩ := exists_common_of_majority hd hd'
  refine ⟨?_, mul_eq_one_iff_eq_inv.mpr (hy.symm.trans hy')⟩
  intro hd1
  apply hne
  apply leftRow_injective p y
  simpa only [leftRow, one_mul, mul_inv_cancel] using hy.trans hd1

private theorem exists_leftRow_without_majority [Fintype G] [Fintype H] (p : G ≃ H)
    (hcard : nonidentityInvolutionCount H < nonidentityInvolutionCount G) :
    ∃ h : {h : G // h ≠ 1 ∧ h * h = 1},
      ∀ d : H, 2 * count (fun y => leftRow p h.val y = d) ≤ Fintype.card G := by
  classical
  by_contra! hmajority
  choose d hd using hmajority
  -- Two rows with the same majority value would share that value at some input.
  let f (h : {h : G // h ≠ 1 ∧ h * h = 1}) : {d : H // d ≠ 1 ∧ d * d = 1} :=
    ⟨d h, leftRow_majority_involution p h.property.1 h.property.2 (hd h)⟩
  have hf : Function.Injective f := by
    intro h k heq
    have hdk : d h = d k := congrArg Subtype.val heq
    obtain ⟨y, hy, hk⟩ := exists_common_of_majority (hd h) (hd k)
    exact Subtype.ext (leftRow_injective p y (hy.trans (hdk.trans hk.symm)))
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_of_subtype (satisfying fun h : G => h ≠ 1 ∧ h * h = 1)
      (by simp [satisfying]),
    Fintype.card_of_subtype (satisfying fun d : H => d ≠ 1 ∧ d * d = 1)
      (by simp [satisfying])] at hle
  exact (Nat.not_lt_of_ge hle) hcard

private theorem leftRow_eq_iff_rightRow_eq (p : G ≃ H) (h y g : G) :
    leftRow p h y = leftRow p h (y * g) ↔ rightRow p g y = rightRow p g (h * y) := by
  simp only [leftRow, rightRow, mul_assoc h]
  rw [eq_mul_inv_iff_mul_eq, mul_assoc]
  exact eq_comm.trans ((inv_mul_eq_iff_eq_mul (a := p (h * y))).symm.trans eq_comm)

private def heapCoordinates : (G × G × G) ≃ (G × G × G) where
  toFun t := (t.2.1, t.2.2, t.2.2 * t.1)
  invFun t := (t.2.1⁻¹ * t.2.2, t.1, t.2.1)
  left_inv t := by simp
  right_inv t := by simp

private theorem heapDiscrepancyCount_eq_sum [Fintype G] (p : G ≃ H) :
    heapDiscrepancyCount p =
      ∑ g : G, count (fun t : G × G => rightRow p g t.1 ≠ rightRow p g t.2) := by
  -- Write the original third coordinate as y * g.
  rw [← count_prod (fun g (t : G × G) => rightRow p g t.1 ≠ rightRow p g t.2)]
  refine (count_congr heapCoordinates (P := fun t : G × G × G =>
    rightRow p t.1 t.2.1 ≠ rightRow p t.1 t.2.2) ?_).symm
  rintro ⟨g, x, y⟩
  change rightRow p g x ≠ rightRow p g y ↔
    p (x * y⁻¹ * (y * g)) ≠ p x * (p y)⁻¹ * p (y * g)
  simp only [rightRow, ne_eq, mul_assoc, inv_mul_cancel_left, inv_mul_eq_iff_eq_mul]

private theorem le_twice_row_disagreements [Fintype G] (p : G ≃ H) (h : G)
    (hmajority : ∀ d : H, 2 * count (fun y => leftRow p h y = d) ≤ Fintype.card G) :
    Fintype.card G * Fintype.card G ≤
      2 * ∑ g : G, count (fun y => rightRow p g y ≠ rightRow p g (h * y)) := by
  -- Reindex (g, y) by (y, y * g) and count disagreements with the left row at y.
  have hreindex :
      (∑ g : G, count (fun y => rightRow p g y ≠ rightRow p g (h * y))) =
        ∑ y : G, count (fun z => leftRow p h z ≠ leftRow p h y) := by
    rw [← count_prod (fun g y => rightRow p g y ≠ rightRow p g (h * y))]
    trans count (fun t : G × G => leftRow p h t.2 ≠ leftRow p h t.1)
    · refine count_congr ((Equiv.prodComm G G).trans
        (Equiv.prodCongrRight fun y => Equiv.mulLeft y)) ?_
      rintro ⟨g, y⟩
      exact (leftRow_eq_iff_rightRow_eq p h y g).not.symm.trans ne_comm
    · exact count_prod (fun y z => leftRow p h z ≠ leftRow p h y)
  rw [hreindex, Finset.mul_sum]
  calc
    Fintype.card G * Fintype.card G = ∑ _ : G, Fintype.card G := by simp
    _ ≤ ∑ y : G, 2 * count (fun z => leftRow p h z ≠ leftRow p h y) := by
      apply Finset.sum_le_sum
      intro y _
      have hsum := count_not (fun z => leftRow p h z = leftRow p h y)
      have hbound := hmajority (leftRow p h y)
      simp only [ne_eq]
      omega

private theorem mul_row_disagreements_le [Fintype G] (p : G ≃ H) (h g : G) :
    Fintype.card G * count (fun y => rightRow p g y ≠ rightRow p g (h * y)) ≤
      2 * count (fun t : G × G => rightRow p g t.1 ≠ rightRow p g t.2) := by
  let r := rightRow p g
  have htriangle (x : G) :
      count (fun y => r y ≠ r (h * y)) ≤ 2 * count (fun y => r x ≠ r y) := by
    have hreindex : count (fun y => r x ≠ r y) = count (fun y => r x ≠ r (h * y)) :=
      (count_congr (Equiv.mulLeft h) (P := fun y => r x ≠ r (h * y))
        (Q := fun y => r x ≠ r y) fun y => by simp only [Equiv.coe_mulLeft]).symm
    -- If the endpoints differ, at least one differs from the value at x.
    calc
      _ ≤ count (fun y => r x ≠ r y) + count (fun y => r x ≠ r (h * y)) := by
        apply count_le_add_count
        intro y hy
        by_cases heq : r x = r y
        · exact Or.inr (fun heq' => hy (heq.symm.trans heq'))
        · exact Or.inl heq
      _ = _ := by rw [← hreindex, two_mul]
  change Fintype.card G * count (fun y => r y ≠ r (h * y)) ≤
    2 * count (fun t : G × G => r t.1 ≠ r t.2)
  rw [count_prod (fun x y => r x ≠ r y), Finset.mul_sum]
  calc
    _ = ∑ _ : G, count (fun y => r y ≠ r (h * y)) := by simp
    _ ≤ _ := Finset.sum_le_sum fun x _ => htriangle x

/-- A surplus of nonidentity involutions forces at least a quarter of all triples to disagree. -/
private theorem heap_discrepancy_quarter_of_involution_count_lt [Fintype G] [Fintype H] (p : G ≃ H)
    (hcard : nonidentityInvolutionCount H < nonidentityInvolutionCount G) :
    Fintype.card G ^ 3 ≤ 4 * heapDiscrepancyCount p := by
  obtain ⟨h, hmajority⟩ := exists_leftRow_without_majority p hcard
  let n := Fintype.card G
  let s := ∑ g : G, count (fun y => rightRow p g y ≠ rightRow p g (h.val * y))
  have hlower : n * n ≤ 2 * s := le_twice_row_disagreements p h.val hmajority
  have hupper : n * s ≤ 2 * heapDiscrepancyCount p := by
    dsimp only [s, n]
    rw [heapDiscrepancyCount_eq_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => mul_row_disagreements_le p h.val g
  change n ^ 3 ≤ 4 * heapDiscrepancyCount p
  calc
    n ^ 3 = n * (n * n) := by rw [pow_succ', pow_succ', pow_one]
    _ ≤ n * (2 * s) := Nat.mul_le_mul_left _ hlower
    _ = 2 * (n * s) := Nat.mul_left_comm _ _ _
    _ ≤ 2 * (2 * heapDiscrepancyCount p) := Nat.mul_le_mul_left _ hupper
    _ = _ := by
      rw [← mul_assoc]
      rfl

private theorem heapDiscrepancyCount_symm [Fintype G] [Fintype H] (p : G ≃ H) :
    heapDiscrepancyCount p = heapDiscrepancyCount p.symm := by
  unfold heapDiscrepancyCount
  refine count_congr (Equiv.prodCongr p (Equiv.prodCongr p p))
    (P := fun t => p (t.1 * t.2.1⁻¹ * t.2.2) ≠ p t.1 * (p t.2.1)⁻¹ * p t.2.2)
    (Q := fun t => p.symm (t.1 * t.2.1⁻¹ * t.2.2) ≠
      p.symm t.1 * (p.symm t.2.1)⁻¹ * p.symm t.2.2) ?_
  rintro ⟨x, y, z⟩
  change p (x * y⁻¹ * z) ≠ p x * (p y)⁻¹ * p z ↔
    p.symm (p x * (p y)⁻¹ * p z) ≠ p.symm (p x) * (p.symm (p y))⁻¹ * p.symm (p z)
  simp only [Equiv.symm_apply_apply, ne_eq, Equiv.symm_apply_eq]
  exact not_congr eq_comm

/-- A mismatch in the number of nonidentity involutions forces a quarter heap discrepancy. -/
theorem heap_discrepancy_quarter [Fintype G] [Fintype H] (p : G ≃ H)
    (hcard : nonidentityInvolutionCount G ≠ nonidentityInvolutionCount H) :
    Fintype.card G ^ 3 ≤ 4 * heapDiscrepancyCount p := by
  rcases lt_or_gt_of_ne hcard with hlt | hgt
  · rw [Fintype.card_congr p, heapDiscrepancyCount_symm p]
    exact heap_discrepancy_quarter_of_involution_count_lt p.symm hlt
  · exact heap_discrepancy_quarter_of_involution_count_lt p hgt

end D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy
