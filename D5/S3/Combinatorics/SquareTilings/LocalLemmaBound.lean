/- GID: D5/S3/Combinatorics/SquareTilings/LocalLemmaBound
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop local lemma bound for the enumeration of square tilings of the binary cube. -/

import Mathlib

/-! Develop local lemma bound for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Set

def gkwAvoid {ι Ω : Type*} (event : ι → Set Ω) (s : Finset ι) : Set Ω :=
  {ω | ∀ i ∈ s, ω ∉ event i}

private theorem gkwAvoid_mono {ι Ω : Type*} {event : ι → Set Ω}
    {s t : Finset ι} (h : s ⊆ t) : gkwAvoid event t ⊆ gkwAvoid event s :=
  fun _ hw _ hi => hw _ (h hi)

private theorem gkwAvoid_insert {ι Ω : Type*} [DecidableEq ι] (event : ι → Set Ω)
    (i : ι) (s : Finset ι) : gkwAvoid event (insert i s) = gkwAvoid event s \ event i := by
  ext ω
  simp [gkwAvoid, Finset.mem_insert, or_imp, forall_and, and_comm]

/--
Quantitative finite symmetric local lemma in a form that accepts avoidance independence.
The measure assumptions are only the finite probability identities used by the induction.
-/
theorem gkw_local_lemma_product {ι Ω : Type*} [DecidableEq ι]
    (event : ι → Set Ω) (neighbors : ι → Finset ι) (μ : Set Ω → ℝ)
    (hMono : Monotone μ) (hNonneg : ∀ A, 0 ≤ μ A) (hOne : μ univ = 1)
    (hDiff : ∀ A B, μ (A \ B) = μ A - μ (B ∩ A))
    {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1)
    (hSmall : ∀ i, μ (event i) ≤ x * (1 - x) ^ (neighbors i).card)
    (hIndep : ∀ i (s : Finset ι), i ∉ s → Disjoint s (neighbors i) →
      μ (event i ∩ gkwAvoid event s) = μ (event i) * μ (gkwAvoid event s))
    (s : Finset ι) : (1 - x)^s.card ≤ μ (gkwAvoid event s) := by
  classical
  have hBase : 0 ≤ 1 - x := by linarith
  have hBase₁ : 1 - x ≤ 1 := by linarith
  have hCond (t : Finset ι) : ∀ i, i ∉ t →
      μ (event i ∩ gkwAvoid event t) ≤ x * μ (gkwAvoid event t) := by
    refine Finset.strongInductionOn t ?_
    intro t ih
    intro i hi
    let near := t ∩ neighbors i
    let far := t \ neighbors i
    have hFar : far ⊆ t := Finset.sdiff_subset
    have hNear : near ⊆ t := Finset.inter_subset_left
    have hDis : Disjoint far near := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hj').2
    have hUnion : far ∪ near = t := by
      ext j
      by_cases hj : j ∈ neighbors i <;> simp [far, near, hj]
    have hFarInd : Disjoint far (neighbors i) := by
      exact Finset.disjoint_left.mpr (fun _ hj hN => (Finset.mem_sdiff.mp hj).2 hN)
    have hAvoidLower (u : Finset ι) (hu : u ⊆ near) :
        (1 - x)^u.card * μ (gkwAvoid event far) ≤ μ (gkwAvoid event (far ∪ u)) := by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert j u hj hstep =>
        have hjnear : j ∈ near := hu (Finset.mem_insert_self ..)
        have huNear : u ⊆ near := fun k hk => hu (Finset.mem_insert_of_mem hk)
        have hjfar : j ∉ far := fun hm => Finset.disjoint_left.mp hDis hm hjnear
        have hjUnion : j ∉ far ∪ u := by simp [hj, hjfar]
        have hSubset : far ∪ u ⊂ t := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.union_subset hFar (huNear.trans hNear), ?_⟩
          intro h
          exact hjUnion (h ▸ hNear hjnear)
        have hCondStep := ih (far ∪ u) hSubset j hjUnion
        have hStep := hstep huNear
        have hSet : far ∪ insert j u = insert j (far ∪ u) := by
          ext k
          simp
        have hBound : (1 - x) * μ (gkwAvoid event (far ∪ u)) ≤
            μ (gkwAvoid event (far ∪ insert j u)) := by
          rw [hSet, gkwAvoid_insert, hDiff]
          linarith
        rw [Finset.card_insert_of_notMem hj, pow_succ, mul_comm _ (1 - x), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hStep hBase).trans hBound
    have hNearCard : near.card ≤ (neighbors i).card := Finset.card_le_card Finset.inter_subset_right
    have hAvoid := hAvoidLower near Finset.Subset.rfl
    rw [hUnion] at hAvoid
    calc
      _ ≤ μ (event i ∩ gkwAvoid event far) := by
        exact hMono (Set.inter_subset_inter_right _ (gkwAvoid_mono hFar))
      _ = μ (event i) * μ (gkwAvoid event far) :=
        hIndep i far (fun hm => hi (hFar hm)) hFarInd
      _ ≤ (x * (1 - x)^near.card) * μ (gkwAvoid event far) := by
        apply mul_le_mul_of_nonneg_right _ (hNonneg _)
        exact (hSmall i).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hBase hBase₁ hNearCard) hx)
      _ ≤ x * μ (gkwAvoid event t) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hAvoid hx
  induction s using Finset.induction_on with
  | empty =>
    have hEmpty : gkwAvoid event ∅ = univ := by ext ω; simp [gkwAvoid]
    simp [hEmpty, hOne]
  | @insert i t hi ht =>
    have hNext := hCond t i hi
    rw [gkwAvoid_insert, hDiff, Finset.card_insert_of_notMem hi, pow_succ]
    calc
      _ ≤ μ (gkwAvoid event t) * (1 - x) := mul_le_mul_of_nonneg_right ht hBase
      _ ≤ _ := by linarith

end GKW
