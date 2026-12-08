/- GID: D5/S3/Analytic/Asymptotics/SpectralClusterPenalty
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/SpectralClusterPenalty
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Opposite spectral clusters force a quantitative penalty on pair distances. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair-distance penalty for opposite spectral clusters

The two ordered cross terms bound the first absolute moment of the near cluster.
The near-near pairs contribute its fourth moment to the same penalty.
-/

open scoped BigOperators

namespace SpectralClusterPenalty

private theorem weightedMomentCost {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let magnitude := fun x : ℝ => |x|
    let M := fun k : ℕ => ∑ i, w i * magnitude (z i) ^ k
    (27 / 4) * A ^ 2 * B * M 2 ^ 3 ≤ (A * M 1 + B * M 4) ^ 3 := by
  let M := fun k : ℕ => ∑ i, w i * |z i| ^ k
  have hnonneg (k : ℕ) : 0 ≤ M k :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) _)
  have hCauchy (k : ℕ) : M (k + 1) ^ 2 ≤ M k * M (k + 2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    · exact fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) _)
    · exact fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) _)
    · intro i _
      rw [pow_succ, pow_add _ k 2]
      ring_nf
      exact le_rfl
  have hMoment : M 2 ^ 3 ≤ M 1 ^ 2 * M 4 := by
    by_cases hz : M 2 = 0
    · rw [hz]
      simpa only [zero_pow (by norm_num : 3 ≠ 0)] using
        mul_nonneg (sq_nonneg (M 1)) (hnonneg 4)
    have hp : 0 < M 2 := lt_of_le_of_ne (hnonneg 2) (Ne.symm hz)
    apply le_of_mul_le_mul_of_pos_right _ hp
    calc
      M 2 ^ 3 * M 2 = (M 2 ^ 2) ^ 2 := by ring
      _ ≤ (M 1 * M 3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hCauchy 1) 2
      _ = M 1 ^ 2 * M 3 ^ 2 := by ring
      _ ≤ M 1 ^ 2 * (M 2 * M 4) :=
        mul_le_mul_of_nonneg_left (hCauchy 2) (sq_nonneg _)
      _ = (M 1 ^ 2 * M 4) * M 2 := by ring
  let x := A * M 1
  let y := B * M 4
  have hx : 0 ≤ x := mul_nonneg hA (hnonneg 1)
  have hy : 0 ≤ y := mul_nonneg hB (hnonneg 4)
  have hbalance : (27 / 4 : ℝ) * x ^ 2 * y ≤ (x + y) ^ 3 := by
    have hnonneg' : 0 ≤ (x - 2 * y) ^ 2 * (x + y / 4) :=
      mul_nonneg (sq_nonneg _) (add_nonneg hx (div_nonneg hy (by norm_num)))
    have hidentity : (x + y) ^ 3 - (27 / 4) * x ^ 2 * y =
        (x - 2 * y) ^ 2 * (x + y / 4) := by ring
    linarith
  calc
    (27 / 4) * A ^ 2 * B * M 2 ^ 3 ≤ (27 / 4) * A ^ 2 * B * (M 1 ^ 2 * M 4) :=
      mul_le_mul_of_nonneg_left hMoment (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hB)
    _ = (27 / 4) * x ^ 2 * y := by dsimp only [x, y]; ring
    _ ≤ (A * M 1 + B * M 4) ^ 3 := hbalance

/-- An endpoint cluster of positive mass imposes a joint first- and fourth-moment
cost on the opposite cluster. The frequencies lie in the unit interval. -/
theorem spectral_cluster_penalty {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (s t : Finset ι) (h : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hh : h ≤ 1 / 2)
    (hs : ∀ i ∈ s, x i ≤ h) (ht : ∀ i ∈ t, 1 - h ≤ x i) :
    let magnitude := fun z : ℝ => |z|
    let d := fun i j => magnitude (x i - x j)
    let M := fun k : ℕ => ∑ i ∈ s, ∑ j ∈ s, w i * w j * d i j ^ k
    let N := ∑ i ∈ s, w i
    let F := ∑ j ∈ t, w j
    let P := ∑ i, ∑ j, w i * w j * d i j ^ 4 * (1 - d i j)
    N * ((1 - h) * M 4) + (1 - 2 * h)^4 * F * M 1 ≤ N * P ∧
      (27 / 4) * (1 - h) * (1 - 2 * h)^8 * F^2 * M 2^3 ≤ N^2 * P^3 := by
  classical
  let d i j := |x i - x j|
  let K i j := w i * w j * d i j ^ 4 * (1 - d i j)
  let M k := ∑ i ∈ s, ∑ j ∈ s, w i * w j * d i j ^ k
  let F := ∑ j ∈ t, w j
  let N := ∑ i ∈ s, w i
  let C := ∑ i ∈ s, w i * x i
  let L := (1 - 2 * h)^4
  let P := ∑ i, ∑ j, K i j
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => hw i
  have d0 (i j : ι) : 0 ≤ d i j := abs_nonneg _
  have d1 (i j : ι) : d i j ≤ 1 := by
    dsimp only [d]
    rw [abs_le]
    obtain ⟨hi0, hi1⟩ := hx i
    obtain ⟨hj0, hj1⟩ := hx j
    constructor <;> linarith
  have K0 (i j : ι) : 0 ≤ K i j := by
    dsimp only [K]
    exact mul_nonneg (by positivity [hw i, hw j]) (sub_nonneg.mpr (d1 i j))
  have Ksym (i j : ι) : K i j = K j i := by
    dsimp only [K, d]
    rw [abs_sub_comm (x i) (x j), mul_comm (w i) (w j)]
  have extendRow (u : Finset ι) (i : ι) : ∑ j ∈ u, K i j ≤ ∑ j, K i j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => K0 i j
  have nearCost : (1 - h)*M 4 ≤ ∑ i ∈ s, ∑ j ∈ s, K i j := by
    dsimp only [M]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hd : d i j ≤ h := by
      dsimp only [d]
      rw [abs_le]
      constructor <;> linarith [(hx i).1, (hx j).1, hs i hi, hs j hj]
    rw [mul_comm (1 - h)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity [hw i, hw j])
  have jointCost : N * ((1 - h) * M 4) + L * F * M 1 ≤ N * P := by
    by_cases hhalf : h = 1 / 2
    · have nearFull : (∑ i ∈ s, ∑ j ∈ s, K i j) ≤ P := by
        calc
          _ ≤ ∑ i ∈ s, ∑ j, K i j := Finset.sum_le_sum fun i _ => extendRow s i
          _ ≤ P := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            Finset.sum_nonneg fun j _ => K0 i j
      have hL : L = 0 := by simp [L, hhalf]
      simpa [hL] using mul_le_mul_of_nonneg_left (nearCost.trans nearFull) hN
    have hst : Disjoint s t := by
      refine Finset.disjoint_left.mpr ?_
      intro i his hit
      have hhlt := lt_of_le_of_ne hh hhalf
      linarith [hs i his, ht i hit]
    have splitSum :
        (∑ i ∈ s, ∑ j ∈ s, K i j) + 2 * (∑ i ∈ s, ∑ j ∈ t, K i j) ≤ P := by
      have hsym : (∑ i ∈ s, ∑ j ∈ t, K i j) = ∑ i ∈ t, ∑ j ∈ s, K i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Ksym j i
      calc
        _ = (∑ i ∈ s, ∑ j ∈ s ∪ t, K i j) + (∑ i ∈ t, ∑ j ∈ s, K i j) := by
          simp_rw [Finset.sum_union hst, Finset.sum_add_distrib]
          linarith only [hsym]
        _ ≤ (∑ i ∈ s, ∑ j, K i j) + (∑ i ∈ t, ∑ j, K i j) :=
          add_le_add (Finset.sum_le_sum fun i _ => extendRow (s ∪ t) i)
            (Finset.sum_le_sum fun i _ => extendRow s i)
        _ = ∑ i ∈ s ∪ t, ∑ j, K i j := (Finset.sum_union hst).symm
        _ ≤ P := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          Finset.sum_nonneg fun j _ => K0 i j
    have crossCost : L*F*C ≤ ∑ i ∈ s, ∑ j ∈ t, K i j := by
      calc
        _ = ∑ i ∈ s, ∑ j ∈ t, w i * w j * (L * x i) := by
          dsimp only [F,C]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        _ ≤ _ := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          have hdist : d i j = x j - x i := by
            dsimp only [d]
            rw [abs_of_nonpos (by linarith [hs i hi, ht j hj])]
            ring
          have hsep : 1 - 2 * h ≤ d i j := by rw [hdist]; linarith [hs i hi, ht j hj]
          have hremain : x i ≤ 1 - d i j := by rw [hdist]; linarith [(hx j).2]
          rw [show K i j = w i * w j * (d i j ^ 4 * (1 - d i j)) by
            dsimp only [K]
            ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_pow_left₀ (by linarith) hsep 4) hremain (hx i).1
              (pow_nonneg (d0 i j) _)) (mul_nonneg (hw i) (hw j))
    have hM1 : M 1 ≤ 2*N*C := by
      calc
        _ ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i + x j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [pow_one]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
          dsimp only [d]
          rw [abs_le]
          constructor <;> linarith [(hx i).1, (hx j).1]
        _ = 2*N*C := by
          have hi : (∑ i ∈ s, ∑ j ∈ s, w i * w j * x i) = C*N := by
            dsimp only [C,N]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
          have hj : (∑ i ∈ s, ∑ j ∈ s, w i * w j * x j) = N*C := by
            dsimp only [C,N]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [hi, hj]
          ring
    have hF : 0 ≤ F := Finset.sum_nonneg fun i _ => hw i
    have hcross := mul_le_mul_of_nonneg_left hM1 (show 0 ≤ L * F by positivity)
    have hsum := mul_le_mul_of_nonneg_left
      (le_trans (add_le_add nearCost (mul_le_mul_of_nonneg_left crossCost (by norm_num))) splitSum)
      hN
    nlinarith only [hsum, hcross]

  refine ⟨jointCost, ?_⟩
  change (27/4) * (1 - h) * (1 - 2 * h)^8 * F^2 * M 2^3 ≤ N^2 * P^3
  by_cases hz : N = 0
  · have hwz : ∀ i ∈ s, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp hz
    have hM : M 2 = 0 := by
      dsimp only [M]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [hwz i hi, zero_mul, Finset.sum_const_zero]
    simp [hz, hM]
  have hNpos : 0 < N := lt_of_le_of_ne hN (Ne.symm hz)
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ => hw i
  have hr : 0 ≤ 1 - h := by linarith
  let A := L * F
  let B := N * (1 - h)
  have hA : 0 ≤ A := mul_nonneg (by dsimp [L]; positivity) hF
  have hB : 0 ≤ B := mul_nonneg hN hr
  have hcost :
      (27/4) * A^2 * B * M 2^3 ≤ (A*M 1 + B*M 4)^3 := by
    have hc := weightedMomentCost
      (fun i : (↥s × ↥s) => w i.1 * w i.2)
      (fun i : (↥s × ↥s) => x i.1 - x i.2)
      (fun i => mul_nonneg (hw i.1) (hw i.2)) A B hA hB
    have hm (k : ℕ) : (∑ i : ↥s × ↥s, w i.1 * w i.2 * |x i.1 - x i.2| ^ k) = M k := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ i : ↥s, ∑ j ∈ s, w i * w j * |x i - x j| ^ k := by
          exact Finset.sum_congr rfl fun i _ =>
            Finset.sum_coe_sort s (fun j : ι => w i * w j * |x i - x j| ^ k)
        _ = _ := Finset.sum_coe_sort s (fun i : ι => ∑ j ∈ s, w i * w j * |x i - x j| ^ k)
    dsimp only at hc
    simpa only [hm] using hc
  have hcost0 : 0 ≤ A*M 1 + B*M 4 := by
    have hM (k : ℕ) : 0 ≤ M k := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) (pow_nonneg (d0 i j) _)
    exact add_nonneg (mul_nonneg hA (hM 1)) (mul_nonneg hB (hM 4))
  have hcost_le : A*M 1 + B*M 4 ≤ N*P := by
    dsimp only [A,B]
    linarith only [jointCost]
  apply le_of_mul_le_mul_of_pos_right _ hNpos
  calc
    _ = (27/4) * A^2 * B * M 2^3 := by dsimp only [A,B,L]; ring
    _ ≤ (A*M 1 + B*M 4)^3 := hcost
    _ ≤ (N*P)^3 := pow_le_pow_left₀ hcost0 hcost_le 3
    _ = _ := by ring

end SpectralClusterPenalty
