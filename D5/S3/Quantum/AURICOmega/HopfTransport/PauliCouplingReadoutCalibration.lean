/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: Six Pauli cross-axis readouts constrain joint-table variation sharply. -/

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
import D5.S3.TotalVariation.Metric

/-! Omega original. -/

set_option autoImplicit false

open Finset

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration

/-- The six ordered pairs of distinct nonidentity Pauli axes. -/
def index : Fin 6 → Fin 4 × Fin 4 :=
  ![(1,2), (1,3), (2,1), (2,3), (3,1), (3,2)]

private def sign (a i : Fin 4) : ℤ :=
  if a = 0 ∨ i = 0 ∨ a = i then 1 else -1

private def productSign (a i : Fin 4 × Fin 4) : ℤ :=
  sign a.1 i.1 * sign a.2 i.2

private def basis (k : Fin 6) (i : Fin 4 × Fin 4) : ℤ :=
  productSign (index k) i

private def corner (b : Fin 6 → Bool) (k : Fin 6) : ℤ :=
  if b k then 1 else -1

private def cornerScore (b : Fin 6 → Bool) : ℤ :=
  ∑ i : Fin 4 × Fin 4, |∑ k : Fin 6, corner b k * basis k i|

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem corner_bound : ∀ b, cornerScore b ≤ 36 := by
  decide

private noncomputable def response (e : Fin 6 → ℝ) (i : Fin 4 × Fin 4) : ℝ :=
  ∑ k : Fin 6, e k * (basis k i : ℝ)

private noncomputable def score (e : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 4 × Fin 4, |response e i|

private theorem corner_cast (b : Fin 6 → Bool) :
    score (fun k => (corner b k : ℝ)) = (cornerScore b : ℝ) := by
  simp [score, response, cornerScore, Int.cast_sum, Int.cast_abs, Int.cast_mul]

private theorem score_subadd (x y : Fin 6 → ℝ) : score (x + y) ≤ score x + score y := by
  unfold score
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : response (x + y) i = response x i + response y i := by
    simp [response, Pi.add_apply, add_mul, sum_add_distrib]
  rw [h]
  exact abs_add_le _ _

private theorem score_scale (a : ℝ) (x : Fin 6 → ℝ) : score (a • x) = |a| * score x := by
  have h (i : Fin 4 × Fin 4) : response (a • x) i = a * response x i := by
    unfold response
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  simp [score, h, abs_mul, Finset.mul_sum]

private theorem score_ball_convex : Convex ℝ {e : Fin 6 → ℝ | score e ≤ 36} := by
  intro x hx y hy a b ha hb hab
  change score (a • x + b • y) ≤ 36
  change score x ≤ 36 at hx
  change score y ≤ 36 at hy
  calc
    _ ≤ score (a • x) + score (b • y) := score_subadd _ _
    _ = a * score x + b * score y := by rw [score_scale, score_scale, abs_of_nonneg ha,
        abs_of_nonneg hb]
    _ ≤ a * 36 + b * 36 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
    _ = 36 := by rw [← add_mul, hab, one_mul]

private theorem cube_bound (e : Fin 6 → ℝ) (he : ∀ k, |e k| ≤ 1) : score e ≤ 36 := by
  classical
  let signs : Set ℝ := {-1, 1}
  have h (k : Fin 6) (_ : k ∈ (Set.univ : Set (Fin 6))) :
      e k ∈ convexHull ℝ signs := by
    rw [show signs = ({-1, 1} : Set ℝ) from rfl, convexHull_pair, segment_eq_Icc (by norm_num)]
    exact abs_le.mp (he k)
  have hmem := mem_convexHull_pi h
  apply (convexHull_min ?_ score_ball_convex) hmem
  intro x hx
  let b : Fin 6 → Bool := fun k => decide (x k = 1)
  have hb (k : Fin 6) : x k = (corner b k : ℝ) := by
    have hxk := hx k (Set.mem_univ k)
    change x k = -1 ∨ x k = 1 at hxk
    rcases hxk with hz | hz <;> simp [b, corner, hz]
  change score x ≤ 36
  rw [show x = (fun k => (corner b k : ℝ)) from funext hb, corner_cast]
  exact_mod_cast corner_bound b

open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open D5.S3.TotalVariation.Pinsker (totalVariation)

/-- Expectation of a product of two Pauli characters under a joint table. -/
noncomputable def coefficient (m : JointTable) (a : Fin 4 × Fin 4) : ℝ :=
  ∑ i : Fin 4 × Fin 4, m i.1 i.2 * (productSign a i : ℝ)

private theorem sign_zero (i : Fin 4) : sign 0 i = 1 := by simp [sign]

private theorem coeff_row (m : JointTable) (a : Fin 4) :
    coefficient m (a, 0) = ∑ i, (∑ j, m i j) * (sign a i : ℝ) := by
  simp [coefficient, Fintype.sum_prod_type, productSign, sign_zero, sum_mul]

private theorem coeff_col (m : JointTable) (a : Fin 4) :
    coefficient m (0, a) = ∑ j, (∑ i, m i j) * (sign a j : ℝ) := by
  simp only [coefficient, Fintype.sum_prod_type, productSign, sign_zero, one_mul, sum_mul]
  exact Finset.sum_comm

private def xorTable : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]

private theorem xor_table : ∀ i j : Fin 4, i ^^^ j = xorTable i j := by decide

private theorem coeff_xor (m : JointTable) (a : Fin 4) :
    coefficient m (a,a) = ∑ k, xorWeight m k * (sign a k : ℝ) := by
  fin_cases a <;>
    norm_num [coefficient, Fintype.sum_prod_type, Fin.sum_univ_four,
      productSign, sign, xorWeight, xor_table, xorTable] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orthogonality_int : ∀ i j : Fin 4 × Fin 4,
    (∑ a : Fin 4 × Fin 4, productSign a i * productSign a j) =
      if i = j then 16 else 0 := by
  decide

private theorem inverse (m : JointTable) (i : Fin 4 × Fin 4) :
    (∑ a : Fin 4 × Fin 4, coefficient m a * (productSign a i : ℝ)) = 16 * m i.1 i.2 := by
  have inner (j : Fin 4 × Fin 4) :
      (∑ a : Fin 4 × Fin 4, (productSign a j : ℝ) * (productSign a i : ℝ)) =
        if j = i then 16 else 0 := by
    exact_mod_cast orthogonality_int j i
  calc
    _ = ∑ j : Fin 4 × Fin 4, m j.1 j.2 *
        (∑ a : Fin 4 × Fin 4, (productSign a j : ℝ) * (productSign a i : ℝ)) := by
      simp_rw [coefficient, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      simp only [inner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

private theorem coefficient_sub (m n : JointTable) (a : Fin 4 × Fin 4) :
    coefficient (fun i j => m i j - n i j) a = coefficient m a - coefficient n a := by
  simp [coefficient, sub_mul, Finset.sum_sub_distrib]

private lemma inv_extra (m : JointTable)
    (hl : ∀ a, coefficient m (a,0) = 0) (hr : ∀ a, coefficient m (0,a) = 0)
    (hd : ∀ a, coefficient m (a,a) = 0) (i : Fin 4 × Fin 4) :
    response (fun k => coefficient m (index k)) i = 16 * m i.1 i.2 := by
  rw [← inverse m i]
  simp [response, Fintype.sum_prod_type, Fin.sum_univ_succ,
    index, basis, productSign, hl, hr, hd]
  ring

private theorem scale_bound (e : Fin 6 → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (he : ∀ k, |e k| ≤ δ) : score e ≤ 36 * δ := by
  rcases hδ.eq_or_lt with hzero | hpos
  · have hz : e = 0 := by
      funext k
      have hk := he k
      rw [← hzero] at hk
      exact abs_eq_zero.mp (le_antisymm hk (abs_nonneg _))
    simp [← hzero, hz, score, response]
  · let x : Fin 6 → ℝ := fun k => e k / δ
    have hx (k : Fin 6) : |x k| ≤ 1 := by
      dsimp [x]
      rw [abs_div, abs_of_pos hpos]
      exact (div_le_iff₀ hpos).mpr (by simpa using he k)
    have hex : e = δ • x := by
      funext k
      dsimp [x]
      field_simp
    rw [hex, score_scale, abs_of_nonneg hδ, mul_comm 36 δ]
    exact mul_le_mul_of_nonneg_left (cube_bound x hx) hδ

private theorem fixed_readout_bound (p r q : Fin 4 → ℝ) (m n : JointTable) (δ : ℝ)
    (hδ : 0 ≤ δ) (hm : HasMarginals p r m) (hn : HasMarginals p r n)
    (hmq : ∀ k, xorWeight m k = q k) (hnq : ∀ k, xorWeight n k = q k)
    (hgap : ∀ k, |coefficient m (index k) - coefficient n (index k)| ≤ δ) :
    totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) ≤ 9 / 8 * δ := by
  let d : JointTable := fun i j => m i j - n i j
  have hl (a : Fin 4) : coefficient d (a, 0) = 0 := by
    rw [show coefficient d (a,0) = coefficient m (a,0) - coefficient n (a,0)
      from coefficient_sub _ _ _]
    simp only [coeff_row, hm.2.1, hn.2.1, sub_self]
  have hr (a : Fin 4) : coefficient d (0, a) = 0 := by
    rw [show coefficient d (0,a) = coefficient m (0,a) - coefficient n (0,a)
      from coefficient_sub _ _ _]
    simp only [coeff_col, hm.2.2, hn.2.2, sub_self]
  have hd (a : Fin 4) : coefficient d (a, a) = 0 := by
    rw [show coefficient d (a,a) = coefficient m (a,a) - coefficient n (a,a)
      from coefficient_sub _ _ _]
    simp only [coeff_xor, hmq, hnq, sub_self]
  have hscore : score (fun k => coefficient d (index k)) ≤ 36 * δ :=
    scale_bound _ δ hδ (fun k => by simpa only [d, coefficient_sub] using hgap k)
  unfold score at hscore
  simp only [inv_extra d hl hr hd, d, abs_mul, show |(16 : ℝ)| = 16 by norm_num,
    ← Finset.mul_sum] at hscore
  unfold totalVariation
  linarith

private noncomputable def positivePart : JointTable :=
  ![![1 / 3, 0, 0, 0], ![0, 0, 1 / 9, 1 / 9],
    ![0, 1 / 9, 0, 1 / 9], ![0, 1 / 9, 1 / 9, 0]]

private noncomputable def negativePart : JointTable :=
  ![![0, 1 / 9, 1 / 9, 1 / 9], ![1 / 9, 1 / 9, 0, 0],
    ![1 / 9, 0, 1 / 9, 0], ![1 / 9, 0, 0, 1 / 9]]

/-- The row, column and XOR distribution of both saturation witnesses. -/
noncomputable def commonLaw : Fin 4 → ℝ := ![1 / 3, 2 / 9, 2 / 9, 2 / 9]

private noncomputable def interpolate (t : ℝ) : JointTable := fun i j =>
  t * positivePart i j + (1 - t) * negativePart i j

private theorem common_total : (∑ i, commonLaw i) = 1 := by
  norm_num [commonLaw, Fin.sum_univ_four]

private theorem interpolate_marginals (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    HasMarginals commonLaw commonLaw (interpolate t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hp : 0 ≤ positivePart i j := by fin_cases i <;> fin_cases j <;> norm_num [positivePart]
    have hn : 0 ≤ negativePart i j := by fin_cases i <;> fin_cases j <;> norm_num [negativePart]
    exact add_nonneg (mul_nonneg ht hp) (mul_nonneg (sub_nonneg.mpr hu) hn)
  · intro i
    fin_cases i <;> norm_num [interpolate, positivePart, negativePart, commonLaw, Fin.sum_univ_four] <;> ring
  · intro j
    fin_cases j <;> norm_num [interpolate, positivePart, negativePart, commonLaw, Fin.sum_univ_four] <;> ring

private theorem interpolate_xor (t : ℝ) (k : Fin 4) : xorWeight (interpolate t) k = commonLaw k := by
  fin_cases k <;> norm_num [xorWeight, xor_table, xorTable, interpolate,
    positivePart, negativePart, commonLaw, Fin.sum_univ_four] <;> ring

private theorem coefficient_interpolate (t : ℝ) (k : Fin 6) :
    coefficient (interpolate t) (index k) - coefficient (interpolate 0) (index k) = 8 / 9 * t := by
  fin_cases k <;> norm_num [coefficient, Fintype.sum_prod_type, Fin.sum_univ_four, index, productSign, sign,
    interpolate, positivePart, negativePart] <;> ring

private theorem interpolate_tv (t : ℝ) (ht : 0 ≤ t) :
    totalVariation (fun i : Fin 4 × Fin 4 => interpolate t i.1 i.2)
      (fun i => interpolate 0 i.1 i.2) = t := by
  have diff (i j : Fin 4) :
      interpolate t i j - interpolate 0 i j =
        t * (positivePart i j - negativePart i j) := by
    unfold interpolate
    ring
  simp only [totalVariation, diff, abs_mul, abs_of_nonneg ht, ← Finset.mul_sum]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, positivePart, negativePart]
  ring

private theorem tv_le_one (p r : Fin 4 → ℝ) (m n : JointTable) (hp : (∑ i, p i) = 1)
    (hm : HasMarginals p r m) (hn : HasMarginals p r n) :
    totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) ≤ 1 := by
  unfold totalVariation
  simp only [Fintype.sum_prod_type]
  have habs (i : Fin 4 × Fin 4) : |m i.1 i.2 - n i.1 i.2| ≤ m i.1 i.2 + n i.1 i.2 := by
    exact abs_le.mpr ⟨by linarith [hm.1 i.1 i.2], by linarith [hn.1 i.1 i.2]⟩
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => habs i)
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, hm.2.1, hn.2.1, hp] at hsum
  linarith

/-- Sharp total variation bound for six pairwise correlation gaps at fixed
row, column and XOR distributions. The same common distribution attains it for every gap. -/
theorem fixed_readout_sharp (δ : ℝ) (hδ : 0 ≤ δ) :
    let largest := min 1 (9 / 8 * δ)
    (∀ (p r q : Fin 4 → ℝ) (m n : JointTable), (∑ i, p i) = 1 →
      HasMarginals p r m → HasMarginals p r n →
      (∀ k, xorWeight m k = q k) → (∀ k, xorWeight n k = q k) →
      (∀ k, |coefficient m (index k) - coefficient n (index k)| ≤ δ) →
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) ≤ largest) ∧
    ∃ m n : JointTable,
      (∑ i, commonLaw i) = 1 ∧ HasMarginals commonLaw commonLaw m ∧
      HasMarginals commonLaw commonLaw n ∧
      (∀ k, xorWeight m k = commonLaw k) ∧ (∀ k, xorWeight n k = commonLaw k) ∧
      (∀ k, |coefficient m (index k) - coefficient n (index k)| ≤ δ) ∧
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) = largest := by
  dsimp
  constructor
  · intro p r q m n hp hm hn hmq hnq hgap
    exact le_min (tv_le_one p r m n hp hm hn) (fixed_readout_bound p r q m n δ hδ hm hn hmq hnq hgap)
  · let t := min 1 (9 / 8 * δ)
    have ht : 0 ≤ t := le_min (by norm_num) (mul_nonneg (by norm_num) hδ)
    have hu : t ≤ 1 := min_le_left _ _
    have hdelta : t ≤ 9 / 8 * δ := min_le_right _ _
    refine ⟨interpolate t, interpolate 0, common_total, interpolate_marginals t ht hu,
      interpolate_marginals 0 le_rfl zero_le_one, interpolate_xor t, interpolate_xor 0, ?_,
      interpolate_tv t ht⟩
    intro k
    rw [coefficient_interpolate, abs_of_nonneg (mul_nonneg (by norm_num) ht)]
    linarith

/-- Ordered cross-axis readouts in the forward or reverse Pauli cycle. -/
def observedCycle (rev : Bool) (k : Fin 3) : Fin 4 × Fin 4 :=
  if rev then ![(1,3), (3,2), (2,1)] k else ![(1,2), (2,3), (3,1)] k

private def rareRowIndex (rev : Bool) (i j : Fin 4) : Fin 4 :=
  (if rev then ![![1, 0, 3, 2], ![3, 2, 1, 0], ![2, 3, 0, 1], ![0, 1, 2, 3]]
    else ![![2, 3, 0, 1], ![1, 0, 3, 2], ![3, 2, 1, 0], ![0, 1, 2, 3]]) i j

private theorem signed_cycle_table (rev : Bool) (d : JointTable)
    (rows : ∀ i, ∑ j, d i j = 0) (cols : ∀ j, ∑ i, d i j = 0)
    (xor : ∀ k, xorWeight d k = 0)
    (gap : ∀ k, coefficient d (observedCycle rev k) = 0) (i j : Fin 4) :
    d i j = d 3 (rareRowIndex rev i j) := by
  have hl (a : Fin 4) : coefficient d (a, 0) = 0 := by simp [coeff_row, rows]
  have hr (a : Fin 4) : coefficient d (0, a) = 0 := by simp [coeff_col, cols]
  have hd (a : Fin 4) : coefficient d (a, a) = 0 := by simp [coeff_xor, xor]
  have entry (i j : Fin 4) := inv_extra d hl hr hd (i, j)
  apply (mul_left_cancel₀ (by norm_num : (16 : ℝ) ≠ 0))
  rw [← entry, ← entry]
  have g0 := gap 0
  have g1 := gap 1
  have g2 := gap 2
  cases rev <;> norm_num [observedCycle] at g0 g1 g2
  all_goals
    fin_cases i <;> fin_cases j <;>
      norm_num [rareRowIndex, response, basis, index, productSign, sign,
        Fin.sum_univ_succ, g0, g1, g2]


private theorem cycle_boundary_norm (rev : Bool) (d : JointTable)
    (rows : ∀ i, ∑ j, d i j = 0) (cols : ∀ j, ∑ i, d i j = 0)
    (xor : ∀ k, xorWeight d k = 0)
    (gap : ∀ k, coefficient d (observedCycle rev k) = 0) :
    (∑ i : Fin 4 × Fin 4, |d i.1 i.2|) = 4 * (∑ j, |d 3 j|) ∧
      (∑ i, |d i 3|) = ∑ j, |d 3 j| := by
  have h := signed_cycle_table rev d rows cols xor gap
  constructor
  · calc
      _ = ∑ i : Fin 4, ∑ j : Fin 4, |d 3 (rareRowIndex rev i j)| := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          congrArg abs (h i j)
      _ = _ := by cases rev <;> norm_num [rareRowIndex, Fin.sum_univ_four] <;> ring
  · calc
      _ = ∑ i, |d 3 (rareRowIndex rev i 3)| :=
        Finset.sum_congr rfl fun i _ => congrArg abs (h i 3)
      _ = _ := by cases rev <;> norm_num [rareRowIndex, Fin.sum_univ_four] <;> ring


private theorem cyclic_exact_readout_bound (rev : Bool) (p r q : Fin 4 → ℝ) (m n : JointTable)
    (hp : (∑ i, p i) = 1) (hm : HasMarginals p r m) (hn : HasMarginals p r n)
    (hmq : ∀ k, xorWeight m k = q k) (hnq : ∀ k, xorWeight n k = q k)
    (hc : ∀ k, coefficient m (observedCycle rev k) = coefficient n (observedCycle rev k)) :
    totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) ≤
      min 1 (4 * min (p 3) (r 3)) := by
  refine le_min ?_ ?_
  · exact D5.S3.TotalVariation.Metric.total_variation_le_one
      (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2)
      ⟨fun i => hm.1 i.1 i.2, by simpa [Fintype.sum_prod_type, hm.2.1] using hp⟩
      ⟨fun i => hn.1 i.1 i.2, by simpa [Fintype.sum_prod_type, hn.2.1] using hp⟩
  let d : JointTable := fun i j => m i j - n i j
  have rd (i : Fin 4) : ∑ j, d i j = 0 := by
    simp [d, Finset.sum_sub_distrib, hm.2.1 i, hn.2.1 i]
  have cd (j : Fin 4) : ∑ i, d i j = 0 := by
    simp [d, Finset.sum_sub_distrib, hm.2.2 j, hn.2.2 j]
  have xd (k : Fin 4) : xorWeight d k = 0 := by
    simp [xorWeight, d, Finset.sum_sub_distrib,
      show (∑ i, m i (i ^^^ k)) = q k from hmq k,
      show (∑ i, n i (i ^^^ k)) = q k from hnq k]
  have gd (k : Fin 3) : coefficient d (observedCycle rev k) = 0 := by
    rw [show d = (fun i j => m i j - n i j) from rfl, coefficient_sub, hc k, sub_self]
  have point (i j : Fin 4) : |d i j| ≤ m i j + n i j := by
    change |m i j - n i j| ≤ _
    simpa [sub_eq_add_neg, abs_of_nonneg (hm.1 i j), abs_of_nonneg (hn.1 i j)] using
      abs_add_le (m i j) (-n i j)
  have extRow : (∑ j, |d 3 j|) ≤ 2 * p 3 := by
    calc
      _ ≤ ∑ j, (m 3 j + n 3 j) := Finset.sum_le_sum fun j _ => point 3 j
      _ = _ := by rw [Finset.sum_add_distrib, hm.2.1, hn.2.1]; ring
  have extCol : (∑ i, |d i 3|) ≤ 2 * r 3 := by
    calc
      _ ≤ ∑ i, (m i 3 + n i 3) := Finset.sum_le_sum fun i _ => point i 3
      _ = _ := by rw [Finset.sum_add_distrib, hm.2.2, hn.2.2]; ring
  obtain ⟨norm, columns⟩ := cycle_boundary_norm rev d rd cd xd gd
  change (1 / 2 : ℝ) * (∑ i : Fin 4 × Fin 4, |d i.1 i.2|) ≤ _
  rcases le_total (p 3) (r 3) with h | h
  · rw [min_eq_left h]
    linarith only [norm, extRow]
  · rw [min_eq_right h]
    linarith only [norm, columns, extCol]


private abbrev Cell := Fin 4 × Fin 4
private abbrev SignedTable := Cell → ℤ

private def positiveMass (d : SignedTable) (ij : Cell) : ℤ := max (d ij) 0

private def balanced (d : SignedTable) : Prop :=
  (∀ i : Fin 4, ∑ j : Fin 4, d (i,j) = 0) ∧
  (∀ j : Fin 4, ∑ i : Fin 4, d (i,j) = 0) ∧
  (∀ k : Fin 4, ∑ i : Fin 4, d (i,i ^^^ k) = 0)

private def signedReadout (d : SignedTable) (k : Fin 6) : ℤ :=
  ∑ ij : Cell, d ij * basis k ij

private def massCertificate (d : SignedTable) (edgeMass : ℤ) : Prop :=
  balanced d ∧
  (∑ ij : Cell, positiveMass d ij) = 8 ∧
  (∑ ij : Cell, |d ij|) = 16 ∧
  (∑ j : Fin 4, positiveMass d (3,j)) + (∑ i : Fin 4, positiveMass d (i,3)) = edgeMass

private def unmeasuredCycleCoordinate (reverse : Bool) : Fin 6 := if reverse then 0 else 1
private def cycleDirection (reverse : Bool) : SignedTable := basis (unmeasuredCycleCoordinate reverse)

private def sharedEdgeFirst (k : Fin 6) : Fin 6 := ![0, 1, 3, 2, 4, 5] k
private def sharedEdgeSecond (k : Fin 6) : Fin 6 := ![1, 3, 2, 4, 5, 0] k
private def cancelSign (k : Fin 6) : ℤ := ![1, -1, 1, 1, -1, 1] k
private def sharedAxisDirection (k : Fin 6) : SignedTable :=
  fun ij => basis (sharedEdgeFirst k) ij + cancelSign k * basis (sharedEdgeSecond k) ij

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem cyclic_certificate (reverse : Bool) : massCertificate (cycleDirection reverse) 4 := by
  unfold massCertificate balanced
  cases reverse <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem shared_axis_certificate (edge : Fin 6) :
    massCertificate (sharedAxisDirection edge) 2 := by
  unfold massCertificate balanced
  fin_cases edge <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem cycle_zero_readout : ∀ (reverse : Bool) (k : Fin 3),
    (∑ ij : Cell, cycleDirection reverse ij * productSign (observedCycle reverse k) ij) = 0 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem shared_axis_zero_readout : ∀ (edge k : Fin 6),
    k ≠ sharedEdgeFirst edge → k ≠ sharedEdgeSecond edge →
      signedReadout (sharedAxisDirection edge) k = 0 := by
  decide

set_option maxRecDepth 10000 in
private theorem exists_unmeasured_edge : ∀ k l : Fin 6,
    ∃ edge : Fin 6, k ≠ sharedEdgeFirst edge ∧ k ≠ sharedEdgeSecond edge ∧
      l ≠ sharedEdgeFirst edge ∧ l ≠ sharedEdgeSecond edge := by
  decide

private theorem padded_witness (d : SignedTable) (edges : ℤ) (t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (certificate : massCertificate d edges) :
    ∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ k, xorWeight m k = q k) ∧ (∀ k, xorWeight n k = q k) ∧
      p 3 + r 3 = t / 8 * edges ∧
      (∀ a, coefficient m a - coefficient n a =
        t / 8 * (∑ ij : Cell, d ij * productSign a ij : ℤ)) ∧
      totalVariation (fun ij : Cell => m ij.1 ij.2) (fun ij : Cell => n ij.1 ij.2) = t := by
  obtain ⟨⟨rowZero, colZero, xorZero⟩, hmass, hnorm, hedge⟩ := certificate
  let pad (ij : Cell) : ℝ := if ij = (0, 0) then 1 - t else 0
  let m : JointTable := fun i j => t / 8 * (positiveMass d (i,j) : ℝ) + pad (i,j)
  let n : JointTable := fun i j => t / 8 * (positiveMass (-d) (i,j) : ℝ) + pad (i,j)
  let p : Fin 4 → ℝ := fun i => ∑ j, m i j
  let r : Fin 4 → ℝ := fun j => ∑ i, m i j
  have diff (i j : Fin 4) : m i j - n i j = t / 8 * (d (i,j) : ℝ) := by
    have signDiff : positiveMass d (i,j) - positiveMass (-d) (i,j) = d (i,j) := by
      simp only [positiveMass, Pi.neg_apply]
      omega
    have castDiff : (positiveMass d (i,j) : ℝ) - (positiveMass (-d) (i,j) : ℝ) = (d (i,j) : ℝ) := by
      exact_mod_cast signDiff
    simp only [m, n, add_sub_add_right_eq_sub, ← mul_sub, castDiff]
  have hm (i j : Fin 4) : 0 ≤ m i j := by
    have h : 0 ≤ positiveMass d (i,j) := le_max_right _ _
    have padNonneg : 0 ≤ pad (i,j) := by unfold pad; split <;> linarith
    exact add_nonneg (mul_nonneg (by positivity) (by exact_mod_cast h)) padNonneg
  have hn (i j : Fin 4) : 0 ≤ n i j := by
    have h : 0 ≤ positiveMass (-d) (i,j) := le_max_right _ _
    have padNonneg : 0 ≤ pad (i,j) := by unfold pad; split <;> linarith
    exact add_nonneg (mul_nonneg (by positivity) (by exact_mod_cast h)) padNonneg
  refine ⟨p, r, xorWeight m, m, n, ?_, ⟨hm, (fun _ => rfl), (fun _ => rfl)⟩,
    ⟨hn, ?_, ?_⟩, (fun _ => rfl), ?_, ?_, ?_, ?_⟩
  · have mass : (∑ ij : Cell, (positiveMass d ij : ℝ)) = 8 := by exact_mod_cast hmass
    have padMass : (∑ ij : Cell, pad ij) = 1-t := by simp [pad]
    change (∑ i, ∑ j, m i j) = 1
    rw [← Fintype.sum_prod_type fun ij : Cell => m ij.1 ij.2]
    simp only [m, sum_add_distrib, ← mul_sum, mass, padMass]
    ring
  · intro i
    apply eq_of_sub_eq_zero
    change (∑ j, n i j) - (∑ j, m i j) = 0
    rw [← sum_sub_distrib]
    simp_rw [show ∀ j, n i j - m i j = -(t / 8 * (d (i,j) : ℝ)) from
      fun j => by rw [← diff i j, neg_sub]]
    have zero : (∑ j : Fin 4, (d (i,j) : ℝ)) = 0 := by exact_mod_cast rowZero i
    rw [sum_neg_distrib, ← mul_sum, zero, mul_zero, neg_zero]
  · intro j
    apply eq_of_sub_eq_zero
    change (∑ i, n i j) - (∑ i, m i j) = 0
    rw [← sum_sub_distrib]
    simp_rw [show ∀ i, n i j - m i j = -(t / 8 * (d (i,j) : ℝ)) from
      fun i => by rw [← diff i j, neg_sub]]
    have zero : (∑ i : Fin 4, (d (i,j) : ℝ)) = 0 := by exact_mod_cast colZero j
    rw [sum_neg_distrib, ← mul_sum, zero, mul_zero, neg_zero]
  · intro k
    apply eq_of_sub_eq_zero
    change (∑ i, n i (i ^^^ k)) - (∑ i, m i (i ^^^ k)) = 0
    rw [← sum_sub_distrib]
    simp_rw [show ∀ i, n i (i ^^^ k) - m i (i ^^^ k) = -(t / 8 * (d (i,i ^^^ k) : ℝ)) from
      fun i => by rw [← diff i (i ^^^ k), neg_sub]]
    have zero : (∑ i : Fin 4, (d (i,i ^^^ k) : ℝ)) = 0 := by exact_mod_cast xorZero k
    rw [sum_neg_distrib, ← mul_sum, zero, mul_zero, neg_zero]
  · have edge : (∑ j : Fin 4, (positiveMass d (3,j) : ℝ)) +
        (∑ i : Fin 4, (positiveMass d (i,3) : ℝ)) = (edges : ℝ) := by exact_mod_cast hedge
    simp [p, r, m, pad, sum_add_distrib, ← mul_sum, ← mul_add, edge]
  · intro a
    unfold coefficient
    rw [← sum_sub_distrib]
    push_cast
    simp_rw [← sub_mul, diff, mul_assoc, ← mul_sum]
  · have norm : (∑ ij : Cell, |(d ij : ℝ)|) = 16 := by exact_mod_cast hnorm
    simp only [totalVariation, diff, abs_mul, abs_of_nonneg (show 0 ≤ t / 8 by positivity),
      ← mul_sum, norm]
    ring

private theorem cyclic_attains (reverse : Bool) (η : ℝ) (hη : 0 ≤ η) :
    ∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ k, xorWeight m k = q k) ∧ (∀ k, xorWeight n k = q k) ∧
      p 3 + r 3 = min 1 (2 * η) / 2 ∧
      (∀ k, coefficient m (observedCycle reverse k) = coefficient n (observedCycle reverse k)) ∧
      totalVariation (fun ij : Cell => m ij.1 ij.2) (fun ij : Cell => n ij.1 ij.2) =
        min 1 (2*η) := by
  let t := min 1 (2*η)
  have ht : 0 ≤ t := le_min (by norm_num) (by positivity)
  obtain ⟨p, r, q, m, n, hp, hm, hn, hmq, hnq, he, hread, htv⟩ :=
    padded_witness (cycleDirection reverse) 4 t ht (min_le_left _ _) (cyclic_certificate reverse)
  refine ⟨p, r, q, m, n, hp, hm, hn, hmq, hnq, ?_, ?_, htv⟩
  · change p 3 + r 3 = t / 2
    norm_num at he
    linarith only [he]
  · intro k
    apply eq_of_sub_eq_zero
    simp [hread, cycle_zero_readout]

/-- Every pair of exact cross-axis readouts leaves an ambiguity of at least four times the
fourth-label weight, up to the unit ceiling. -/
theorem two_exact_readouts_obstruction (k l : Fin 6) (η : ℝ) (hη : 0 ≤ η) :
    let witnessDistance := min 1 (4 * η)
    ∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ a, xorWeight m a = q a) ∧ (∀ a, xorWeight n a = q a) ∧
      p 3 + r 3 = witnessDistance / 4 ∧ coefficient m (index k) = coefficient n (index k) ∧
      coefficient m (index l) = coefficient n (index l) ∧
      totalVariation (fun ij : Cell => m ij.1 ij.2) (fun ij : Cell => n ij.1 ij.2) =
        witnessDistance := by
  obtain ⟨edge, hk1, hk2, hl1, hl2⟩ := exists_unmeasured_edge k l
  let t := min 1 (4*η)
  have ht : 0 ≤ t := le_min (by norm_num) (by positivity)
  obtain ⟨p, r, q, m, n, hp, hm, hn, hmq, hnq, he, hread, htv⟩ :=
    padded_witness (sharedAxisDirection edge) 2 t ht (min_le_left _ _) (shared_axis_certificate edge)
  refine ⟨p, r, q, m, n, hp, hm, hn, hmq, hnq, ?_, ?_, ?_, htv⟩
  · change p 3 + r 3 = t / 4
    norm_num at he
    linarith only [he]
  · apply eq_of_sub_eq_zero
    rw [hread]
    change t / 8 * (signedReadout (sharedAxisDirection edge) k : ℝ) = 0
    rw [shared_axis_zero_readout edge k hk1 hk2, Int.cast_zero, mul_zero]
  · apply eq_of_sub_eq_zero
    rw [hread]
    change t / 8 * (signedReadout (sharedAxisDirection edge) l : ℝ) = 0
    rw [shared_axis_zero_readout edge l hl1 hl2, Int.cast_zero, mul_zero]

/-- Either directed cycle of exact Pauli readouts gives the sharp variation
bound under a cap on fourth-label mass. The common laws can vary with the cap. -/
theorem cyclic_exact_readout_sharp (reverse : Bool) (η : ℝ) (hη : 0 ≤ η) :
    let largest := min 1 (2 * η)
    (∀ (p r q : Fin 4 → ℝ) (m n : JointTable), (∑ i, p i) = 1 →
      HasMarginals p r m → HasMarginals p r n →
      (∀ k, xorWeight m k = q k) → (∀ k, xorWeight n k = q k) →
      p 3 + r 3 ≤ η →
      (∀ k, coefficient m (observedCycle reverse k) = coefficient n (observedCycle reverse k)) →
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
        (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2) ≤ min largest (4 * min (p 3) (r 3))) ∧
    (∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ k, xorWeight m k = q k) ∧ (∀ k, xorWeight n k = q k) ∧
      p 3 + r 3 = largest / 2 ∧
      (∀ k, coefficient m (observedCycle reverse k) = coefficient n (observedCycle reverse k)) ∧
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
        (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2) = largest) := by
  refine ⟨?_, cyclic_attains reverse η hη⟩
  intro p r q m n hp hm hn hmq hnq hweight hcycle
  have bound := cyclic_exact_readout_bound reverse p r q m n hp hm hn hmq hnq hcycle
  have budget : 4 * min (p 3) (r 3) ≤ 2 * η := by
    have hpmin := min_le_left (p 3) (r 3)
    have hrmin := min_le_right (p 3) (r 3)
    linarith only [hweight, hpmin, hrmin]
  exact le_min (bound.trans (min_le_min_left 1 budget)) (bound.trans (min_le_right _ _))

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
