/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingTriangleReadout
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingTriangleReadout
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: A single Pauli readout controls triangle circulation and fourth-label leakage sharply. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
import D5.S3.TotalVariation.Metric

/-! Omega original. -/

set_option autoImplicit false

open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
open Finset
open D5.S3.TotalVariation.Pinsker (totalVariation)

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout

private def pauliSign (a i : Fin 4) : ℤ :=
  if a = 0 ∨ i = 0 ∨ a = i then 1 else -1

private def pauliProduct (a i : Fin 4 × Fin 4) : ℤ :=
  pauliSign a.1 i.1 * pauliSign a.2 i.2

private theorem coefficient_expand (m : JointTable) (a : Fin 4 × Fin 4) :
    coefficient m a = ∑ i : Fin 4 × Fin 4, m i.1 i.2 * (pauliProduct a i : ℝ) := rfl

private theorem circulation_readout_gap (p r q : Fin 4 → ℝ) (s t : ℝ) (k : Fin 6) :
    |coefficient (circulationTable p r q s) (index k) -
      coefficient (circulationTable p r q t) (index k)| = 2 * |s - t| := by
  fin_cases k <;>
    norm_num [coefficient_expand, Fintype.sum_prod_type, Fin.sum_univ_four,
      index, circulationTable, pauliProduct, pauliSign] <;>
    ring_nf <;>
    first
    | rw [show -(s * 2) + t * 2 = -2 * (s - t) by ring, abs_mul] ; norm_num; ring
    | rw [show s * 2 - t * 2 = 2 * (s - t) by ring, abs_mul] ; norm_num; ring

/-- At fixed three-label marginals and XOR distribution, any cross-axis reading
recovers the pairwise total variation exactly. -/
theorem three_label_readout_tv (p r q : Fin 4 → ℝ) (m n : JointTable) (k : Fin 6)
    (hpz : p 3 = 0) (hrz : r 3 = 0)
    (hp : ∑ i, p i = ∑ i, q i) (hr : ∑ i, r i = ∑ i, q i)
    (hm : HasMarginals p r m) (hn : HasMarginals p r n)
    (hmq : ∀ j, xorWeight m j = q j) (hnq : ∀ j, xorWeight n j = q j) :
    totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) =
      (3 / 4) * |coefficient m (index k) - coefficient n (index k)| := by
  obtain ⟨_, _, _, s, _, _, rfl⟩ := (circulation_fiber_iff p r q m hpz hrz hp hr).mp ⟨hm, hmq⟩
  obtain ⟨_, _, _, t, _, _, rfl⟩ := (circulation_fiber_iff p r q n hpz hrz hp hr).mp ⟨hn, hnq⟩
  rw [circulation_readout_gap]
  simp [totalVariation, Fintype.sum_prod_type, Fin.sum_univ_four, circulationTable]
  ring_nf
  have forward : s * (1 / 2) + t * (-1 / 2) = (s - t) / 2 := by ring
  have reverse : s * (-1 / 2) + t * (1 / 2) = -(s - t) / 2 := by ring
  rw [forward, reverse]
  simp only [abs_div, abs_neg]
  norm_num
  ring

private def canonicalTriangle : JointTable :=
  ![![0, -1, 1, 0], ![1, 0, -1, 0], ![-1, 1, 0, 0], ![0, 0, 0, 0]]

private def canonicalBoundary (d : JointTable) : JointTable :=
  let a := d 3 0
  let b := d 3 1
  let c := d 3 2
  let u := d 0 3
  let v := d 1 3
  let w := d 2 3
  let z := d 3 3
  ![![-z - a - u, z + b - u, a - b + u, u],
    ![a + u - w, -z - b - v, z + b - u - a + w, v],
    ![w + z - a, -z - b - w, -z - c - w, w],
    ![a, b, c, z]]

private theorem canonical_reconstruction (d : JointTable)
    (rows : ∀ i, ∑ j, d i j = 0) (cols : ∀ j, ∑ i, d i j = 0)
    (xor : ∀ k, xorWeight d k = 0) (i j : Fin 4) :
    d i j = canonicalBoundary d i j + coefficient d (1, 2) / 4 * canonicalTriangle i j := by
  have r0 := rows 0
  have r1 := rows 1
  have r2 := rows 2
  have r3 := rows 3
  have c0 := cols 0
  have c1 := cols 1
  have c2 := cols 2
  have c3 := cols 3
  have x1 := xor 1
  have x2 := xor 2
  have x3 := xor 3
  norm_num [Fin.sum_univ_four, xorWeight] at r0 r1 r2 r3 c0 c1 c2 c3 x1 x2 x3
  change d 0 1 + d 1 0 + d 2 3 + d 3 2 = 0 at x1
  change d 0 2 + d 1 3 + d 2 0 + d 3 1 = 0 at x2
  change d 0 3 + d 1 2 + d 2 1 + d 3 0 = 0 at x3
  fin_cases i <;> fin_cases j <;>
    norm_num [canonicalBoundary, canonicalTriangle, coefficient_expand, Fintype.sum_prod_type,
      Fin.sum_univ_four, pauliProduct, pauliSign] <;>
    linarith only [r0, r1, r2, r3, c0, c1, c2, c3, x1, x2, x3]

private theorem abs_difference_le_sum (a b : ℝ) : |a-b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

private theorem canonical_boundary_norm (d : JointTable) :
    (∑ i : Fin 4 × Fin 4, |canonicalBoundary d i.1 i.2|) ≤
      6 * ((∑ i : Fin 4, |d 3 i|) + ∑ i : Fin 4, |d i 3|) := by
  let a := d 3 0
  let b := d 3 1
  let c := d 3 2
  let u := d 0 3
  let v := d 1 3
  let w := d 2 3
  let z := d 3 3
  have h00 : |-z - a - u| ≤ |z| + |a| + |u| := by
    calc
      _ ≤ |-z - a| + |u| := abs_difference_le_sum _ _
      _ ≤ _ := by linarith only [abs_difference_le_sum (-z) a, abs_neg z]
  have h01 : |z + b - u| ≤ |z| + |b| + |u| := by
    linarith only [abs_difference_le_sum (z+b) u, abs_add_le z b]
  have h02 : |a - b + u| ≤ |a| + |b| + |u| := by
    linarith only [abs_add_le (a-b) u, abs_difference_le_sum a b]
  have h10 : |a + u - w| ≤ |a| + |u| + |w| := by
    linarith only [abs_difference_le_sum (a+u) w, abs_add_le a u]
  have h11 : |-z - b - v| ≤ |z| + |b| + |v| := by
    linarith only [abs_difference_le_sum (-z-b) v, abs_difference_le_sum (-z) b, abs_neg z]
  have h12 : |z + b - u - a + w| ≤ |z| + |b| + |u| + |a| + |w| := by
    linarith only [abs_add_le (z+b-u-a) w, abs_difference_le_sum (z+b-u) a,
      abs_difference_le_sum (z+b) u, abs_add_le z b]
  have h20 : |w + z - a| ≤ |w| + |z| + |a| := by
    linarith only [abs_difference_le_sum (w+z) a, abs_add_le w z]
  have h21 : |-z - b - w| ≤ |z| + |b| + |w| := by
    linarith only [abs_difference_le_sum (-z-b) w, abs_difference_le_sum (-z) b, abs_neg z]
  have h22 : |-z - c - w| ≤ |z| + |c| + |w| := by
    linarith only [abs_difference_le_sum (-z-c) w, abs_difference_le_sum (-z) c, abs_neg z]
  simp [canonicalBoundary, Fintype.sum_prod_type, Fin.sum_univ_four, a, b, c, u, v, w, z] at *
  linarith only [h00, h01, h02, h10, h11, h12, h20, h21, h22,
    abs_nonneg c, abs_nonneg v, abs_nonneg z]

private theorem signed_leakage_bound (d : JointTable)
    (rows : ∀ i, ∑ j, d i j = 0) (cols : ∀ j, ∑ i, d i j = 0)
    (xor : ∀ k, xorWeight d k = 0) :
    (∑ i : Fin 4 × Fin 4, |d i.1 i.2|) ≤
      6 * ((∑ i : Fin 4, |d 3 i|) + ∑ i : Fin 4, |d i 3|) +
      3 / 2 * |coefficient d (1, 2)| := by
  have triangle_norm : (∑ i : Fin 4 × Fin 4, |canonicalTriangle i.1 i.2|) = 6 := by
    norm_num [canonicalTriangle, Fintype.sum_prod_type, Fin.sum_univ_four]
  calc
    _ ≤ ∑ i : Fin 4 × Fin 4, (|canonicalBoundary d i.1 i.2| +
          |coefficient d (1, 2) / 4| * |canonicalTriangle i.1 i.2|) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [canonical_reconstruction d rows cols xor i.1 i.2, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, triangle_norm, abs_div]
      norm_num
      linarith only [canonical_boundary_norm d]

private theorem calibration_with_leakage (p r q : Fin 4 → ℝ) (m n : JointTable)
    (hm : HasMarginals p r m) (hn : HasMarginals p r n)
    (hmq : ∀ k, xorWeight m k = q k) (hnq : ∀ k, xorWeight n k = q k) :
    totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) ≤
      3 / 4 * |coefficient m (1, 2) - coefficient n (1, 2)| + 6 * (p 3 + r 3) := by
  let d : JointTable := fun i j => m i j - n i j
  have rd (i : Fin 4) : ∑ j, d i j = 0 := by
    simp [d, Finset.sum_sub_distrib, hm.2.1 i, hn.2.1 i]
  have cd (j : Fin 4) : ∑ i, d i j = 0 := by
    simp [d, Finset.sum_sub_distrib, hm.2.2 j, hn.2.2 j]
  have xd (k : Fin 4) : xorWeight d k = 0 := by
    simp [xorWeight, d, Finset.sum_sub_distrib,
      show (∑ i, m i (i ^^^ k)) = q k from hmq k,
      show (∑ i, n i (i ^^^ k)) = q k from hnq k]
  have gd : coefficient d (1, 2) = coefficient m (1, 2) - coefficient n (1, 2) := by
    simp [coefficient, d, sub_mul, Finset.sum_sub_distrib]
  have point (i j : Fin 4) : |d i j| ≤ m i j + n i j := by
    change |m i j - n i j| ≤ _
    simpa [abs_of_nonneg (hm.1 i j), abs_of_nonneg (hn.1 i j)] using
      abs_difference_le_sum (m i j) (n i j)
  have extRow : (∑ j, |d 3 j|) ≤ 2 * p 3 := by
    calc
      _ ≤ ∑ j, (m 3 j + n 3 j) := Finset.sum_le_sum fun j _ => point 3 j
      _ = _ := by rw [Finset.sum_add_distrib, hm.2.1, hn.2.1]; ring
  have extCol : (∑ i, |d i 3|) ≤ 2 * r 3 := by
    calc
      _ ≤ ∑ i, (m i 3 + n i 3) := Finset.sum_le_sum fun i _ => point i 3
      _ = _ := by rw [Finset.sum_add_distrib, hm.2.2, hn.2.2]; ring
  have bound := signed_leakage_bound d rd cd xd
  rw [gd] at bound
  change (1 / 2 : ℝ) * (∑ i : Fin 4 × Fin 4, |d i.1 i.2|) ≤ _
  linarith only [bound, extRow, extCol]

private def trianglePos : JointTable :=
  ![![0, 0, 1/3, 0], ![1/3, 0, 0, 0], ![0, 1/3, 0, 0], ![0, 0, 0, 0]]

private def triangleNeg : JointTable :=
  ![![0, 1/3, 0, 0], ![0, 0, 1/3, 0], ![1/3, 0, 0, 0], ![0, 0, 0, 0]]

private def leakagePos : JointTable :=
  ![![0, 0, 2/6, 0], ![1/6, 1/6, 0, 0], ![0, 1/6, 0, 0], ![1/6, 0, 0, 0]]

private def leakageNeg : JointTable :=
  ![![1/6, 1/6, 0, 0], ![0, 0, 2/6, 0], ![1/6, 0, 0, 0], ![0, 1/6, 0, 0]]

private def commonPad : JointTable :=
  ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

private def witnessMix (a b : ℝ) (k l : JointTable) : JointTable :=
  fun i j => a * k i j + b * l i j + (1-a-b) * commonPad i j

private def rowMass (m : JointTable) (i : Fin 4) : ℝ := ∑ j, m i j

private def columnMass (m : JointTable) (j : Fin 4) : ℝ := ∑ i, m i j

private theorem canonical_attains (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    ∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ i, xorWeight m i = q i) ∧ (∀ i, xorWeight n i = q i) ∧
      p 3 + r 3 ≤ η ∧ |coefficient m (1, 2) - coefficient n (1, 2)| ≤ δ ∧
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) =
        min 1 (3/4 * δ + 6 * η) := by
  let a := min 1 (3/4 * δ)
  let b := min (1-a) (6*η)
  have ha : 0 ≤ a := le_min (by norm_num) (mul_nonneg (by norm_num) hδ)
  have ha1 : a ≤ 1 := min_le_left _ _
  have had : a ≤ 3/4 * δ := min_le_right _ _
  have hb : 0 ≤ b := le_min (sub_nonneg.mpr ha1) (mul_nonneg (by norm_num) hη)
  have hab : b ≤ 1-a := min_le_left _ _
  have hbe : b ≤ 6*η := min_le_right _ _
  have pad : 0 ≤ 1-a-b := by linarith only [hab]
  have mass : a + b = min 1 (3/4 * δ + 6 * η) := by
    dsimp [a, b] at *
    rcases le_total (3 / 4 * δ) 1 with h | h
    · rw [min_eq_right h]
      rcases le_total (6 * η) (1 - 3 / 4 * δ) with h' | h'
      · rw [min_eq_right h', min_eq_right (by linarith only [h'])]
      · rw [min_eq_left h', min_eq_left (by linarith only [h'])]
        ring
    · rw [min_eq_left h]
      have h' : 0 ≤ 6*η := by positivity
      have h'' : 1 ≤ 3 / 4 * δ + 6 * η := by linarith only [h,h']
      rw [min_eq_left h'', min_eq_left (by linarith only [h'])]
      ring
  let m := witnessMix a b trianglePos leakagePos
  let n := witnessMix a b triangleNeg leakageNeg
  refine ⟨rowMass m, columnMass m, xorWeight m, m, n, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · norm_num [m, rowMass, witnessMix, trianglePos, leakagePos, commonPad, Fin.sum_univ_four]
    ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [m, witnessMix, trianglePos, leakagePos, commonPad] <;> linarith only [pad, ha, hb]
  · intro i; rfl
  · intro j; rfl
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [n, witnessMix, triangleNeg, leakageNeg, commonPad] <;> positivity
  · intro i
    fin_cases i <;>
      norm_num [m, n, rowMass, witnessMix, trianglePos, triangleNeg, leakagePos, leakageNeg,
        commonPad, Fin.sum_univ_four] <;> ring
  · intro j
    fin_cases j <;>
      norm_num [m, n, columnMass, witnessMix, trianglePos, triangleNeg, leakagePos, leakageNeg,
        commonPad, Fin.sum_univ_four] <;> ring
  · intro k
    fin_cases k <;>
      norm_num [m, n, xorWeight, witnessMix, trianglePos, triangleNeg, leakagePos, leakageNeg,
        commonPad, Fin.sum_univ_four] <;> ring
  · norm_num [m, rowMass, columnMass, witnessMix, trianglePos, leakagePos, commonPad,
      Fin.sum_univ_four]
    linarith only [hbe]
  · have diff : coefficient m (1, 2) - coefficient n (1, 2) = 4/3*a := by
      norm_num [m, n, coefficient_expand, witnessMix, trianglePos, triangleNeg, leakagePos,
        leakageNeg, commonPad, Fintype.sum_prod_type, Fin.sum_univ_four, pauliProduct, pauliSign]
      ring
    rw [diff, abs_of_nonneg (mul_nonneg (by norm_num) ha)]
    linarith only [had]
  · rw [← mass]
    simp [totalVariation, m, n, witnessMix, trianglePos, triangleNeg, leakagePos,
      leakageNeg, commonPad, Fintype.sum_prod_type, Fin.sum_univ_four]
    ring_nf
    rw [abs_of_nonneg hb,
      abs_of_nonpos (show b * (-1/6) + a * (-1/3) ≤ 0 by linarith only [ha, hb]),
      abs_of_nonneg (show 0 ≤ b * (1/3) + a * (1/3) by linarith only [ha, hb]),
      abs_of_nonneg (show 0 ≤ b * (1/6) + a * (1/3) by linarith only [ha, hb]),
      abs_of_nonpos (show b * (-1/3) + a * (-1/3) ≤ 0 by linarith only [ha, hb])]
    ring

open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
open D5.S3.TotalVariation.Pinsker (totalVariation)
open Finset

namespace PauliTriangleAxes

set_option autoImplicit false

/-- For each ordered pair, relabel its two nontrivial characters as axes 1 and 2. -/
private def labelMap (k : Fin 6) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 2, 3], ![0, 2, 1, 3],
    ![2, 0, 1, 3], ![1, 2, 0, 3], ![2, 1, 0, 3]] k

private noncomputable def labelPerm (k : Fin 6) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (labelMap k) (by
    have bijective : ∀ l : Fin 6, Function.Bijective (labelMap l) := by decide
    exact bijective k)

@[simp] private theorem labelPerm_three (k : Fin 6) : labelPerm k 3 = 3 := by
  change labelMap k 3 = 3
  exact (by decide : ∀ l : Fin 6, labelMap l 3 = 3) k

@[simp] private theorem labelPerm_symm_three (k : Fin 6) : (labelPerm k).symm 3 = 3 := by
  apply (labelPerm k).injective
  simp

/-- On XOR labels the affine translation cancels. -/
private def xorMap (k : Fin 6) (x : Fin 4) : Fin 4 := labelMap k x ^^^ labelMap k 0

private noncomputable def xorPerm (k : Fin 6) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (xorMap k) (by
    have bijective : ∀ l : Fin 6, Function.Bijective (xorMap l) := by decide
    exact bijective k)

private theorem label_xor (k : Fin 6) (i x : Fin 4) :
    labelPerm k (i ^^^ x) = labelPerm k i ^^^ xorPerm k x := by
  change labelMap k (i ^^^ x) = labelMap k i ^^^ xorMap k x
  exact (by decide : ∀ (l : Fin 6) (a b : Fin 4),
    labelMap l (a ^^^ b) = labelMap l a ^^^ xorMap l b) k i x

private def relabel (e : Equiv.Perm (Fin 4)) (m : JointTable) : JointTable :=
  fun i j => m (e i) (e j)

@[simp] private theorem relabel_cancel (e : Equiv.Perm (Fin 4)) (m : JointTable) :
    relabel e (relabel e.symm m) = m := by
  funext i j
  simp [relabel]

private noncomputable abbrev tableTV (m n : JointTable) : ℝ :=
  totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2) (fun ij => n ij.1 ij.2)

private theorem relabel_tv (e : Equiv.Perm (Fin 4)) (m n : JointTable) :
    tableTV (relabel e m) (relabel e n) = tableTV m n := by
  change (1 / 2 : ℝ) * ∑ ij : Fin 4 × Fin 4, |m (e ij.1) (e ij.2) - n (e ij.1) (e ij.2)| = _
  exact congrArg (fun v : ℝ => (1 / 2 : ℝ) * v)
    ((e.prodCongr e).sum_comp (fun ij => |m ij.1 ij.2 - n ij.1 ij.2|))

private theorem relabel_marginals (e : Equiv.Perm (Fin 4)) {p r : Fin 4 → ℝ} {m : JointTable}
    (hm : HasMarginals p r m) : HasMarginals (p ∘ e) (r ∘ e) (relabel e m) := by
  refine ⟨fun i j => hm.1 (e i) (e j), fun i => ?_, fun j => ?_⟩
  · change (∑ j, m (e i) (e j)) = p (e i)
    rw [Equiv.sum_comp e (m (e i)), hm.2.1]
  · change (∑ i, m (e i) (e j)) = r (e j)
    rw [Equiv.sum_comp e (fun i => m i (e j)), hm.2.2]

private theorem relabel_xor (k : Fin 6) (m : JointTable) (x : Fin 4) :
    xorWeight (relabel (labelPerm k) m) x = xorWeight m (xorPerm k x) := by
  simp only [xorWeight, relabel, label_xor]
  exact Equiv.sum_comp (labelPerm k) (fun i => m i (i ^^^ xorPerm k x))

private theorem relabel_symm_xor (k : Fin 6) (m : JointTable) (x : Fin 4) :
    xorWeight (relabel (labelPerm k).symm m) x = xorWeight m ((xorPerm k).symm x) := by
  simpa only [relabel_cancel, Equiv.apply_symm_apply] using
    (relabel_xor k (relabel (labelPerm k).symm m) ((xorPerm k).symm x)).symm

private def orientation (k : Fin 6) : ℤ := ![1, -1, 1, -1, -1, -1] k

private theorem character_relabel (k : Fin 6) (ij : Fin 4 × Fin 4) :
    pauliProduct (1, 2) ij = orientation k *
      pauliProduct (index k) (labelPerm k ij.1, labelPerm k ij.2) := by
  change pauliProduct (1, 2) ij = orientation k *
    pauliProduct (index k) (labelMap k ij.1, labelMap k ij.2)
  exact (by decide : ∀ (l : Fin 6) (p : Fin 4 × Fin 4),
    pauliProduct (1, 2) p = orientation l *
      pauliProduct (index l) (labelMap l p.1, labelMap l p.2)) k ij

private theorem coefficient_relabel (k : Fin 6) (m : JointTable) :
    coefficient (relabel (labelPerm k) m) (1, 2) = orientation k * coefficient m (index k) := by
  let e := labelPerm k
  simp only [coefficient_expand, relabel]
  rw [Finset.mul_sum]
  have h := (e.prodCongr e).sum_comp (fun ij =>
    (orientation k : ℝ) * (m ij.1 ij.2 * (pauliProduct (index k) ij : ℝ)))
  convert h using 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [character_relabel k a, Int.cast_mul]
  exact mul_left_comm (m (e a.1) (e a.2)) (orientation k : ℝ)
    (pauliProduct (index k) (e a.1, e a.2) : ℝ)

private theorem relabel_readout_gap (k : Fin 6) (m n : JointTable) :
    |coefficient (relabel (labelPerm k) m) (1, 2) - coefficient (relabel (labelPerm k) n) (1, 2)| =
      |coefficient m (index k) - coefficient n (index k)| := by
  rw [coefficient_relabel, coefficient_relabel, ← mul_sub, abs_mul]
  have h : |(orientation k : ℝ)| = 1 := by
    fin_cases k <;> norm_num [orientation]
  rw [h, one_mul]

private theorem relabel_symm_readout_gap (k : Fin 6) (m n : JointTable) :
    |coefficient (relabel (labelPerm k).symm m) (index k) -
      coefficient (relabel (labelPerm k).symm n) (index k)| =
      |coefficient m (1, 2) - coefficient n (1, 2)| := by
  simpa only [relabel_cancel] using
    (relabel_readout_gap k (relabel (labelPerm k).symm m) (relabel (labelPerm k).symm n)).symm

end PauliTriangleAxes

open PauliTriangleAxes

private theorem normalized_tv_le_one (p r : Fin 4 → ℝ) (m n : JointTable)
    (hp : (∑ i, p i) = 1) (hm : HasMarginals p r m) (hn : HasMarginals p r n) :
    tableTV m n ≤ 1 := by
  exact D5.S3.TotalVariation.Metric.total_variation_le_one
    (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2)
    ⟨fun i => hm.1 i.1 i.2, by simpa [Fintype.sum_prod_type, hm.2.1] using hp⟩
    ⟨fun i => hn.1 i.1 i.2, by simpa [Fintype.sum_prod_type, hn.2.1] using hp⟩

/-- The sharp joint total variation bound from one cross-axis readout and a
bound on the omitted label's combined marginal weight. -/
theorem sharp_single_readout (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (k : Fin 6) :
    let largest := min 1 (3/4 * δ + 6 * η)
    (∀ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 → HasMarginals p r m → HasMarginals p r n →
      (∀ i, xorWeight m i = q i) → (∀ i, xorWeight n i = q i) →
      p 3 + r 3 ≤ η → |coefficient m (index k) - coefficient n (index k)| ≤ δ →
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) ≤ largest) ∧
    (∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ i, xorWeight m i = q i) ∧ (∀ i, xorWeight n i = q i) ∧
      p 3 + r 3 ≤ η ∧ |coefficient m (index k) - coefficient n (index k)| ≤ δ ∧
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) = largest) := by
  dsimp only
  constructor
  · intro p r q m n hp hm hn hmq hnq hleak hgap
    refine le_min (normalized_tv_le_one p r m n hp hm hn) ?_
    have bound := calibration_with_leakage (p ∘ labelPerm k) (r ∘ labelPerm k) (q ∘ xorPerm k)
      (relabel (labelPerm k) m) (relabel (labelPerm k) n)
      (relabel_marginals _ hm) (relabel_marginals _ hn)
      (fun i => (relabel_xor k m i).trans (hmq (xorPerm k i)))
      (fun i => (relabel_xor k n i).trans (hnq (xorPerm k i)))
    change tableTV (relabel (labelPerm k) m) (relabel (labelPerm k) n) ≤ _ at bound
    rw [relabel_tv, relabel_readout_gap] at bound
    simp only [Function.comp_apply, labelPerm_three] at bound
    linarith only [bound, hleak, hgap]
  · obtain ⟨p, r, q, m, n, hp, hm, hn, hmq, hnq, hleak, hgap, htv⟩ :=
      canonical_attains δ η hδ hη
    refine ⟨p ∘ (labelPerm k).symm, r ∘ (labelPerm k).symm, q ∘ (xorPerm k).symm,
      relabel (labelPerm k).symm m, relabel (labelPerm k).symm n, ?_, relabel_marginals _ hm,
      relabel_marginals _ hn, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((labelPerm k).symm.sum_comp p).trans hp
    · exact fun i => (relabel_symm_xor k m i).trans (hmq ((xorPerm k).symm i))
    · exact fun i => (relabel_symm_xor k n i).trans (hnq ((xorPerm k).symm i))
    · simpa using hleak
    · rwa [relabel_symm_readout_gap]
    · exact (relabel_tv (labelPerm k).symm m n).trans htv

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout
