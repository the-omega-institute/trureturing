/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingPatternMass
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingPatternMass
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: The sharp mass of a cyclic sign pattern is the sum of four atom-and-cut capacities. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber

/-! Omega original. -/

open Finset Convexity
open scoped BigOperators
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingPatternMass

/-- The side of the cut with nonidentity character k. -/
private def cutSide (k i : Fin 4) : Bool := !(i == 0 || i == k)

/-- The actual signed mass in one binary joint cut cell. -/
private noncomputable def cutMass (m : JointTable) (k : Fin 4) (a b : Bool) : ℝ :=
  ∑ i, ∑ j, if cutSide k i = a ∧ cutSide k j = b then m i j else 0

private noncomputable abbrev rowLaw (m : JointTable) (i : Fin 4) : ℝ := ∑ j, m i j
private noncomputable abbrev colLaw (m : JointTable) (j : Fin 4) : ℝ := ∑ i, m i j
private noncomputable def mass (m : JointTable) : ℝ := ∑ i, rowLaw m i

private noncomputable def outside (T : ℝ) (w : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  T - w 0 - w k

private noncomputable def cutFormula (T s t u : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | false, false => (2 * T - s - t - u) / 2
  | true, false => (s - t + u) / 2
  | false, true => (-s + t + u) / 2
  | true, true => (s + t - u) / 2

private theorem cutMass_eq_laws (m : JointTable) (k : Fin 4) (hk : k ≠ 0) (a b : Bool) :
    cutMass m k a b = cutFormula (mass m)
      (outside (mass m) (rowLaw m) k) (outside (mass m) (colLaw m) k)
      (outside (mass m) (xorWeight m) k) a b := by
  have hkCases : k = 1 ∨ k = 2 ∨ k = 3 := by
    fin_cases k <;> first | contradiction | decide
  rcases hkCases with rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [cutMass, cutSide, cutFormula, outside, mass, rowLaw, colLaw,
      xorWeight, xor_table, xorTable, Fin.sum_univ_four] <;> ring

private theorem cutMass_eq_of_laws (m n : JointTable)
    (hrow : ∀ i, (∑ j, m i j) = ∑ j, n i j)
    (hcol : ∀ j, (∑ i, m i j) = ∑ i, n i j)
    (hxor : ∀ k, xorWeight m k = xorWeight n k)
    (k : Fin 4) (hk : k ≠ 0) (a b : Bool) :
    cutMass m k a b = cutMass n k a b := by
  rw [cutMass_eq_laws m k hk, cutMass_eq_laws n k hk]
  simp only [outside, mass, rowLaw, colLaw, hrow, hcol, hxor]

private theorem total_columns (d : JointTable) : (∑ j, colLaw d j) = mass d := by
  exact Finset.sum_comm

private theorem total_xor (d : JointTable) : (∑ k, xorWeight d k) = mass d := by
  have inv : ∀ i k : Fin 4, i ^^^ (i ^^^ k) = k := by decide
  unfold xorWeight mass rowLaw
  rw [sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Equiv.sum_comp (Function.Involutive.toPerm (fun k => i ^^^ k) (inv i)) (d i)

private noncomputable def normalize (w : Fin 4 → ℝ) (T : ℝ)
    (hT : 0 < T) (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = T) : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm (fun i => w i / T)
  nonneg := fun i => div_nonneg (hn i) hT.le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    change (∑ i, w i / T) = 1
    rw [← sum_div, ht, div_self hT.ne']

private theorem normalized_outside (w : Fin 4 → ℝ) (T : ℝ)
    (hT : 0 < T) (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = T) (k : Fin 4) :
    outside 1 (normalize w T hT hn ht).weights k = outside T w k / T := by
  change 1 - w 0 / T - w k / T = (T - w 0 - w k) / T
  rw [sub_div, sub_div, div_self hT.ne']

private theorem triangle_of_cut_cells (T s t u : ℝ) (hT : 0 < T)
    (h00 : 0 ≤ cutFormula T s t u false false)
    (h10 : 0 ≤ cutFormula T s t u true false)
    (h01 : 0 ≤ cutFormula T s t u false true)
    (h11 : 0 ≤ cutFormula T s t u true true) :
    |s / T - t / T| ≤ u / T ∧ u / T ≤ min (s / T + t / T) (2 - s / T - t / T) := by
  have hlast : (2 : ℝ) - s / T - t / T = (2 * T - s - t) / T := by
    rw [sub_div, sub_div, mul_div_cancel_right₀ _ hT.ne']
  simp only [cutFormula] at h00 h10 h01 h11
  rw [abs_le, le_min_iff, hlast, ← sub_div, ← neg_div, ← add_div]
  simp only [div_le_div_iff_of_pos_right hT]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A signed table has a nonnegative representative when its atomic and cut masses are nonnegative. -/
private theorem exists_nonneg_matching_signed_laws (d : JointTable)
    (hrow : ∀ i, 0 ≤ ∑ j, d i j)
    (hcol : ∀ j, 0 ≤ ∑ i, d i j)
    (hxor : ∀ k, 0 ≤ xorWeight d k)
    (hcuts : ∀ k, k ≠ 0 → ∀ a b, 0 ≤ cutMass d k a b) :
    ∃ m, HasMarginals (fun i => ∑ j, d i j) (fun j => ∑ i, d i j) m ∧
      ∀ k, xorWeight m k = xorWeight d k := by
  have hmass : 0 ≤ mass d := sum_nonneg fun i _ => hrow i
  rcases hmass.eq_or_lt with hzero | hpos
  · have zeroLaw (w : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = mass d) :
        ∀ i, w i = 0 := by
      intro i
      exact (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp (ht.trans hzero.symm) i (mem_univ i)
    have hr := zeroLaw (rowLaw d) hrow rfl
    have hc := zeroLaw (colLaw d) hcol (total_columns d)
    have hx := zeroLaw (xorWeight d) hxor (total_xor d)
    exact ⟨fun _ _ => 0, ⟨fun _ _ => le_rfl, by simpa [rowLaw] using fun i => (hr i).symm,
      by simpa [colLaw] using fun j => (hc j).symm⟩, by simpa [xorWeight] using fun k => (hx k).symm⟩
  · let P := normalize (rowLaw d) (mass d) hpos hrow rfl
    let R := normalize (colLaw d) (mass d) hpos hcol (total_columns d)
    let Q := normalize (xorWeight d) (mass d) hpos hxor (total_xor d)
    obtain ⟨m, hm, hmq⟩ := (exists_coupling_iff_cuts P R Q).mpr (by
      intro k hk
      change |outside 1 P.weights k - outside 1 R.weights k| ≤ outside 1 Q.weights k ∧
        outside 1 Q.weights k ≤ min (outside 1 P.weights k + outside 1 R.weights k)
          (2 - outside 1 P.weights k - outside 1 R.weights k)
      have hp (k : Fin 4) : outside 1 P.weights k = outside (mass d) (rowLaw d) k / mass d :=
        normalized_outside (rowLaw d) (mass d) hpos hrow rfl k
      have hr (k : Fin 4) : outside 1 R.weights k = outside (mass d) (colLaw d) k / mass d :=
        normalized_outside (colLaw d) (mass d) hpos hcol (total_columns d) k
      have hq (k : Fin 4) : outside 1 Q.weights k = outside (mass d) (xorWeight d) k / mass d :=
        normalized_outside (xorWeight d) (mass d) hpos hxor (total_xor d) k
      rw [hp, hr, hq]
      have hc (a b : Bool) := hcuts k hk a b
      simp only [cutMass_eq_laws d k hk] at hc
      exact triangle_of_cut_cells _ _ _ _ hpos (hc false false) (hc true false)
        (hc false true) (hc true true))
    refine ⟨fun i j => mass d * m i j, ⟨fun i j => mul_nonneg hmass (hm.1 i j), ?_, ?_⟩, ?_⟩
    · intro i
      rw [← mul_sum, hm.2.1]
      change mass d * (rowLaw d i / mass d) = rowLaw d i
      field_simp
    · intro j
      rw [← mul_sum, hm.2.2]
      change mass d * (colLaw d j / mass d) = colLaw d j
      field_simp
    · intro k
      have hs : mass d * Q.weights k = xorWeight d k := by
        change mass d * (xorWeight d k / mass d) = xorWeight d k
        field_simp
      exact (mul_sum ..).symm.trans ((congrArg (mass d * ·) (hmq k)).trans hs)

private def cutIndex (a b : Bool) : Fin 4 :=
  if a then (if b then 3 else 2) else (if b then 1 else 0)

private def bin (projection : Fin 6) (ij : PauliCell) : Fin 4 :=
  ![ij.1, ij.2, ij.1 ^^^ ij.2,
    cutIndex (cutSide 1 ij.1) (cutSide 1 ij.2),
    cutIndex (cutSide 2 ij.1) (cutSide 2 ij.2),
    cutIndex (cutSide 3 ij.1) (cutSide 3 ij.2)] projection

private noncomputable def binMass (m : JointTable) (projection : Fin 6) (label : Fin 4) : ℝ :=
  ∑ ij : PauliCell, if bin projection ij = label then m ij.1 ij.2 else 0

/-- The six upper bounds on one cell come from its row, column, XOR
diagonal and the three binary cut cells containing it. -/
noncomputable def cellCapacity (m : JointTable) (ij : PauliCell) : ℝ :=
  ((univ : Finset (Fin 6)).image (fun p => binMass m p (bin p ij))).min'
    (Nonempty.image univ_nonempty _)

/-- The four cells of an observed sign pattern are a block of the opposite cycle. -/
def patternCell (rev : Bool) (pattern row : Fin 4) : PauliCell :=
  fixedCycleBlocks (!rev) (pattern, row)

/-- Probability mass of the selected observed cyclic sign pattern. -/
noncomputable def patternMass (rev : Bool) (pattern : Fin 4) (m : JointTable) : ℝ :=
  ∑ row, m (patternCell rev pattern row).1 (patternCell rev pattern row).2

private theorem transverse : ∀ (rev : Bool) (s : Fin 4) (p : Fin 6) (r : Fin 4),
    ∀ u : Fin 4, bin p (patternCell rev s r) = bin p (patternCell rev s u) → r = u := by
  decide

private theorem meets_every_bin : ∀ (rev : Bool) (s : Fin 4) (p : Fin 6) (l : Fin 4),
    ∃ r : Fin 4, bin p (patternCell rev s r) = l := by
  decide

private theorem binMass_sub (a b : JointTable) (p : Fin 6) (l : Fin 4) :
    binMass (fun i j => a i j - b i j) p l = binMass a p l - binMass b p l := by
  unfold binMass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro ij _
  split_ifs <;> ring

private theorem capacity_le (m : JointTable) (ij : PauliCell) (p : Fin 6) :
    cellCapacity m ij ≤ binMass m p (bin p ij) :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ p))

private theorem cell_le_binMass (m : JointTable) (hn : ∀ i j, 0 ≤ m i j)
    (ij : PauliCell) (p : Fin 6) : m ij.1 ij.2 ≤ binMass m p (bin p ij) := by
  have h := single_le_sum
    (f := fun ab : PauliCell => if bin p ab = bin p ij then m ab.1 ab.2 else 0)
    (s := univ) (a := ij)
    (fun ab _ => by split_ifs <;> simp [hn]) (mem_univ ij)
  simpa [binMass] using h

private theorem cell_le_capacity (m : JointTable) (hn : ∀ i j, 0 ≤ m i j)
    (ij : PauliCell) : m ij.1 ij.2 ≤ cellCapacity m ij := by
  apply le_min'
  rintro _ h
  obtain ⟨p, _, rfl⟩ := mem_image.mp h
  exact cell_le_binMass m hn ij p

private theorem capacity_nonneg (m : JointTable) (hb : ∀ p l, 0 ≤ binMass m p l)
    (ij : PauliCell) : 0 ≤ cellCapacity m ij := by
  apply le_min'
  rintro _ h
  obtain ⟨p, _, rfl⟩ := mem_image.mp h
  exact hb p _

private noncomputable def strip (m : JointTable) (rev : Bool) (s : Fin 4) : JointTable :=
  fun i j => if ((fixedCycleBlocks (!rev)).symm (i,j)).1 = s
    then cellCapacity m (i,j) else 0

private theorem strips_pattern_cell (m : JointTable) (rev : Bool) (s r : Fin 4) :
    strip m rev s (patternCell rev s r).1 (patternCell rev s r).2 =
      cellCapacity m (patternCell rev s r) := by
  simp [strip, patternCell]

private theorem binMass_strip (m : JointTable) (rev : Bool) (s : Fin 4) (p : Fin 6) (r : Fin 4) :
    binMass (strip m rev s) p (bin p (patternCell rev s r)) =
      cellCapacity m (patternCell rev s r) := by
  unfold binMass
  rw [sum_eq_single (patternCell rev s r)]
  · simpa only [ite_true] using strips_pattern_cell m rev s r
  · intro ij _ hne
    by_cases hbin : bin p ij = bin p (patternCell rev s r)
    · simp only [hbin, ite_true]
      unfold strip
      split_ifs with hs
      · exfalso
        let x := (fixedCycleBlocks (!rev)).symm ij
        have hx : patternCell rev s x.2 = ij := by
          unfold patternCell
          rw [← hs]
          exact (fixedCycleBlocks (!rev)).apply_symm_apply ij
        have hr : x.2 = r :=
          transverse rev s p x.2 r (hx ▸ hbin)
        exact hne (hx.symm.trans (congrArg (patternCell rev s) hr))
      · rfl
    · simp [hbin]
  · simp

private theorem remaining_bin_nonneg (m : JointTable) (rev : Bool) (s : Fin 4) (p : Fin 6)
    (l : Fin 4) :
    0 ≤ binMass (fun i j => m i j - strip m rev s i j) p l := by
  obtain ⟨r, hl⟩ := meets_every_bin rev s p l
  rw [← hl, binMass_sub, binMass_strip]
  exact sub_nonneg.mpr (capacity_le m _ p)


private theorem row_binMass (m : JointTable) (i : Fin 4) :
    binMass m 0 i = ∑ j, m i j := by
  fin_cases i <;> simp [binMass, Fintype.sum_prod_type, bin, Fin.sum_univ_four]

private theorem col_binMass (m : JointTable) (j : Fin 4) :
    binMass m 1 j = ∑ i, m i j := by
  fin_cases j <;> simp [binMass, Fintype.sum_prod_type, bin, Fin.sum_univ_four]

private theorem xor_binMass (m : JointTable) (k : Fin 4) :
    binMass m 2 k = xorWeight m k := by
  fin_cases k <;>
    simp [binMass, Fintype.sum_prod_type, bin, Fin.sum_univ_four, xor_table, xorTable, xorWeight]

private theorem cutIndex_eq_iff : ∀ a b c d : Bool,
    cutIndex a b = cutIndex c d ↔ a = c ∧ b = d := by
  decide

private def projectionOfCut (k : Fin 4) : Fin 6 :=
  ⟨k.val + 2, by omega⟩

private theorem cut_projection : ∀ (k : Fin 4), k ≠ 0 → ∀ ij : PauliCell,
    bin (projectionOfCut k) ij = cutIndex (cutSide k ij.1) (cutSide k ij.2) := by
  decide

private theorem cut_binMass (m : JointTable) (k : Fin 4) (hk : k ≠ 0) (a b : Bool) :
    binMass m (projectionOfCut k) (cutIndex a b) = cutMass m k a b := by
  simp only [binMass, Fintype.sum_prod_type, cut_projection k hk, cutIndex_eq_iff, cutMass]

private theorem every_cut_label : ∀ l : Fin 4, ∃ a b : Bool, l = cutIndex a b := by
  decide

private theorem remaining_table (m : JointTable)
    (h : ∀ p l, 0 ≤ binMass m p l) :
    ∃ n, HasMarginals (rowLaw m) (colLaw m) n ∧
      ∀ k, xorWeight n k = xorWeight m k := by
  apply exists_nonneg_matching_signed_laws m
  · intro i
    simpa only [row_binMass] using h 0 i
  · intro j
    simpa only [col_binMass] using h 1 j
  · intro k
    simpa only [xor_binMass] using h 2 k
  · intro k hk a b
    simpa only [cut_binMass _ _ hk] using h (projectionOfCut k) (cutIndex a b)

private theorem equal_binMass {m n : JointTable}
    (hrow : ∀ i, rowLaw m i = rowLaw n i) (hcol : ∀ j, colLaw m j = colLaw n j)
    (hxor : ∀ k, xorWeight m k = xorWeight n k) (p : Fin 6) (l : Fin 4) :
    binMass m p l = binMass n p l := by
  have hcut (k : Fin 4) (hk : k ≠ 0) :
      binMass m (projectionOfCut k) l = binMass n (projectionOfCut k) l := by
    obtain ⟨a, b, rfl⟩ := every_cut_label l
    rw [cut_binMass m k hk, cut_binMass n k hk]
    exact cutMass_eq_of_laws m n hrow hcol hxor k hk a b
  fin_cases p
  · exact (row_binMass m l).trans ((hrow l).trans (row_binMass n l).symm)
  · exact (col_binMass m l).trans ((hcol l).trans (col_binMass n l).symm)
  · exact (xor_binMass m l).trans ((hxor l).trans (xor_binMass n l).symm)
  · exact hcut 1 (by decide)
  · exact hcut 2 (by decide)
  · exact hcut 3 (by decide)

/-- The observed signs attached to a pattern, read at its row-zero cell. -/
def patternSign (rev : Bool) (pattern : Fin 4) (k : Fin 3) : ℤ :=
  productSign (observedCycle rev k) (patternCell rev pattern 0)

private theorem pattern_indicator : ∀ (rev : Bool) (s : Fin 4) (ij : PauliCell),
    (4 : ℤ) * (if ((fixedCycleBlocks (!rev)).symm ij).1 = s then 1 else 0) =
      1 + ∑ k, patternSign rev s k * productSign (observedCycle rev k) ij := by
  decide

private theorem sum_pattern (m : JointTable) (rev : Bool) (s : Fin 4) :
    (∑ ij : PauliCell, if ((fixedCycleBlocks (!rev)).symm ij).1 = s then m ij.1 ij.2 else 0) =
      patternMass rev s m := by
  rw [← Equiv.sum_comp (fixedCycleBlocks (!rev)), Fintype.sum_prod_type]
  simp [patternMass, patternCell, sum_ite_irrel]

private theorem pattern_mass_readout (m : JointTable) (rev : Bool) (s : Fin 4) :
    4 * patternMass rev s m =
      (∑ ij : PauliCell, m ij.1 ij.2) +
        ∑ k, (patternSign rev s k : ℝ) * coefficient m (observedCycle rev k) := by
  rw [← sum_pattern, mul_sum]
  simp only [coefficient, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 3)))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro ij _
  have hfactor : (4 : ℝ) * (if ((fixedCycleBlocks (!rev)).symm ij).1 = s then 1 else 0) =
      1 + ∑ k, (patternSign rev s k : ℝ) * (productSign (observedCycle rev k) ij : ℝ) := by
    exact_mod_cast pattern_indicator rev s ij
  calc
    _ = (4 * (if ((fixedCycleBlocks (!rev)).symm ij).1 = s then 1 else 0)) * m ij.1 ij.2 := by
      split_ifs <;> ring
    _ = _ := by
      rw [hfactor, add_mul, sum_mul]
      simp only [one_mul]
      congr 1
      apply sum_congr rfl
      intro k _
      ring


/-- The sharp attainable mass at fixed row, column and XOR laws. The base is
any realizing table for those laws and is used only through its atom and cut
masses. The second conclusion recovers the pattern mass from the cyclic reads. -/
theorem sharp_pattern_mass (rev : Bool) (s : Fin 4) (base : JointTable)
    (hbase : ∀ i j, 0 ≤ base i j) (htotal : (∑ ij : PauliCell, base ij.1 ij.2) = 1) :
    let compatible := fun m : JointTable =>
      HasMarginals (fun i => ∑ j, base i j) (fun j => ∑ i, base i j) m ∧
        ∀ k, xorWeight m k = xorWeight base k
    IsGreatest {d : ℝ | ∃ m, compatible m ∧ patternMass rev s m = d}
      (∑ r, cellCapacity base (patternCell rev s r)) ∧
    (∀ m, compatible m →
      4 * patternMass rev s m = 1 +
        ∑ k, (patternSign rev s k : ℝ) * coefficient m (observedCycle rev k)) := by
  let compatible := fun m : JointTable =>
    HasMarginals (rowLaw base) (colLaw base) m ∧
      ∀ k, xorWeight m k = xorWeight base k
  change IsGreatest {d : ℝ | ∃ m, compatible m ∧ patternMass rev s m = d} _ ∧ _
  have bound (m : JointTable) (hm : compatible m) :
      patternMass rev s m ≤ ∑ r, cellCapacity base (patternCell rev s r) := by
    apply sum_le_sum
    intro r _
    have hcap : cellCapacity m (patternCell rev s r) = cellCapacity base (patternCell rev s r) := by
      unfold cellCapacity
      simp only [equal_binMass hm.1.2.1 hm.1.2.2 hm.2]
    rw [← hcap]
    exact cell_le_capacity m hm.1.1 _
  have hb p l : 0 ≤ binMass base p l :=
    sum_nonneg fun ij _ => by split_ifs <;> simp [hbase]
  let remainder := fun i j => base i j - strip base rev s i j
  obtain ⟨padding, hp, hpx⟩ :=
    remaining_table remainder (remaining_bin_nonneg base rev s)
  let witness := fun i j => padding i j + strip base rev s i j
  have hw : compatible witness := by
    refine ⟨⟨fun i j => add_nonneg (hp.1 i j) ?_, ?_, ?_⟩, ?_⟩
    · unfold strip
      split_ifs
      · exact capacity_nonneg base hb _
      · exact le_rfl
    · intro i
      simp only [witness, sum_add_distrib, hp.2.1, rowLaw, remainder, sum_sub_distrib, sub_add_cancel]
    · intro j
      simp only [witness, sum_add_distrib, hp.2.2, colLaw, remainder, sum_sub_distrib, sub_add_cancel]
    · intro k
      have hx := hpx k
      simp only [xorWeight, remainder, sum_sub_distrib] at hx
      simp only [xorWeight, witness, sum_add_distrib, hx, sub_add_cancel]
  have hreach : (∑ r, cellCapacity base (patternCell rev s r)) ≤ patternMass rev s witness := by
    apply sum_le_sum
    intro r _
    simp only [witness, strips_pattern_cell]
    linarith [hp.1 (patternCell rev s r).1 (patternCell rev s r).2]
  refine ⟨⟨⟨witness, hw, le_antisymm (bound witness hw) hreach⟩, ?_⟩, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact bound m hm
  · intro m hm
    have hm' : compatible m := hm
    have ht : (∑ ij : PauliCell, m ij.1 ij.2) = 1 := by
      rw [Fintype.sum_prod_type] at htotal ⊢
      simpa only [hm'.1.2.1, rowLaw] using htotal
    rw [pattern_mass_readout, ht]

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingPatternMass
