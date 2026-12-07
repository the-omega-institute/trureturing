/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: The sharp minimum Bell-weight negativity for unequal Pauli marginals. -/

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal

noncomputable section

open Convexity

abbrev JointTable := Fin 4 → Fin 4 → ℝ

/-- A nonnegative table with the given row and column marginals. -/
def HasMarginals (p r : Fin 4 → ℝ) (m : JointTable) : Prop :=
  (∀ i j, 0 ≤ m i j) ∧ (∀ i, (∑ j, m i j) = p i) ∧ (∀ j, (∑ i, m i j) = r j)

/-- The probability of the XOR label `k` in a joint table. -/
def xorWeight (m : JointTable) (k : Fin 4) : ℝ := ∑ i, m i (i ^^^ k)

private theorem sum_weights (P : StdSimplex ℝ (Fin 4)) : ∑ i, P.weights i = 1 := by
  rw [← P.total, Finsupp.sum_fintype]
  intro _
  rfl

private theorem hasMarginals_product (P R : StdSimplex ℝ (Fin 4)) :
    HasMarginals P.weights R.weights (fun i j => P.weights i * R.weights j) := by
  refine ⟨fun i j => mul_nonneg (P.nonneg i) (R.nonneg j), ?_, ?_⟩
  · intro i
    simp [← Finset.mul_sum]
  · intro j
    simp [← Finset.sum_mul]

private theorem sum_erase_eq_sub (f : Fin 4 → ℝ) (i : Fin 4) :
    (∑ j ∈ Finset.univ.erase i, f j) = (∑ j, f j) - f i := by
  linarith [Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)]

private theorem outside_mass {p r : Fin 4 → ℝ} {m : JointTable}
    (hm : HasMarginals p r m) (hp : ∑ i, p i = 1) (i : Fin 4) :
    (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, m a b) =
      1 - p i - r i + m i i := by
  calc
    _ = ∑ a ∈ Finset.univ.erase i, (p a - m a i) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [sum_erase_eq_sub, hm.2.1]
    _ = _ := by
      rw [Finset.sum_sub_distrib, sum_erase_eq_sub p i, sum_erase_eq_sub (fun a => m a i) i,
        hp, hm.2.2]
      ring

private theorem trace_lower {p r : Fin 4 → ℝ} {m : JointTable}
    (hm : HasMarginals p r m) (hp : ∑ i, p i = 1) :
    max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => p i + r i - 1)) ≤
      ∑ i, m i i := by
  apply max_le (Finset.sum_nonneg fun i _ => hm.1 i i)
  apply Finset.sup'_le
  intro i _
  have hOutside : 0 ≤ ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, m a b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hm.1 a b
  rw [outside_mass hm hp i] at hOutside
  exact le_trans (by linarith) (Finset.single_le_sum (fun j _ => hm.1 j j) (Finset.mem_univ i))

private theorem continuous_cell (i j : Fin 4) : Continuous (fun m : JointTable => m i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem isCompact_marginals (p r : Fin 4 → ℝ)
    (hpn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    IsCompact {m : JointTable | HasMarginals p r m} := by
  have hNonneg : IsClosed {m : JointTable | ∀ i j, 0 ≤ m i j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_cell i j)
  have hRows : IsClosed {m : JointTable | ∀ i, (∑ j, m i j) = p i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq (continuous_finsetSum _ fun j _ => continuous_cell i j) continuous_const
  have hCols : IsClosed {m : JointTable | ∀ j, (∑ i, m i j) = r j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_cell i j) continuous_const
  have hBox : IsCompact (Set.Icc (0 : JointTable) 1) := isCompact_Icc
  refine hBox.of_isClosed_subset (hNonneg.inter (hRows.inter hCols)) ?_
  intro m hm
  change HasMarginals p r m at hm
  refine ⟨hm.1, fun i j => ?_⟩
  have hmle := Finset.single_le_sum (fun b _ => hm.1 i b) (Finset.mem_univ j)
  have hple := Finset.single_le_sum (fun a _ => hpn a) (Finset.mem_univ i)
  rw [hm.2.1] at hmle
  rw [hp] at hple
  exact hmle.trans hple

private theorem move_decreases_trace {p r : Fin 4 → ℝ} {m : JointTable}
    (hm : HasMarginals p r m) {i a b : Fin 4}
    (ha : a ≠ i) (hb : b ≠ i) (hii : 0 < m i i) (hab : 0 < m a b) :
    ∃ n, HasMarginals p r n ∧ (∑ j, n j j) < ∑ j, m j j := by
  let mass := min (m i i) (m a b)
  have mass_pos : 0 < mass := lt_min hii hab
  have mass_le_diag : mass ≤ m i i := min_le_left _ _
  have mass_le_other : mass ≤ m a b := min_le_right _ _
  let row (x : Fin 4) : ℝ := (if x = i then 1 else 0) - (if x = a then 1 else 0)
  let col (y : Fin 4) : ℝ := (if y = i then 1 else 0) - (if y = b then 1 else 0)
  let n : JointTable := fun x y => m x y - mass * row x * col y
  have hrow : ∑ x, row x = 0 := by simp [row, Finset.sum_sub_distrib]
  have hcol : ∑ y, col y = 0 := by simp [col, Finset.sum_sub_distrib]
  refine ⟨n, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    by_cases hxi : x = i <;> by_cases hxa : x = a <;>
      by_cases hyi : y = i <;> by_cases hyb : y = b <;>
      simp_all [n, row, col, add_nonneg, hm.1, mass_pos.le, sub_nonneg]
  · intro x
    simp only [n, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, mul_zero, sub_zero, hm.2.1]
  · intro y
    calc
      _ = (∑ x, m x y) - (mass * col y) * ∑ x, row x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by dsimp [n]; ring
      _ = r y := by rw [hrow, mul_zero, sub_zero, hm.2.2]
  · apply Finset.sum_lt_sum
    · intro x _
      by_cases hxi : x = i
      · subst x
        simp [n, row, col, Ne.symm ha, Ne.symm hb, mass_pos.le]
      · have hrow_x : row x ≤ 0 := by
          by_cases hx : x = a <;> simp [row, hxi, hx, ha]
        have hcol_x : col x ≤ 0 := by
          by_cases hx : x = b <;> simp [col, hxi, hx, hb]
        exact sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos mass_pos.le hrow_x) hcol_x)
    · refine ⟨i, Finset.mem_univ i, ?_⟩
      simp [n, row, col, Ne.symm ha, Ne.symm hb, mass_pos]

private theorem trace_minimum (p r : Fin 4 → ℝ) (hpn : ∀ i, 0 ≤ p i)
    (hrn : ∀ i, 0 ≤ r i) (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) :
    ∃ m, HasMarginals p r m ∧
      (∑ i, m i i) = max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => p i + r i - 1)) := by
  have hNonempty : {m : JointTable | HasMarginals p r m}.Nonempty := by
    refine ⟨fun i j => p i * r j, fun i j => mul_nonneg (hpn i) (hrn j), ?_, ?_⟩
    · intro i
      simp [← Finset.mul_sum, hr]
    · intro j
      simp [← Finset.sum_mul, hp]
  have hTrace : Continuous (fun m : JointTable => ∑ i, m i i) :=
    continuous_finsetSum _ fun i _ => continuous_cell i i
  obtain ⟨m, hm, hMin⟩ :=
    (isCompact_marginals p r hpn hp).exists_isMinOn hNonempty hTrace.continuousOn
  change HasMarginals p r m at hm
  refine ⟨m, hm, le_antisymm ?_ (trace_lower hm hp)⟩
  by_cases hPositive : ∃ i, 0 < m i i
  · obtain ⟨i, hi⟩ := hPositive
    have hOutside : ∀ a b, a ≠ i → b ≠ i → m a b = 0 := by
      intro a b ha hb
      by_contra hne
      obtain ⟨n, hn, hlt⟩ :=
        move_decreases_trace hm ha hb hi (lt_of_le_of_ne (hm.1 a b) (Ne.symm hne))
      exact (not_lt_of_ge (hMin (show n ∈ {m : JointTable | HasMarginals p r m} from hn))) hlt
    have hMass : (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, m a b) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro b hb
      exact hOutside a b (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb)
    have hOffDiag : (∑ j ∈ Finset.univ.erase i, m j j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact hOutside j j (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    rw [outside_mass hm hp i] at hMass
    have hTraceEq : (∑ j, m j j) = p i + r i - 1 := by
      linarith [sum_erase_eq_sub (fun j => m j j) i]
    rw [hTraceEq]
    exact le_trans (Finset.le_sup' (fun j => p j + r j - 1) (Finset.mem_univ i)) (le_max_right _ _)
  · have hZero : ∀ i, m i i = 0 :=
      fun i => le_antisymm (le_of_not_gt fun h => hPositive ⟨i, h⟩) (hm.1 i i)
    simp [hZero]

private def xorEquiv (k : Fin 4) : Fin 4 ≃ Fin 4 :=
  Function.Involutive.toPerm (fun i => i ^^^ k) (by
    intro i
    fin_cases i <;> fin_cases k <;> decide)

private theorem shift_columns {p r : Fin 4 → ℝ} {m : JointTable}
    (h : HasMarginals p r m) (k : Fin 4) :
    HasMarginals p (fun j => r (j ^^^ k)) (fun i j => m i (j ^^^ k)) := by
  refine ⟨fun i j => h.1 i (j ^^^ k), ?_, fun j => h.2.2 (j ^^^ k)⟩
  intro i
  calc
    (∑ j, m i (j ^^^ k)) = ∑ j, m i j := (xorEquiv k).sum_comp (m i)
    _ = p i := h.2.1 i

private def coordinateBound (P R : StdSimplex ℝ (Fin 4)) (k : Fin 4) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => P.weights i + R.weights (i ^^^ k) - 1))

private theorem minimum_xor_weight (P R : StdSimplex ℝ (Fin 4)) (k : Fin 4) :
    (∀ m, HasMarginals P.weights R.weights m → coordinateBound P R k ≤ xorWeight m k) ∧
      ∃ m, HasMarginals P.weights R.weights m ∧ xorWeight m k = coordinateBound P R k := by
  have hInvolutive (i : Fin 4) : (i ^^^ k) ^^^ k = i := (xorEquiv k).symm_apply_apply i
  have hr : (∑ i, R.weights (i ^^^ k)) = 1 :=
    ((xorEquiv k).sum_comp R.weights).trans (sum_weights R)
  refine ⟨fun m hm => trace_lower (shift_columns hm k) (sum_weights P), ?_⟩
  obtain ⟨n, hn, hTrace⟩ :=
    trace_minimum P.weights (fun i => R.weights (i ^^^ k))
      P.nonneg (fun i => R.nonneg (i ^^^ k)) (sum_weights P) hr
  refine ⟨fun i j => n i (j ^^^ k), ?_, ?_⟩
  · simpa only [hInvolutive] using shift_columns hn k
  · simpa only [xorWeight, coordinateBound, hInvolutive] using hTrace

private theorem xor_cancel_left (i j : Fin 4) : i ^^^ (i ^^^ j) = j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem sum_xor_weights (P R : StdSimplex ℝ (Fin 4)) {m : JointTable}
    (hm : HasMarginals P.weights R.weights m) : ∑ k, xorWeight m k = 1 := by
  unfold xorWeight
  rw [Finset.sum_comm]
  calc
    (∑ i, ∑ k, m i (i ^^^ k)) = ∑ i, P.weights i := by
      apply Finset.sum_congr rfl
      intro i _
      let perm := Function.Involutive.toPerm (fun k => i ^^^ k) (xor_cancel_left i)
      exact (Equiv.sum_comp perm (m i)).trans (hm.2.1 i)
    _ = 1 := sum_weights P

private theorem xor_le_complement (P R : StdSimplex ℝ (Fin 4)) {m : JointTable}
    (hm : HasMarginals P.weights R.weights m) {j k : Fin 4} (hjk : j ≠ k) :
    xorWeight m j ≤ 1 - xorWeight m k := by
  rw [← sum_xor_weights P R hm, ← sum_erase_eq_sub]
  exact Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg fun a _ => hm.1 a (a ^^^ i))
    (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)

private theorem exists_xor_half {p r : Fin 4 → ℝ} {m n : JointTable}
    (hm : HasMarginals p r m) (hn : HasMarginals p r n) (k : Fin 4)
    (hmk : 1/2 < xorWeight m k) (hnk : xorWeight n k ≤ 1/2) :
    ∃ b, HasMarginals p r b ∧ xorWeight b k = 1/2 := by
  have hdiff : 0 < xorWeight m k - xorWeight n k := by linarith
  let t := (xorWeight m k - 1/2) / (xorWeight m k - xorWeight n k)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hdiff.le
  have ht1 : t ≤ 1 := (div_le_one₀ hdiff).mpr (by linarith)
  let b : JointTable := fun i j => (1 - t) * m i j + t * n i j
  have hcombine (f g : Fin 4 → ℝ) :
      (∑ i, ((1 - t) * f i + t * g i)) = (1 - t) * ∑ i, f i + t * ∑ i, g i := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine ⟨b, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    exact add_nonneg (mul_nonneg (by linarith) (hm.1 i j)) (mul_nonneg ht0 (hn.1 i j))
  · intro i
    dsimp only [b]
    rw [hcombine, hm.2.1, hn.2.1]
    ring
  · intro j
    dsimp only [b]
    rw [hcombine, hm.2.2, hn.2.2]
    ring
  · have ht : t * (xorWeight m k - xorWeight n k) = xorWeight m k - 1/2 :=
      div_mul_cancel₀ _ hdiff.ne'
    have hWeight : xorWeight b k = (1 - t) * xorWeight m k + t * xorWeight n k :=
      hcombine (fun i => m i (i ^^^ k)) (fun i => n i (i ^^^ k))
    rw [hWeight]
    linear_combination -ht

/-- The minimum Bell-diagonal negativity over all couplings of two prescribed Pauli laws. -/
theorem minimum_bell_weight_negativity (P R : StdSimplex ℝ (Fin 4)) :
    let negativity (m : JointTable) :=
      max 0 (Finset.univ.sup' Finset.univ_nonempty (xorWeight m) - 1/2)
    let optimum := max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => P.weights i) +
      Finset.univ.sup' Finset.univ_nonempty (fun j => R.weights j) - 3/2)
    (∀ m, HasMarginals P.weights R.weights m → optimum ≤ negativity m) ∧
      ∃ m, HasMarginals P.weights R.weights m ∧ negativity m = optimum := by
  let largestP := Finset.univ.sup' Finset.univ_nonempty (fun i => P.weights i)
  let largestR := Finset.univ.sup' Finset.univ_nonempty (fun j => R.weights j)
  let negativity (m : JointTable) :=
    max 0 (Finset.univ.sup' Finset.univ_nonempty (xorWeight m) - 1/2)
  let forcedWeight := largestP + largestR - 1
  let optimum := max 0 (largestP + largestR - 3/2)
  change (∀ m, HasMarginals P.weights R.weights m → optimum ≤ negativity m) ∧
    ∃ m, HasMarginals P.weights R.weights m ∧ negativity m = optimum
  obtain ⟨i, hiMem, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => P.weights i)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => R.weights j)
  let kMax := i ^^^ j
  have all_coordinates (k : Fin 4) : coordinateBound P R k ≤ max 0 forcedWeight := by
    unfold coordinateBound
    apply max_le_max_left
    apply Finset.sup'_le
    intro a ha
    have hP : P.weights a ≤ largestP := Finset.le_sup' _ ha
    have hR : R.weights (a ^^^ k) ≤ largestR := Finset.le_sup' _ (Finset.mem_univ _)
    dsimp [forcedWeight]
    linarith
  have max_coordinate : coordinateBound P R kMax = max 0 forcedWeight := by
    apply le_antisymm (all_coordinates kMax)
    unfold coordinateBound
    apply max_le_max_left
    have hEntry : P.weights i + R.weights (i ^^^ kMax) - 1 = forcedWeight := by
      dsimp only [forcedWeight, kMax]
      rw [xor_cancel_left]
      exact congrArg₂ (fun a b : ℝ => a + b - 1) hi.symm hj.symm
    rw [← hEntry]
    exact Finset.le_sup' (fun a => P.weights a + R.weights (a ^^^ kMax) - 1) hiMem
  refine ⟨?_, ?_⟩
  · intro m hm
    have hFloor := (minimum_xor_weight P R kMax).1 m hm
    rw [max_coordinate] at hFloor
    have hDom : xorWeight m kMax ≤ Finset.univ.sup' Finset.univ_nonempty (xorWeight m) :=
      Finset.le_sup' _ (Finset.mem_univ kMax)
    dsimp only [optimum, negativity]
    apply max_le_max_left
    have hForced := (le_max_right 0 forcedWeight).trans (hFloor.trans hDom)
    dsimp only [forcedWeight] at hForced
    linarith
  · by_cases hPositive : 1/2 ≤ forcedWeight
    · obtain ⟨m, hm, hk⟩ := (minimum_xor_weight P R kMax).2
      rw [max_coordinate, max_eq_right (by linarith : 0 ≤ forcedWeight)] at hk
      have hDom (k : Fin 4) : xorWeight m k ≤ forcedWeight := by
        by_cases heq : k = kMax
        · rw [heq, hk]
        · have hComplement := xor_le_complement P R hm heq
          rw [hk] at hComplement
          linarith
      have hMax : Finset.univ.sup' Finset.univ_nonempty (xorWeight m) = forcedWeight := by
        apply le_antisymm (Finset.sup'_le _ _ fun k _ => hDom k)
        rw [← hk]
        exact Finset.le_sup' _ (Finset.mem_univ kMax)
      refine ⟨m, hm, ?_⟩
      dsimp only [negativity, optimum]
      rw [hMax]
      congr 1
      dsimp only [forcedWeight]
      ring
    · have hOpt : optimum = 0 := by
        apply max_eq_left
        dsimp only [forcedWeight] at hPositive
        linarith
      have attained (m : JointTable) (hm : HasMarginals P.weights R.weights m)
          (hHalf : ∀ k, xorWeight m k ≤ 1/2) :
          ∃ m, HasMarginals P.weights R.weights m ∧ negativity m = optimum := by
        refine ⟨m, hm, ?_⟩
        rw [hOpt]
        apply max_eq_left
        exact sub_nonpos.mpr (Finset.sup'_le _ _ fun k _ => hHalf k)
      let m : JointTable := fun a b => P.weights a * R.weights b
      have hm : HasMarginals P.weights R.weights m := hasMarginals_product P R
      by_cases hHalf : ∀ k, xorWeight m k ≤ 1/2
      · exact attained m hm hHalf
      · push Not at hHalf
        obtain ⟨k, hk⟩ := hHalf
        obtain ⟨n, hn, hMin⟩ := (minimum_xor_weight P R k).2
        have hnHalf : xorWeight n k ≤ (1/2 : ℝ) := by
          rw [hMin]
          exact (all_coordinates k).trans (max_le (by norm_num) (le_of_not_ge hPositive))
        obtain ⟨b, hb, hbHalf⟩ := exists_xor_half hm hn k hk hnHalf
        apply attained b hb
        intro a
        by_cases ha : a = k
        · rw [ha, hbHalf]
        · have hComplement := xor_le_complement P R hb ha
          linarith

end

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
