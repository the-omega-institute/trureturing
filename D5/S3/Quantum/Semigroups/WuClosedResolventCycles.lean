/- GID: D5/S3/Quantum/Semigroups/WuClosedResolventCycles
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuClosedResolventCycles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted closed-cycle expansions and high-contour bounds for physical resolvent insertion words. -/

import D5.S3.Quantum.Semigroups.WuUniformGibbsWeightedCubic
import D5.S3.Quantum.Semigroups.WuWeightedCubicForms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Data.Finset.Prod

/-!
# Closed resolvent words for the uniform Gibbs estimate

In the exponent-three specialization of equation (3.54) in Jinsong Wu's
Remark 3.15, take one cold signed CAR mode and a tracial spectator.
The high-contour estimate in §3b of the uniform Gibbs neighborhood proof uses
the sandwich power from every cold occupation visited by an ordered resolvent
word. See <https://arxiv.org/html/2610.33686v1#S3.E54>.

For lengths at least three, the two marked perturbations may occur at any
distinct positions. The ordered-pair sum and normalized high-log circle
integral have bounds at each length and an explicit geometric majorant for
absolute summation.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace D5.S3.Quantum.Semigroups.WuClosedResolventCycles

open WuCubicOperatorBridge (Mat)
open WuRepeatedMiddleCubic (alpha)
open WuUniformGibbsWeightedCubic (Q Block blocks block M relativeRoot edgeWeight lowVisit
  weightedSq weightedSq_nonneg two_marked_block_product norm_block_le scaleEntry)
open private block_M norm_entry_le trace_blocks from
  D5.S3.Quantum.Semigroups.WuWeightedCubicForms

/-- The number of low vertices, with one contribution per cycle position. -/
def lowCount {n : ℕ} (c : Fin n → Q) : ℕ := ∑ k, lowVisit (c k)

private theorem rotate_twice_ne_self {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    finRotate n (finRotate n a) ≠ a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro h
  have hshift : a + ((1 : Fin (m + 3)) + 1) = a := by
    simpa only [finRotate_apply, add_assoc] using h
  have hzero : (1 : Fin (m + 3)) + 1 = 0 :=
    add_left_cancel (hshift.trans (add_zero a).symm)
  have hval : 1 + 1 = (0 : ℕ) := by
    simpa only [Fin.val_add, Fin.val_one, Fin.val_zero,
      Nat.mod_eq_of_lt (show (1 : ℕ) + 1 < m + 3 by omega)] using congrArg Fin.val hzero
  omega

private theorem rotate_ne_self {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    finRotate n a ≠ a := by
  intro h
  exact rotate_twice_ne_self hn a ((congrArg (finRotate n) h).trans h)

private theorem edgeWeight_le_one_of_not_both_low (i j : Q)
    (h : ¬ (i = 0 ∧ j = 0)) : edgeWeight i j ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [edgeWeight] at *

private theorem low_endpoint_of_edgeWeight_pos (i j : Q) :
    0 < edgeWeight i j → i = 0 ∨ j = 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Two distinct marked edges on a cycle of length at least three use at most
twice the total low-vertex count, measured in the canonical twice-weights. -/
theorem two_marked_cycle_weights_le {n : ℕ} (hn : 3 ≤ n) (c : Fin n → Q)
    {a b : Fin n} (hab : a ≠ b) :
    edgeWeight (c a) (c (finRotate n a)) + edgeWeight (c b) (c (finRotate n b)) ≤
      2 * lowCount c := by
  let lows : Finset (Fin n) := Finset.univ.filter (fun k => c k = 0)
  have hcard : lows.card = lowCount c := by
    simp only [lows, Finset.card_filter, lowCount, lowVisit]
  have memLow (k : Fin n) (hk : c k = 0) : k ∈ lows := by
    simp [lows, hk]
  have twoLow (k l : Fin n) (hkl : k ≠ l) (hk : c k = 0) (hl : c l = 0) :
      2 ≤ lowCount c := by
    rw [← hcard]
    exact (Finset.one_lt_card.mpr ⟨k, memLow k hk, l, memLow l hl, hkl⟩)
  have threeLow (k l m : Fin n) (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
      (hk : c k = 0) (hl : c l = 0) (hm : c m = 0) : 3 ≤ lowCount c := by
    have hsub : ({k, l, m} : Finset (Fin n)) ⊆ lows := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact memLow _ hk
      · exact memLow _ hl
      · exact memLow _ hm
    rw [← hcard]
    simpa [hkl, hkm, hlm] using Finset.card_le_card hsub
  have oneLowOfWeight (k : Fin n) (hk : 0 < edgeWeight (c k) (c (finRotate n k))) :
      1 ≤ lowCount c := by
    rw [← hcard]
    rcases low_endpoint_of_edgeWeight_pos _ _ hk with h | h
    · exact Finset.one_le_card.mpr ⟨k, memLow _ h⟩
    · exact Finset.one_le_card.mpr ⟨finRotate n k, memLow _ h⟩
  by_cases ha : c a = 0 ∧ c (finRotate n a) = 0
  · have hwa : edgeWeight (c a) (c (finRotate n a)) = 3 := by
      simp only [ha.1, ha.2, edgeWeight, eq_self, ite_true]
    by_cases hb : c b = 0 ∧ c (finRotate n b) = 0
    · have hwb : edgeWeight (c b) (c (finRotate n b)) = 3 := by
        simp only [hb.1, hb.2, edgeWeight, eq_self, ite_true]
      have hthree : 3 ≤ lowCount c := by
        by_cases hnext : finRotate n a = b
        · have hprev : finRotate n b ≠ a := by
            rw [← hnext]
            exact rotate_twice_ne_self hn a
          exact threeLow a b (finRotate n b) hab hprev.symm (rotate_ne_self hn b).symm
            ha.1 hb.1 hb.2
        · exact threeLow a b (finRotate n a) hab (rotate_ne_self hn a).symm (fun h => hnext h.symm)
            ha.1 hb.1 ha.2
      omega
    · have hwb := edgeWeight_le_one_of_not_both_low _ _ hb
      have htwo := twoLow (finRotate n a) a (rotate_ne_self hn a) ha.2 ha.1
      omega
  · have hwa := edgeWeight_le_one_of_not_both_low _ _ ha
    by_cases hb : c b = 0 ∧ c (finRotate n b) = 0
    · have hwb : edgeWeight (c b) (c (finRotate n b)) = 3 := by
        simp only [hb.1, hb.2, edgeWeight, eq_self, ite_true]
      have htwo := twoLow (finRotate n b) b (rotate_ne_self hn b) hb.2 hb.1
      omega
    · have hwb := edgeWeight_le_one_of_not_both_low _ _ hb
      by_cases hapos : 0 < edgeWeight (c a) (c (finRotate n a))
      · have hone := oneLowOfWeight a hapos
        omega
      · by_cases hbpos : 0 < edgeWeight (c b) (c (finRotate n b))
        · have hone := oneLowOfWeight b hbpos
          omega
        · omega

/-- The unmarked positions retain their individual physical operator norms. -/
theorem weighted_cycle_block_product_le {n : ℕ} (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (c : Fin n → Q)
    (A : Fin n → Mat) (Y : Mat) {a b : Fin n} (hab : a ≠ b)
    (ha : A a = Y) (hb : A b = Y) :
    t ^ lowCount c * (∏ k, ‖block (A k) (c k) (c (finRotate n k))‖) ≤
      weightedSq t Y * (∏ k ∈ (Finset.univ.erase a).erase b, ‖A k‖) := by
  let f (k : Fin n) : ℝ := ‖block (A k) (c k) (c (finRotate n k))‖
  have hb_mem : b ∈ (Finset.univ : Finset (Fin n)).erase a := by
    simp [hab.symm]
  have hsplit : (∏ k, f k) =
      f a * (f b * ∏ k ∈ (Finset.univ.erase a).erase b, f k) := by
    calc
      _ = f a * ∏ k ∈ Finset.univ.erase a, f k :=
        (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)).symm
      _ = _ := congrArg (fun x => f a * x)
        (Finset.mul_prod_erase (Finset.univ.erase a) f hb_mem).symm
  have hmarked : t ^ lowCount c * (f a * f b) ≤ weightedSq t Y := by
    have h := two_marked_block_product ht ht1 Y Y (c a) (c (finRotate n a))
      (c b) (c (finRotate n b)) (two_marked_cycle_weights_le hn c hab)
    rw [pow_mul, Real.sq_sqrt ht, ← pow_two (Real.sqrt (weightedSq t Y)),
      Real.sq_sqrt (weightedSq_nonneg ht Y)] at h
    simpa only [f, ha, hb] using h
  change t ^ lowCount c * (∏ k, f k) ≤ _
  rw [hsplit]
  calc
    _ = (t ^ lowCount c * (f a * f b)) * ∏ k ∈ (Finset.univ.erase a).erase b, f k := by
      simp only [mul_assoc]
    _ ≤ weightedSq t Y * ∏ k ∈ (Finset.univ.erase a).erase b, f k :=
      mul_le_mul_of_nonneg_right hmarked (Finset.prod_nonneg fun k _ => norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
        (fun k _ => norm_block_le _ _ _)) (weightedSq_nonneg ht Y)

/-- Ordered product of physical spectator blocks along a closed cycle. -/
def cycleBlocks {n : ℕ} (A : Fin n → Mat) (c : Fin n → Q) : Block :=
  (List.ofFn fun k => block (A k) (c k) (c (finRotate n k))).prod

private theorem norm_trace_block_le (B : Block) : ‖B.trace‖ ≤ 2 * ‖B‖ := by
  calc
    _ ≤ ‖B 0 0‖ + ‖B 1 1‖ := by rw [Matrix.trace_fin_two]; exact norm_add_le _ _
    _ ≤ ‖B‖ + ‖B‖ := add_le_add (norm_entry_le B 0 0) (norm_entry_le B 1 1)
    _ = _ := by rw [two_mul]

/-- A single closed block trace with the sandwich power included. -/
theorem weighted_cycle_trace_le {n : ℕ} (hn : 3 ≤ n)
    {t δ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (c : Fin n → Q) (A : Fin n → Mat) (Y : Mat) {a b : Fin n} (hab : a ≠ b)
    (ha : A a = Y) (hb : A b = Y) (hA : ∀ k, k ≠ a → k ≠ b → ‖A k‖ ≤ δ) :
    t ^ lowCount c * ‖(cycleBlocks A c).trace‖ ≤
      2 * δ ^ (n - 2) * weightedSq t Y := by
  have hprod : ‖cycleBlocks A c‖ ≤ ∏ k, ‖block (A k) (c k) (c (finRotate n k))‖ := by
    change ‖(List.ofFn fun k => block (A k) (c k) (c (finRotate n k))).prod‖ ≤ _
    exact (List.norm_prod_le _).trans_eq (by rw [← List.ofFn_comp', List.prod_ofFn])
  have hleft := weighted_cycle_block_product_le hn ht ht1 c A Y hab ha hb
  have hcard : ((Finset.univ.erase a).erase b).card = n - 2 := by
    have hb_mem : b ∈ (Finset.univ : Finset (Fin n)).erase a := by simp [hab.symm]
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin] <;> omega
  have hright : (∏ k ∈ (Finset.univ.erase a).erase b, ‖A k‖) ≤ δ ^ (n - 2) := by
    calc
      _ ≤ ∏ _k ∈ (Finset.univ.erase a).erase b, δ := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        exact hA k hk.2 hk.1
      _ = _ := by rw [Finset.prod_const, hcard]
  calc
    _ ≤ t ^ lowCount c * (2 * ‖cycleBlocks A c‖) :=
      mul_le_mul_of_nonneg_left (norm_trace_block_le _) (pow_nonneg ht _)
    _ = 2 * (t ^ lowCount c * ‖cycleBlocks A c‖) := by ring
    _ ≤ 2 * (t ^ lowCount c * ∏ k, ‖block (A k) (c k) (c (finRotate n k))‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (pow_nonneg ht _)) (by norm_num)
    _ ≤ 2 * (weightedSq t Y * ∏ k ∈ (Finset.univ.erase a).erase b, ‖A k‖) :=
      mul_le_mul_of_nonneg_left hleft (by norm_num)
    _ ≤ 2 * (weightedSq t Y * δ ^ (n - 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hright (weightedSq_nonneg ht Y))
        (by norm_num)
    _ = _ := by ring

/-- A physical diagonal matrix that acts by a scalar on each cold block. -/
def coldScalar (r : Q → ℂ) : Mat := Matrix.diagonal (fun o => r o.2)

private theorem blocks_coldScalar (r : Q → ℂ) :
    blocks (coldScalar r) = Matrix.diagonal (fun i => r i • (1 : Block)) := by
  ext i j p q
  change coldScalar r (p, i) (q, j) =
    (Matrix.diagonal (fun k => r k • (1 : Block)) i j) p q
  by_cases hij : i = j <;> by_cases hpq : p = q <;>
    simp [coldScalar, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Prod.mk.injEq, hij, hpq]

/-- The two scalar entries of the unperturbed resolvent of the relative Gibbs matrix. -/
def resolventScalars (t : ℝ) (z : ℂ) (i : Q) : ℂ :=
  (z - (if i = 0 then (t : ℂ) else 1))⁻¹

/-- Off the two unperturbed eigenvalues, the cold scalar matrix is the actual
resolvent at the expansion point. -/
theorem coldScalar_resolventScalars {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hzt : z ≠ (t : ℂ)) (hz1 : z ≠ 1) :
    coldScalar (resolventScalars t z) = (z • (1 : Mat) - M t 1)⁻¹ := by
  have hbase : M t (1 : Mat) = coldScalar (fun i => if i = 0 then (t : ℂ) else 1) := by
    rw [M, mul_one, relativeRoot, Matrix.diagonal_mul_diagonal]
    unfold coldScalar
    apply congrArg Matrix.diagonal
    funext o
    by_cases ho : o.2 = 0
    · simp only [scaleEntry, ho, ite_true]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
    · simp [scaleEntry, ho]
  have hshift : z • (1 : Mat) - M t 1 =
      coldScalar (fun i => z - (if i = 0 then (t : ℂ) else 1)) := by
    rw [hbase]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [coldScalar, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [coldScalar, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, hij]
  symm
  apply Matrix.inv_eq_right_inv
  simp only [hshift, coldScalar, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext o
  by_cases ho : o.2 = 0
  · simp [resolventScalars, ho, mul_inv_cancel₀ (sub_ne_zero.mpr hzt)]
  · simp [resolventScalars, ho, mul_inv_cancel₀ (sub_ne_zero.mpr hz1)]

/-- The finite word R₀ M(A₀) R₀ ⋯ M(Aₙ₋₁) R₀ in the physical coordinates. -/
def resolventWord {n : ℕ} (t : ℝ) (r : Q → ℂ) (A : Fin n → Mat) : Mat :=
  coldScalar r * (List.ofFn fun k => M t (A k) * coldScalar r).prod

private theorem blocks_mul_coldScalar (t : ℝ) (r : Q → ℂ) (X : Mat) (i j : Q) :
    blocks (M t X * coldScalar r) i j =
      ((↑(scaleEntry t i * scaleEntry t j) : ℂ) * r j) • block X i j := by
  rw [map_mul, blocks_coldScalar, Matrix.mul_diagonal, block_M,
    Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]

-- The ordered-entry expansion follows the tuple induction in
-- D5.S3.Combinatorics.CyclicBoolean.CyclicSignTrace.Trace.
set_option backward.isDefEq.respectTransparency false in
private theorem ordered_block_entry {n : ℕ} (B : Fin (n + 1) → Matrix Q Q Block) (i j : Q) :
    (List.ofFn B).prod i j =
      ∑ p : Fin n → Q, (List.ofFn fun k =>
        B k (Fin.cons (α := fun _ => Q) i p k) (Fin.snoc (α := fun _ => Q) p j k)).prod := by
  classical
  induction n generalizing i j with
  | zero => simp [List.ofFn_succ, Fin.snoc_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    trans ∑ x : Q × (Fin n → Q),
      B 0 i x.1 * (List.ofFn fun k =>
        B k.succ (Fin.cons (α := fun _ => Q) x.1 x.2 k)
          (Fin.snoc (α := fun _ => Q) x.2 j k)).prod
    · exact (Fintype.sum_prod_type (fun x : Q × (Fin n → Q) =>
        B 0 i x.1 * (List.ofFn fun k =>
          B k.succ (Fin.cons (α := fun _ => Q) x.1 x.2 k)
            (Fin.snoc (α := fun _ => Q) x.2 j k)).prod)).symm
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Q))]
    apply Finset.sum_congr rfl
    intro x _
    change B 0 i x.1 * (List.ofFn fun k =>
      B k.succ (Fin.cons (α := fun _ => Q) x.1 x.2 k)
        (Fin.snoc (α := fun _ => Q) x.2 j k)).prod =
      (List.ofFn fun k => B k
        (Fin.cons (α := fun _ => Q) i (Fin.cons x.1 x.2) k)
        (Fin.snoc (α := fun _ => Q) (Fin.cons x.1 x.2) j k)).prod
    rw [← Fin.cons_snoc_eq_snoc_cons]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]

set_option backward.isDefEq.respectTransparency false in
private theorem ordered_block_trace {n : ℕ} (r : Q → ℂ)
    (B : Fin (n + 1) → Matrix Q Q Block) :
    (∑ i : Q, r i * ((List.ofFn B).prod i i).trace) =
      ∑ c : Fin (n + 1) → Q, r (c 0) *
        (List.ofFn fun k => B k (c k) (c (finRotate (n + 1) k))).prod.trace := by
  classical
  simp_rw [ordered_block_entry, Matrix.trace_sum, Finset.mul_sum]
  let f (x : Q × (Fin n → Q)) : ℂ := r x.1 *
    (List.ofFn fun k => B k (Fin.cons (α := fun _ => Q) x.1 x.2 k)
      (Fin.snoc (α := fun _ => Q) x.2 x.1 k)).prod.trace
  change (∑ i : Q, ∑ p : Fin n → Q, f (i, p)) = _
  calc
    _ = ∑ x, f x := (Fintype.sum_prod_type f).symm
    _ = _ := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Q))]
      apply Finset.sum_congr rfl
      rintro ⟨i, p⟩ _
      change r i * (List.ofFn fun k =>
        B k (Fin.cons (α := fun _ => Q) i p k) (Fin.snoc (α := fun _ => Q) p i k)).prod.trace =
        r (Fin.cons (α := fun _ => Q) i p 0) *
          (List.ofFn fun k => B k (Fin.cons (α := fun _ => Q) i p k)
          (Fin.cons (α := fun _ => Q) i p (finRotate (n + 1) k))).prod.trace
      simp only [Fin.cons_zero, Fin.snoc_eq_cons_rotate]

private theorem ordered_product_smul {n : ℕ} (s : Fin n → ℂ) (B : Fin n → Block) :
    (List.ofFn fun k => s k • B k).prod = (∏ k, s k) • (List.ofFn B).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    rw [ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem cycle_sandwich_scalar {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (c : Fin n → Q) :
    (∏ k, scaleEntry t (c k) * scaleEntry t (c (finRotate n k))) = t ^ lowCount c := by
  have hscale (i : Q) : scaleEntry t i = Real.sqrt t ^ lowVisit i := by
    by_cases hi : i = 0 <;> simp [scaleEntry, lowVisit, hi]
  rw [Finset.prod_mul_distrib, Equiv.prod_comp (finRotate n) (fun k => scaleEntry t (c k))]
  simp_rw [hscale]
  simp only [Finset.prod_pow_eq_pow_sum, lowCount]
  rw [← mul_pow, Real.mul_self_sqrt ht]

/-- The initial cold vertex contributes the extra resolvent in addition to
the one resolvent per insertion. -/
def resolventCycleTerm {n : ℕ} (t : ℝ) (r : Q → ℂ) (A : Fin (n + 1) → Mat)
    (c : Fin (n + 1) → Q) : ℂ :=
  (r (c 0) * ∏ k, r (c k)) * (↑(t ^ lowCount c : ℝ) : ℂ) * (cycleBlocks A c).trace

/-- Exact cold-block trace expansion of the finite physical resolvent word. -/
theorem trace_resolventWord_eq_sum {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (r : Q → ℂ) (A : Fin (n + 1) → Mat) :
    (resolventWord t r A).trace = ∑ c, resolventCycleTerm t r A c := by
  let B (k : Fin (n + 1)) : Matrix Q Q Block := blocks (M t (A k) * coldScalar r)
  have hprod : blocks (List.ofFn fun k => M t (A k) * coldScalar r).prod =
      (List.ofFn B).prod := by
    simpa only [← List.ofFn_comp', B] using
      (map_list_prod blocks (List.ofFn fun k : Fin (n + 1) => M t (A k) * coldScalar r))
  rw [resolventWord, trace_blocks, map_mul, blocks_coldScalar, hprod]
  simp only [Matrix.diagonal_mul, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [ordered_block_trace]
  apply Finset.sum_congr rfl
  intro c _
  have hscale : (∏ k, (↑(scaleEntry t (c k) *
      scaleEntry t (c (finRotate (n + 1) k))) : ℂ)) = (↑(t ^ lowCount c : ℝ) : ℂ) := by
    rw [← cycle_sandwich_scalar ht c]
    exact (map_prod Complex.ofRealHom
      (fun k => scaleEntry t (c k) * scaleEntry t (c (finRotate (n + 1) k)))
      Finset.univ).symm
  simp only [resolventCycleTerm, B, blocks_mul_coldScalar, ordered_product_smul,
    Matrix.trace_smul, smul_eq_mul, cycleBlocks]
  rw [Finset.prod_mul_distrib, hscale, Equiv.prod_comp (finRotate (n + 1)) (fun k => r (c k))]
  ring

/-- For a fixed ordered placement of the two Y factors, all closed cycles
of the finite resolvent word satisfy the weighted Hilbert–Schmidt estimate. -/
theorem norm_trace_resolventWord_le {n : ℕ} (hn : 3 ≤ n + 1)
    {t δ ρ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hρ : 0 ≤ ρ)
    (r : Q → ℂ) (hr : ∀ i, ‖r i‖ ≤ ρ)
    (A : Fin (n + 1) → Mat) (Y : Mat) {a b : Fin (n + 1)} (hab : a ≠ b)
    (ha : A a = Y) (hb : A b = Y) (hA : ∀ k, k ≠ a → k ≠ b → ‖A k‖ ≤ δ) :
    ‖(resolventWord t r A).trace‖ ≤
      2 * (2 : ℝ) ^ (n + 1) * ρ ^ (n + 2) * δ ^ (n + 1 - 2) * weightedSq t Y := by
  rw [trace_resolventWord_eq_sum ht]
  refine (norm_sum_le _ _).trans ?_
  have hterm (c : Fin (n + 1) → Q) :
      ‖resolventCycleTerm t r A c‖ ≤
        ρ ^ (n + 2) * (2 * δ ^ (n + 1 - 2) * weightedSq t Y) := by
    have hprod : ‖∏ k, r (c k)‖ ≤ ρ ^ (n + 1) := by
      simp only [norm_prod]
      calc
        _ ≤ ∏ _k : Fin (n + 1), ρ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hr (c k))
        _ = _ := Fin.prod_const _ _
    have hcoef : ‖r (c 0)‖ * ‖∏ k, r (c k)‖ ≤ ρ ^ (n + 2) := by
      rw [pow_succ ρ (n + 1), mul_comm (ρ ^ (n + 1)) ρ]
      exact mul_le_mul (hr _) hprod (norm_nonneg _) hρ
    have hcycle := weighted_cycle_trace_le hn ht ht1 c A Y hab ha hb hA
    have hscale : ‖(↑(t ^ lowCount c : ℝ) : ℂ)‖ = t ^ lowCount c := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht _)]
    simp only [resolventCycleTerm, norm_mul, hscale]
    rw [mul_assoc]
    exact mul_le_mul hcoef hcycle (mul_nonneg (pow_nonneg ht _) (norm_nonneg _))
      (pow_nonneg hρ _)
  calc
    _ ≤ ∑ _c : Fin (n + 1) → Q, ρ ^ (n + 2) * (2 * δ ^ (n + 1 - 2) * weightedSq t Y) :=
      Finset.sum_le_sum fun c _ => hterm c
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

private theorem highContour_geometry {t : ℝ} (ht32 : t ≤ 1 / 32)
    {z : ℂ} (hz : ‖z - 1‖ = 1 / 2) :
    (1 / 3 : ℝ) ≤ ‖z - (t : ℂ)‖ ∧ z ≠ (t : ℂ) ∧ z ≠ 1 := by
  have hdist : 1 - t ≤ ‖z - (t : ℂ)‖ + ‖z - 1‖ := by
    have hreal : ‖(1 : ℂ) - (t : ℂ)‖ = 1 - t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    calc
      _ = ‖(z - (t : ℂ)) - (z - 1)‖ := by
        rw [← hreal, show (z - (t : ℂ)) - (z - 1) = 1 - (t : ℂ) by ring]
      _ ≤ _ := norm_sub_le _ _
  have hlo : (1 / 3 : ℝ) ≤ ‖z - (t : ℂ)‖ := by linarith
  have hzt : z ≠ (t : ℂ) := by
    intro h
    rw [h, sub_self, norm_zero] at hlo
    norm_num at hlo
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hz
    norm_num at hz
  exact ⟨hlo, hzt, hz1⟩

/-- The bound on the high contour in §3b for one ordered placement of the
two insertions. A word with `n + 1` insertions has `n + 2` resolvents. -/
theorem norm_trace_high_resolventWord_le {n : ℕ} (hn : 3 ≤ n + 1)
    {t δ : ℝ} (ht : 0 ≤ t) (ht32 : t ≤ 1 / 32) {z : ℂ}
    (hz : ‖z - 1‖ = 1 / 2)
    (A : Fin (n + 1) → Mat) (Y : Mat) {a b : Fin (n + 1)} (hab : a ≠ b)
    (ha : A a = Y) (hb : A b = Y) (hA : ∀ k, k ≠ a → k ≠ b → ‖A k‖ ≤ δ) :
    let R₀ := (z • (1 : Mat) - M t 1)⁻¹
    ‖(R₀ * (List.ofFn fun k => M t (A k) * R₀).prod).trace‖ ≤
      (6 : ℝ) ^ (n + 2) * δ ^ (n + 1 - 2) * weightedSq t Y := by
  obtain ⟨hlo, hzt, hz1⟩ := highContour_geometry ht32 hz
  have hr (i : Q) : ‖resolventScalars t z i‖ ≤ 3 := by
    rw [resolventScalars, norm_inv]
    by_cases hi : i = 0
    · rw [if_pos hi, ← one_div]
      apply (div_le_iff₀ (by linarith : 0 < ‖z - (t : ℂ)‖)).2
      linarith
    · rw [if_neg hi, hz]
      norm_num
  have hw := norm_trace_resolventWord_le hn ht (by linarith) (by norm_num)
    (resolventScalars t z) hr A Y hab ha hb hA
  rw [resolventWord, coldScalar_resolventScalars ht hzt hz1] at hw
  calc
    _ ≤ 2 * (2 : ℝ) ^ (n + 1) * 3 ^ (n + 2) * δ ^ (n + 1 - 2) * weightedSq t Y := hw
    _ = _ := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow, pow_succ (2 : ℝ) (n + 1)]
      ring

/-- The ordered choices of two different insertion positions. Both orders
are counted, as required for the second directional derivative. -/
def orderedMarks (m : ℕ) : Finset (Fin m × Fin m) :=
  (Finset.univ : Finset (Fin m)).offDiag

theorem card_orderedMarks_succ (n : ℕ) :
    (orderedMarks (n + 1)).card = (n + 1) * n := by
  rw [orderedMarks, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Nat.mul_succ (n + 1) n, Nat.add_sub_cancel]

/-- Sum of the actual physical resolvent traces over the ordered marks.
Each ordered pair is allowed its own family of unmarked matrices. -/
def highOrderedTrace {m : ℕ} (t : ℝ) (z : ℂ)
    (A : (Fin m × Fin m) → Fin m → Mat) : ℂ :=
  let R₀ := (z • (1 : Mat) - M t 1)⁻¹
  ∑ p ∈ orderedMarks m, (R₀ * (List.ofFn fun k => M t (A p k) * R₀).prod).trace

/-- All ordered substitutions at a fixed length, uniformly in the point of
the high contour and in all of the unmarked matrices. -/
theorem norm_highOrderedTrace_le {n : ℕ} (hn : 3 ≤ n + 1)
    {t δ : ℝ} (ht : 0 ≤ t) (ht32 : t ≤ 1 / 32) {z : ℂ}
    (hz : ‖z - 1‖ = 1 / 2)
    (A : (Fin (n + 1) × Fin (n + 1)) → Fin (n + 1) → Mat) (Y : Mat)
    (hA : ∀ p ∈ orderedMarks (n + 1),
      A p p.1 = Y ∧ A p p.2 = Y ∧
        ∀ k, k ≠ p.1 → k ≠ p.2 → ‖A p k‖ ≤ δ) :
    ‖highOrderedTrace t z A‖ ≤
      ((n + 1 : ℕ) : ℝ) * (n : ℝ) * 6 ^ (n + 2) *
        δ ^ (n + 1 - 2) * weightedSq t Y := by
  let R₀ := (z • (1 : Mat) - M t 1)⁻¹
  let B : ℝ := 6 ^ (n + 2) * δ ^ (n + 1 - 2) * weightedSq t Y
  change ‖∑ p ∈ orderedMarks (n + 1),
    (R₀ * (List.ofFn fun k => M t (A p k) * R₀).prod).trace‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ orderedMarks (n + 1), B := by
      apply Finset.sum_le_sum
      intro p hp
      have hab : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      exact norm_trace_high_resolventWord_le hn ht ht32 hz (A p) Y hab
        (hA p hp).1 (hA p hp).2.1 (hA p hp).2.2
    _ = _ := by
      rw [Finset.sum_const, card_orderedMarks_succ, nsmul_eq_mul, Nat.cast_mul]
      dsimp [B]
      ring

private theorem continuousOn_resolventScalars {t : ℝ} (ht32 : t ≤ 1 / 32)
    (i : Q) :
    ContinuousOn (fun z => resolventScalars t z i) (Metric.sphere (1 : ℂ) (1 / 2)) := by
  change ContinuousOn (fun z : ℂ => (z - (if i = 0 then (t : ℂ) else 1))⁻¹) _
  apply (continuous_id.sub continuous_const).continuousOn.inv₀
  intro z hz
  have hz' : ‖z - 1‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  obtain ⟨_, hzt, hz1⟩ := highContour_geometry ht32 hz'
  by_cases hi : i = 0
  · simpa [hi] using sub_ne_zero.mpr hzt
  · simpa [hi] using sub_ne_zero.mpr hz1

private theorem continuousOn_resolventCycleTerm {n : ℕ} {t : ℝ} (ht32 : t ≤ 1 / 32)
    (A : Fin (n + 1) → Mat) (c : Fin (n + 1) → Q) :
    ContinuousOn (fun z => resolventCycleTerm t (resolventScalars t z) A c)
      (Metric.sphere (1 : ℂ) (1 / 2)) := by
  unfold resolventCycleTerm
  exact (((continuousOn_resolventScalars ht32 (c 0)).mul
    (continuousOn_finsetProd _ fun k _ => continuousOn_resolventScalars ht32 (c k))).mul
    continuousOn_const).mul continuousOn_const

private theorem continuousOn_highOrderedTrace {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (ht32 : t ≤ 1 / 32)
    (A : (Fin (n + 1) × Fin (n + 1)) → Fin (n + 1) → Mat) :
    ContinuousOn (fun z => highOrderedTrace t z A) (Metric.sphere (1 : ℂ) (1 / 2)) := by
  let F (z : ℂ) : ℂ := ∑ p ∈ orderedMarks (n + 1),
    ∑ c, resolventCycleTerm t (resolventScalars t z) (A p) c
  have hF : ContinuousOn F (Metric.sphere (1 : ℂ) (1 / 2)) := by
    exact continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _ fun c _ =>
      continuousOn_resolventCycleTerm ht32 (A p) c
  refine hF.congr ?_
  intro z hz
  have hz' : ‖z - 1‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  obtain ⟨_, hzt, hz1⟩ := highContour_geometry ht32 hz'
  change highOrderedTrace t z A = F z
  unfold highOrderedTrace F
  rw [← coldScalar_resolventScalars ht hzt hz1]
  apply Finset.sum_congr rfl
  intro p _
  exact trace_resolventWord_eq_sum ht _ _

/-- The analytic kernel of the high-root logarithmic trace. -/
def highLogKernel (z : ℂ) : ℂ := 3 * z ^ 3 * Complex.log z

theorem norm_highLogKernel_le {z : ℂ} (hz : ‖z - 1‖ = 1 / 2) :
    ‖highLogKernel z‖ ≤ 11 := by
  have hnorm : ‖z‖ ≤ 3 / 2 := by
    calc
      ‖z‖ = ‖(z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [hz, norm_one]; norm_num
  have hlog := Complex.norm_log_one_add_half_le_self (z := z - 1) hz.le
  rw [show (1 : ℂ) + (z - 1) = z by ring, hz] at hlog
  rw [highLogKernel, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
  calc
    _ ≤ 3 * (3 / 2 : ℝ) ^ 3 * (3 / 2 * (1 / 2)) := by gcongr
    _ ≤ 11 := by norm_num

private theorem continuousOn_highLogKernel :
    ContinuousOn highLogKernel (Metric.sphere (1 : ℂ) (1 / 2)) := by
  have hl : ContinuousOn Complex.log (Metric.sphere (1 : ℂ) (1 / 2)) := by
    refine continuousOn_id.clog ?_
    intro z hz
    have hz' : ‖z - 1‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hd : ‖z - 1‖ < 1 := by rw [hz']; norm_num
    change z ∈ Complex.slitPlane
    simpa only [show (1 : ℂ) + (z - 1) = z by ring] using
      Complex.mem_slitPlane_of_norm_lt_one hd
  unfold highLogKernel
  exact (continuousOn_const.mul (continuousOn_id.pow 3)).mul hl

private theorem continuousOn_highContourIntegrand {t : ℝ} (ht : 0 ≤ t) (ht32 : t ≤ 1 / 32)
    (j : ℕ) (A : (Fin (j + 3) × Fin (j + 3)) → Fin (j + 3) → Mat) :
    ContinuousOn (fun z => highLogKernel z * highOrderedTrace t z A)
      (Metric.sphere (1 : ℂ) (1 / 2)) :=
  continuousOn_highLogKernel.mul (continuousOn_highOrderedTrace (n := j + 2) ht ht32 A)

/-- The finite contour integrands are integrable on the entire high circle. -/
theorem circleIntegrable_highContourTerm {t : ℝ} (ht : 0 ≤ t) (ht32 : t ≤ 1 / 32)
    (j : ℕ) (A : (Fin (j + 3) × Fin (j + 3)) → Fin (j + 3) → Mat) :
    CircleIntegrable (fun z => highLogKernel z * highOrderedTrace t z A) 1 (1 / 2) :=
  (continuousOn_highContourIntegrand ht ht32 j A).circleIntegrable (by norm_num)

/-- Length j+3 contribution to the normalized high-log contour integral. -/
def highContourTerm (t : ℝ) (j : ℕ)
    (A : (Fin (j + 3) × Fin (j + 3)) → Fin (j + 3) → Mat) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    circleIntegral (fun z => highLogKernel z * highOrderedTrace t z A) 1 (1 / 2)

/-- The scalar majorant in §3b, with j = n-3. The factor 33 includes
the kernel bound 11, the radius 1/2, and the extra resolvent factor. -/
def highContourMajorant (δ : ℝ) (j : ℕ) : ℝ :=
  33 * ((j + 3 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * 6 ^ (j + 3) * δ ^ (j + 1)

private theorem norm_highContourIntegrand_le {t δ : ℝ} (ht : 0 ≤ t) (ht32 : t ≤ 1 / 32)
    (j : ℕ) {z : ℂ} (hz : ‖z - 1‖ = 1 / 2)
    (A : (Fin (j + 3) × Fin (j + 3)) → Fin (j + 3) → Mat) (Y : Mat)
    (hA : ∀ p ∈ orderedMarks (j + 3),
      A p p.1 = Y ∧ A p p.2 = Y ∧
        ∀ k, k ≠ p.1 → k ≠ p.2 → ‖A p k‖ ≤ δ) :
    ‖highLogKernel z * highOrderedTrace t z A‖ ≤
      2 * (highContourMajorant δ j * weightedSq t Y) := by
  have h := norm_highOrderedTrace_le (n := j + 2) (by omega)
    ht ht32 hz A Y hA
  rw [show j + 2 + 1 - 2 = j + 1 by omega] at h
  rw [norm_mul]
  refine (mul_le_mul (norm_highLogKernel_le hz) h (norm_nonneg _) (by norm_num)).trans ?_
  apply le_of_eq
  unfold highContourMajorant
  rw [pow_succ (6 : ℝ) (j + 3)]
  ring

/-- Each normalized contour term is bounded by the actual scalar
majorant times the canonical squared block weight. -/
theorem norm_highContourTerm_le {t δ : ℝ} (ht : 0 ≤ t) (ht32 : t ≤ 1 / 32)
    (j : ℕ)
    (A : (Fin (j + 3) × Fin (j + 3)) → Fin (j + 3) → Mat) (Y : Mat)
    (hA : ∀ p ∈ orderedMarks (j + 3),
      A p p.1 = Y ∧ A p p.2 = Y ∧
        ∀ k, k ≠ p.1 → k ≠ p.2 → ‖A p k‖ ≤ δ) :
    ‖highContourTerm t j A‖ ≤ highContourMajorant δ j * weightedSq t Y := by
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z => highLogKernel z * highOrderedTrace t z A)
    (c := (1 : ℂ)) (R := (1 / 2 : ℝ))
    (C := 2 * (highContourMajorant δ j * weightedSq t Y)) (by norm_num)
    (fun z hz => norm_highContourIntegrand_le ht ht32 j
      (by simpa [Metric.mem_sphere, dist_eq_norm] using hz) A Y hA)
  change ‖highContourTerm t j A‖ ≤ (1 / 2) * (2 * (highContourMajorant δ j * weightedSq t Y)) at h
  convert h using 1 <;> ring

/-- The geometric moment governing the ordered pair count. -/
private def halfMoment (j : ℕ) : ℝ :=
  ((j + 3 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * (1 / 2) ^ j

/-- The exact geometric moment sum 6 Σq^j + 5 Σjq^j + Σj²q^j
at q = 1/2. -/
private theorem hasSum_halfMoment : HasSum halfMoment 28 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have h0 : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) 2 := by
    convert (hasSum_geometric_of_norm_lt_one hq) using 1 <;> norm_num
  have h1 : HasSum (fun j : ℕ => (j : ℝ) * (1 / 2) ^ j) 2 := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hq) using 1 <;> norm_num
  have h2 : HasSum (fun j : ℕ => (j : ℝ) ^ 2 * (1 / 2) ^ j) 6 := by
    convert (hasSum_sq_mul_geometric_of_norm_lt_one hq) using 1 <;> norm_num
  convert (h2.add (h1.mul_left 5)).add (h0.mul_left 6) using 1
  · funext j
    simp only [halfMoment, Nat.cast_add, Nat.cast_ofNat]
    ring
  · norm_num

private theorem highContourMajorant_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    0 ≤ highContourMajorant δ j := by
  unfold highContourMajorant
  positivity

private theorem highContourMajorant_le_halfMoment {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ16 : δ ≤ 1 / 16) (j : ℕ) :
    highContourMajorant δ j ≤ (33 * 216 * δ) * halfMoment j := by
  have hq : 6 * δ ≤ (1 / 2 : ℝ) := by linarith
  have hpow : (6 * δ) ^ j ≤ (1 / 2 : ℝ) ^ j :=
    pow_le_pow_left₀ (by positivity) hq j
  calc
    highContourMajorant δ j =
        (33 * 216 * δ) * (((j + 3 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * (6 * δ) ^ j) := by
      unfold highContourMajorant
      rw [pow_add, pow_succ δ j, mul_pow]
      ring
    _ ≤ _ := by
      unfold halfMoment
      gcongr

/-- Absolute summability of the scalar majorant and its explicit geometric
bound, valid on the entire perturbation ball including δ=0. -/
theorem highContourMajorant_summable_bound {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ16 : δ ≤ 1 / 16) :
    Summable (highContourMajorant δ) ∧
      (∑' j, highContourMajorant δ j) ≤ 199584 * δ := by
  have hg := hasSum_halfMoment.mul_left (33 * 216 * δ)
  have hm : Summable (highContourMajorant δ) :=
    Summable.of_nonneg_of_le (highContourMajorant_nonneg hδ)
      (highContourMajorant_le_halfMoment hδ hδ16) hg.summable
  refine ⟨hm, ?_⟩
  have hb := hm.tsum_le_tsum (highContourMajorant_le_halfMoment hδ hδ16) hg.summable
  rw [hg.tsum_eq] at hb
  convert hb using 1 <;> ring

/-- The complete series of normalized contour terms for two ordered marked
insertions, with arbitrary bounded matrices at every other position.
The conclusion bounds the absolute sum, and hence also the norm of the series. -/
theorem highContourSeries_summable_bound {t δ : ℝ}
    (ht : 0 ≤ t) (ht32 : t ≤ 1 / 32)
    (hδ : 0 ≤ δ) (hδ16 : δ ≤ 1 / 16)
    (A : ∀ j : ℕ, (Fin (j + 3) × Fin (j + 3)) → Fin (j + 3) → Mat) (Y : Mat)
    (hA : ∀ j : ℕ, ∀ p ∈ orderedMarks (j + 3),
      A j p p.1 = Y ∧ A j p p.2 = Y ∧
        ∀ k, k ≠ p.1 → k ≠ p.2 → ‖A j p k‖ ≤ δ) :
    Summable (fun j => ‖highContourTerm t j (A j)‖) ∧
      (∑' j, ‖highContourTerm t j (A j)‖) ≤ 199584 * δ * weightedSq t Y := by
  have hM := highContourMajorant_summable_bound hδ hδ16
  have hW := weightedSq_nonneg ht Y
  have hmajor : Summable (fun j => highContourMajorant δ j * weightedSq t Y) :=
    hM.1.mul_right _
  have hb (j : ℕ) := norm_highContourTerm_le ht ht32 j (A j) Y (hA j)
  have hs : Summable (fun j => ‖highContourTerm t j (A j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hmajor
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' j, highContourMajorant δ j * weightedSq t Y :=
      hs.tsum_le_tsum hb hmajor
    _ = (∑' j, highContourMajorant δ j) * weightedSq t Y :=
      hM.1.tsum_mul_right _
    _ ≤ _ := mul_le_mul_of_nonneg_right hM.2 hW

/-- The same summable majorant gives uniform convergence on the circle,
so the series of normalized contour terms is the normalized integral of the
pointwise series. -/
theorem highContourSeries_eq_integral {t δ : ℝ}
    (ht : 0 ≤ t) (ht32 : t ≤ 1 / 32)
    (hδ : 0 ≤ δ) (hδ16 : δ ≤ 1 / 16)
    (A : ∀ j : ℕ, (Fin (j + 3) × Fin (j + 3)) → Fin (j + 3) → Mat) (Y : Mat)
    (hA : ∀ j : ℕ, ∀ p ∈ orderedMarks (j + 3),
      A j p p.1 = Y ∧ A j p p.2 = Y ∧
        ∀ k, k ≠ p.1 → k ≠ p.2 → ‖A j p k‖ ≤ δ) :
    (∑' j, highContourTerm t j (A j)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        circleIntegral (fun z => ∑' j, highLogKernel z * highOrderedTrace t z (A j))
          1 (1 / 2) := by
  let F (j : ℕ) (z : ℂ) : ℂ := highLogKernel z * highOrderedTrace t z (A j)
  let C : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hmajor : Summable (fun j => 2 * (highContourMajorant δ j * weightedSq t Y)) :=
    (((highContourMajorant_summable_bound hδ hδ16).1).mul_right _).mul_left _
  have hU := tendstoUniformlyOn_tsum_nat (f := F) hmajor
    (s := Metric.sphere (1 : ℂ) (1 / 2)) (fun j z hz =>
      norm_highContourIntegrand_le ht ht32 j
        (by simpa [Metric.mem_sphere, dist_eq_norm] using hz) (A j) Y (hA j))
  have hc (N : ℕ) : ContinuousOn (fun z => ∑ j ∈ Finset.range N, F j z)
      (Metric.sphere (1 : ℂ) (1 / 2)) :=
    continuousOn_finsetSum _ fun j _ => continuousOn_highContourIntegrand ht ht32 j (A j)
  have hlim := TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (Eventually.of_forall hc) hU
  have hscaled : Tendsto
      (fun N : ℕ => C • circleIntegral (fun z => ∑ j ∈ Finset.range N, F j z) 1 (1 / 2))
      atTop (𝓝 (C • circleIntegral (fun z => ∑' j, F j z) 1 (1 / 2))) :=
    (continuous_const_smul C).continuousAt.tendsto.comp hlim
  have hfinite (N : ℕ) :
      C • circleIntegral (fun z => ∑ j ∈ Finset.range N, F j z) 1 (1 / 2) =
        ∑ j ∈ Finset.range N, highContourTerm t j (A j) := by
    rw [circleIntegral.integral_fun_sum (fun j _ =>
      circleIntegrable_highContourTerm ht ht32 j (A j)), Finset.smul_sum] <;> rfl
  have hs : Summable (fun j => highContourTerm t j (A j)) :=
    (highContourSeries_summable_bound ht ht32 hδ hδ16 A Y hA).1.of_norm
  have hs' := hs.hasSum.tendsto_sum_nat
  simp_rw [hfinite] at hscaled
  exact tendsto_nhds_unique hs' hscaled

/-- Specialization to the actual resolvent Hessian insertion words:
each unmarked position holds the same center perturbation H. -/
def markedWord {m : ℕ} (H Y : Mat) (p : Fin m × Fin m) (k : Fin m) : Mat :=
  if k = p.1 ∨ k = p.2 then Y else H

theorem highHessianContourSeries_bound {t : ℝ} (ht : 0 ≤ t) (ht32 : t ≤ 1 / 32)
    (H Y : Mat) (hH : ‖H‖ ≤ 1 / 16) :
    Summable (fun j => highContourTerm t j (markedWord H Y)) ∧
      ‖∑' j, highContourTerm t j (markedWord H Y)‖ ≤ 199584 * ‖H‖ * weightedSq t Y := by
  have h := highContourSeries_summable_bound ht ht32 (norm_nonneg H) hH
    (fun _ => markedWord H Y) Y (by
      intro j p hp
      refine ⟨by simp [markedWord], by simp [markedWord], ?_⟩
      intro k hk₁ hk₂
      simp [markedWord, hk₁, hk₂])
  exact ⟨h.1.of_norm, (norm_tsum_le_tsum_norm h.1).trans h.2⟩

/-- Wu's mass coefficient on the high contour. This is the coefficient
bound used in the canonical physical cubic estimate. -/
private theorem alpha_nonneg_le_quarter {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32) :
    0 ≤ alpha (1 / t) ∧ alpha (1 / t) ≤ 1 / 4 := by
  let R : ℝ := 1 / t
  have hR32 : 32 ≤ R := (le_div_iff₀ ht).2 (by linarith)
  have hR1 : 1 < R := by linarith
  have hR : 0 < R := by linarith
  have hlog3 : 3 < Real.log R := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 32) hR32
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow] at h
    have h₂ := Real.log_two_gt_d9
    norm_num at h
    linarith
  have hlog : 0 < Real.log R := by linarith
  have hbase : 0 < R ^ 2 + R + 1 := by positivity
  have hden : 0 < 4 * (R ^ 2 + R + 1) * Real.log R := by positivity
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1.le
  change 0 ≤ alpha R ∧ alpha R ≤ 1 / 4
  rw [alpha, if_neg hR1.ne.symm]
  constructor
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hR2)) hden.le
  · rw [div_le_iff₀ hden]
    have hm := mul_le_mul_of_nonneg_right hlog3.le hbase.le
    nlinarith only [hm, hR]

/-- The coefficient-scaled high-contour insertion series obeys the high-root
constant in §3b of the uniform Gibbs estimate. -/
theorem highHessianContourSeries_alpha_bound {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    (H Y : Mat) (hH : ‖H‖ ≤ 1 / 16) :
    ‖(alpha (1 / t) : ℂ) * ∑' j, highContourTerm t j (markedWord H Y)‖ ≤
      50000 * ‖H‖ * weightedSq t Y := by
  have h := (highHessianContourSeries_bound ht.le ht32 H Y hH).2
  have ha := alpha_nonneg_le_quarter ht ht32
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
  calc
    _ ≤ (1 / 4 : ℝ) * (199584 * ‖H‖ * weightedSq t Y) :=
      mul_le_mul ha.2 h (norm_nonneg _) (by norm_num)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (norm_nonneg H) (weightedSq_nonneg ht.le Y)]

end D5.S3.Quantum.Semigroups.WuClosedResolventCycles
