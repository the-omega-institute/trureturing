/- GID: D5/S3/Quantum/Semigroups/WuRealResolventExpansion
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuRealResolventExpansion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Absolutely convergent four-resolvent expansion and weighted real-shift bounds in physical occupation coordinates. -/

import D5.S3.Quantum.Semigroups.WuRealResolventDifferentiation
import D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The real resolvent series in physical occupation coordinates. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

namespace WuRealResolventExpansion

open D5.S3.Quantum.Semigroups.WuCubicOperatorBridge (Mat Occupation)
open D5.S3.Quantum.Semigroups.WuUniformGibbsWeightedCubic
  (M relativeRoot scaleEntry weightedSq)
open D5.S3.Quantum.Semigroups.WuRealWeightedResolvent
  (realResolventWord norm_trace_realResolventWord_small norm_trace_realResolventWord_large)
open WuRealResolventDifferentiation (orderedThird)

private def level (t : ℝ) (i : Occupation) : ℝ := if i.2 = 0 then t else 1

private def shiftRoot (t s : ℝ) : Mat :=
  Matrix.diagonal fun i => (Real.sqrt (s + level t i) : ℂ)

private def invShiftRoot (t s : ℝ) : Mat :=
  Matrix.diagonal fun i => (((Real.sqrt (s + level t i))⁻¹ : ℝ) : ℂ)

private theorem level_pos {t : ℝ} (ht : 0 < t) (i : Occupation) :
    0 < level t i := by
  unfold level
  split <;> positivity

private theorem scaleEntry_eq_sqrt (t : ℝ) (i : Occupation) :
    scaleEntry t i.2 = Real.sqrt (level t i) := by
  by_cases h : i.2 = 0 <;> simp [scaleEntry, level, h]

private theorem shiftRoot_square {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    shiftRoot t s * shiftRoot t s = M t 1 + s • (1 : Mat) := by
  have hbase : M t 1 = Matrix.diagonal (fun i : Occupation => (level t i : ℂ)) := by
    rw [M, mul_one, relativeRoot, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [scaleEntry_eq_sqrt, ← Complex.ofReal_mul, Real.mul_self_sqrt (level_pos ht i).le]
  have hone : (1 : Mat) = Matrix.diagonal (fun _ : Occupation => (1 : ℂ)) :=
    Matrix.diagonal_one.symm
  rw [hbase, shiftRoot, Matrix.diagonal_mul_diagonal, hone,
    ← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (add_nonneg hs (level_pos ht i).le)]
  simp [Complex.ofReal_add, Pi.smul_apply, Complex.real_smul, add_comm]

private theorem invShiftRoot_mul {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    invShiftRoot t s * shiftRoot t s = 1 := by
  rw [invShiftRoot, shiftRoot, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2
    (add_pos_of_nonneg_of_pos hs (level_pos ht i))).ne', Complex.ofReal_one]

private def normalizedRoot (t s : ℝ) : Mat := invShiftRoot t s * relativeRoot t

private theorem root_comm (t s : ℝ) : relativeRoot t * invShiftRoot t s = normalizedRoot t s := by
  rw [normalizedRoot, relativeRoot, invShiftRoot, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private theorem norm_normalizedRoot_le_one {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    ‖normalizedRoot t s‖ ≤ 1 := by
  rw [normalizedRoot, invShiftRoot, relativeRoot, Matrix.diagonal_mul_diagonal,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 fun i => ?_
  rw [scaleEntry_eq_sqrt, ← Complex.ofReal_mul, mul_comm, ← div_eq_mul_inv,
    ← Real.sqrt_div (level_pos ht i).le, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  exact (div_le_one (add_pos_of_nonneg_of_pos hs (level_pos ht i))).2 (by linarith)

private theorem normalized_resolvent {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (H : Mat) :
    let P := invShiftRoot t s
    let V := P * M t H * P
    ‖V‖ ≤ ‖H‖ ∧ P * P = WuRealResolventDifferentiation.resolvent (M t 1) s ∧
      WuRealResolventDifferentiation.resolvent (M t (1 + H)) s = P * (1 + V)⁻¹ * P := by
  dsimp only
  let P := invShiftRoot t s
  let D := shiftRoot t s
  let C := normalizedRoot t s
  let T := M t (1 + H) + s • (1 : Mat)
  have hPD : P * D = 1 := invShiftRoot_mul ht hs
  have hDP : D * P = 1 := by
    rw [show D * P = P * D by
      simp only [D, P, shiftRoot, invShiftRoot, Matrix.diagonal_mul_diagonal, mul_comm]]
    exact hPD
  have hDinv : D⁻¹ = P := Matrix.inv_eq_left_inv hPD
  have hbase : D * D = M t 1 + s • (1 : Mat) := shiftRoot_square ht hs
  have hV : P * M t H * P = C * H * C := by
    calc
      _ = (P * relativeRoot t) * H * (relativeRoot t * P) := by
        simp only [M, mul_assoc]
      _ = _ := by
        change (P * relativeRoot t) * H * (relativeRoot t * invShiftRoot t s) = C * H * C
        rw [root_comm] <;> rfl
  have hC := norm_normalizedRoot_le_one ht hs
  have hCH : ‖C * H‖ ≤ ‖H‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hC)
  refine ⟨?_, ?_, ?_⟩
  · rw [hV]
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hC).trans hCH)
  · rw [WuRealResolventDifferentiation.resolvent, ← hbase, Matrix.mul_inv_rev, hDinv]
  · have hT : T = D * D + M t H := by
      rw [hbase]
      simp only [T, M, mul_add, add_mul]
      exact add_right_comm _ _ _
    have hPTP : P * T * P = 1 + P * M t H * P := by
      rw [hT, mul_add, add_mul, show P * (D * D) * P = (P * D) * (D * P) by
        simp only [mul_assoc], hPD, hDP, one_mul]
    have hfactor : T = D * (1 + P * M t H * P) * D := by
      rw [← hPTP, show D * (P * T * P) * D = (D * P) * T * (P * D) by
        simp only [mul_assoc], hDP, hPD, one_mul, mul_one]
    change T⁻¹ = _
    rw [hfactor]
    simp only [Matrix.mul_inv_rev, hDinv, mul_assoc]
    rfl

private def resolventTerm (t s : ℝ) (H : Mat) (n : ℕ) : Mat :=
  let P := invShiftRoot t s
  P * (-(P * M t H * P)) ^ n * P

private theorem resolventTerm_eq {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (H : Mat) (n : ℕ) :
    resolventTerm t s H n = (-1 : ℂ) ^ n •
      (WuRealResolventDifferentiation.resolvent (M t 1) s * (M t H * WuRealResolventDifferentiation.resolvent (M t 1) s) ^ n) := by
  let P := invShiftRoot t s
  let R := WuRealResolventDifferentiation.resolvent (M t 1) s
  have hR : P * P = R := (normalized_resolvent ht hs H).2.1
  have hp (k : ℕ) : P * (P * M t H * P) ^ k * P = R * (M t H * R) ^ k := by
    induction k with
    | zero => simpa using hR
    | succ k ih =>
      calc
        _ = (P * (P * M t H * P) ^ k * P) * (M t H * (P * P)) := by
          simp only [pow_succ, mul_assoc]
        _ = _ := by rw [ih, hR, pow_succ, mul_assoc]
  change P * (-(P * M t H * P)) ^ n * P = _
  rw [← neg_one_smul ℂ (P * M t H * P), smul_pow, Matrix.mul_smul, Matrix.smul_mul, hp]

private theorem hasSum_resolventTerm {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    {H : Mat} (hH : ‖H‖ < 1) :
    HasSum (resolventTerm t s H) (WuRealResolventDifferentiation.resolvent (M t (1 + H)) s) ∧
      Summable (fun n => ‖resolventTerm t s H n‖) := by
  let P := invShiftRoot t s
  let V := P * M t H * P
  obtain ⟨hV, _, hR⟩ := normalized_resolvent ht hs H
  have hVlt : ‖-V‖ < 1 := by simpa only [norm_neg] using hV.trans_lt hH
  have hsum : HasSum (fun n : ℕ => (-V) ^ n) ((1 + V)⁻¹) := by
    simpa only [sub_neg_eq_add, ← Matrix.nonsing_inv_eq_ringInverse] using
      hasSum_geom_series_inverse (-V) hVlt
  refine ⟨?_, ?_⟩
  · rw [hR]
    exact (hsum.mul_left P).mul_right P
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg (resolventTerm t s H n)) ?_
      (((summable_geometric_of_lt_one (norm_nonneg (-V)) hVlt).mul_left ‖P‖).mul_right ‖P‖)
    intro n
    change ‖P * (-V) ^ n * P‖ ≤ ‖P‖ * ‖-V‖ ^ n * ‖P‖
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _)))
      (norm_nonneg _))

/-- Insertion counts in the four resolvent factors, read from left to right. -/
abbrev Placement := ((ℕ × ℕ) × ℕ) × ℕ

def degree (r : Placement) : ℕ := r.1.1.1 + r.1.1.2 + r.1.2 + r.2

def zeroPlacement : Placement := (((0, 0), 0), 0)

private def wordLength (r : Placement) : ℕ :=
  r.1.1.1 + (r.1.1.2 + (r.1.2 + (r.2 + 1) + 1) + 1)

private def prepend {α : Type*} {n : ℕ} (m : ℕ) (h x : α) (tail : Fin n → α) :
    Fin (m + (n + 1)) → α :=
  Fin.append (fun _ : Fin m => h) (Fin.cons x tail)

private def insertions {α : Type*} (r : Placement) (h : α) (X : Fin 3 → α) :
    Fin (wordLength r) → α :=
  prepend r.1.1.1 h (X 0) (prepend r.1.1.2 h (X 1)
    (prepend r.1.2 h (X 2) (fun _ : Fin r.2 => h)))

private theorem wordLength_eq (r : Placement) : wordLength r = degree r + 3 := by
  unfold wordLength degree
  omega

private theorem ofFn_prepend {α : Type*} {n : ℕ} (m : ℕ) (h x : α) (tail : Fin n → α) :
    List.ofFn (prepend m h x tail) = List.replicate m h ++ x :: List.ofFn tail := by
  rw [prepend, List.ofFn_fin_append, List.ofFn_const, List.ofFn_succ]
  simp

private theorem physicalWord_eq (t s : ℝ) (H : Mat) (X : Fin 3 → Mat) (r : Placement) :
    let R := WuRealResolventDifferentiation.resolvent (M t 1) s
    let L := fun j : ℕ => R * (M t H * R) ^ j
    realResolventWord t s (insertions r H X) =
      L r.1.1.1 * M t (X 0) * L r.1.1.2 * M t (X 1) * L r.1.2 * M t (X 2) * L r.2 := by
  have hshift : ((s : ℂ) • (1 : Mat) + M t 1)⁻¹ = WuRealResolventDifferentiation.resolvent (M t 1) s := by
    rw [WuRealResolventDifferentiation.resolvent, add_comm]
    rfl
  simp only [realResolventWord, hshift]
  rw [List.ofFn_comp' (insertions r H X) (fun A => M t A * WuRealResolventDifferentiation.resolvent (M t 1) s)]
  simp only [insertions, ofFn_prepend,
    List.ofFn_const, List.map_append, List.map_cons, List.map_replicate,
    List.prod_append, List.prod_cons, List.prod_replicate, mul_assoc]

/-- One of the three orders in the mixed derivative. -/
def perturbedWord (t s : ℝ) (H : Mat) (X : Fin 3 → Mat) : Mat :=
  let R := WuRealResolventDifferentiation.resolvent (M t (1 + H)) s
  R * M t (X 0) * R * M t (X 1) * R * M t (X 2) * R

def signedWord (t s : ℝ) (H : Mat) (X : Fin 3 → Mat) (r : Placement) : Mat :=
  (-1 : ℂ) ^ degree r • realResolventWord t s (insertions r H X)

@[simp] theorem signedWord_zero (t s : ℝ) (H : Mat) (X : Fin 3 → Mat) :
    signedWord t s H X zeroPlacement = perturbedWord t s 0 X := by
  simp [signedWord, physicalWord_eq, zeroPlacement, degree, perturbedWord]

private theorem summable_norm_mul_const {ι : Type*} {f : ι → Mat}
    (hf : Summable (fun i => ‖f i‖)) (A : Mat) :
    Summable (fun i => ‖f i * A‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)
    (hf.mul_right ‖A‖)

set_option maxHeartbeats 1000000 in
/-- The four series converge absolutely in operator norm on the product index. -/
theorem hasSum_signedWord {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    {H : Mat} (hH : ‖H‖ < 1) (X : Fin 3 → Mat) :
    HasSum (signedWord t s H X) (perturbedWord t s H X) ∧
      Summable (fun r => ‖signedWord t s H X r‖) := by
  obtain ⟨h, hn⟩ := hasSum_resolventTerm ht hs hH
  let f := resolventTerm t s H
  have h₀ := summable_norm_mul_const hn (M t (X 0))
  have h₁ := h₀.mul_norm hn
  have h₂ := (summable_norm_mul_const h₁ (M t (X 1))).mul_norm hn
  have h₃ := (summable_norm_mul_const h₂ (M t (X 2))).mul_norm hn
  have hsum₁ := (h.mul_right (M t (X 0))).mul h h₁.of_norm
  have hsum₂ := (hsum₁.mul_right (M t (X 1))).mul h h₂.of_norm
  have hsum₃ := (hsum₂.mul_right (M t (X 2))).mul h h₃.of_norm
  have hword (r : Placement) :
      f r.1.1.1 * M t (X 0) * f r.1.1.2 * M t (X 1) * f r.1.2 * M t (X 2) *
        f r.2 = signedWord t s H X r := by
    simp only [f, resolventTerm_eq ht hs, signedWord, physicalWord_eq, degree,
      smul_mul_smul_comm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
  have hfun : (fun r : Placement =>
      f r.1.1.1 * M t (X 0) * f r.1.1.2 * M t (X 1) * f r.1.2 * M t (X 2) *
        f r.2) = signedWord t s H X := funext hword
  change HasSum (fun r : Placement =>
      f r.1.1.1 * M t (X 0) * f r.1.1.2 * M t (X 1) * f r.1.2 * M t (X 2) *
        f r.2) (perturbedWord t s H X) at hsum₃
  change Summable (fun r : Placement =>
      ‖f r.1.1.1 * M t (X 0) * f r.1.1.2 * M t (X 1) * f r.1.2 * M t (X 2) *
        f r.2‖) at h₃
  exact ⟨hfun ▸ hsum₃, by
    simpa only [hword] using h₃⟩

private def slot (r : Placement) (j : Fin 3) : Fin (wordLength r) :=
  ![Fin.natAdd r.1.1.1 0,
    Fin.natAdd r.1.1.1
      (Fin.natAdd r.1.1.2 (0 : Fin (r.1.2 + (r.2 + 1) + 1))).succ,
    Fin.natAdd r.1.1.1
      (Fin.natAdd r.1.1.2 (Fin.natAdd r.1.2 (0 : Fin (r.2 + 1))).succ).succ] j

private theorem slot_injective (r : Placement) : Function.Injective (slot r) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  fin_cases i <;> fin_cases j <;> simp [slot] at hv ⊢ <;> omega

private theorem insertions_slot {α : Type*} (r : Placement) (h : α) (X : Fin 3 → α)
    (j : Fin 3) : insertions r h X (slot r j) = X j := by
  fin_cases j <;> simp [slot, insertions, prepend]

private theorem prod_prepend {n : ℕ} (m : ℕ) (h x : ℝ) (tail : Fin n → ℝ) :
    (∏ i, prepend m h x tail i) = h ^ m * (x * ∏ i, tail i) := by
  unfold prepend
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.prod_const]
  rw [Fin.prod_univ_succ] <;> simp

/-- Choose the position of `K` in the original three insertions. -/
def directions (k : Fin 3) (K Y : Mat) : Fin 3 → Mat :=
  fun j => if j = k then K else Y

private theorem marked_slots (r : Placement) (k : Fin 3) (H K Y : Mat) :
    let A := insertions r H (directions k K Y)
    ∃ a b : Fin (wordLength r), a ≠ b ∧ A a = Y ∧ A b = Y ∧
      (∏ i ∈ (Finset.univ.erase a).erase b, ‖A i‖) = ‖H‖ ^ degree r * ‖K‖ := by
  obtain ⟨a, b, hab, hak, hbk⟩ : ∃ a b : Fin 3, a ≠ b ∧ a ≠ k ∧ b ≠ k :=
    (show ∀ k : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ a ≠ k ∧ b ≠ k by decide) k
  let A := insertions r H (directions k K Y)
  let a' := slot r a
  let b' := slot r b
  refine ⟨a', b', (slot_injective r).ne hab, ?_, ?_, ?_⟩
  · simp [A, a', insertions_slot, directions, hak]
  · simp [A, b', insertions_slot, directions, hbk]
  have hslot (j : Fin 3) : (slot r j = a' ∨ slot r j = b') ↔ j ≠ k := by
    have h : ∀ j a b k : Fin 3, a ≠ b → a ≠ k → b ≠ k → (j = a ∨ j = b ↔ j ≠ k) :=
      by decide
    simpa only [a', b', (slot_injective r).eq_iff] using h j a b k hab hak hbk
  let w := fun j : Fin 3 => if j = k then ‖K‖ else 1
  have hmask (i : Fin (wordLength r)) :
      (if i = a' ∨ i = b' then 1 else ‖A i‖) = insertions r ‖H‖ w i := by
    have atSlot (j : Fin 3) :
        (if slot r j = a' ∨ slot r j = b' then 1 else ‖A (slot r j)‖) =
          insertions r ‖H‖ w (slot r j) := by
      by_cases hj : j = k <;> simp [hslot, A, insertions_slot, directions, w, hj]
    have away (i : Fin (wordLength r)) (hi : ∀ j : Fin 3, i ≠ slot r j) :
        (if i = a' ∨ i = b' then 1 else ‖A i‖) = ‖A i‖ := by
      simp [a', b', hi]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [away _ (by intro p; fin_cases p <;> simp [slot, Fin.ext_iff] <;> omega)]
      simp [A, insertions, prepend]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [slot, Matrix.cons_val_zero, Matrix.cons_val_succ] using atSlot 0
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · rw [away _ (by intro p; fin_cases p <;> simp [slot, Fin.ext_iff] <;> omega)]
          simp [A, insertions, prepend]
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact atSlot 1
          · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
            · rw [away _ (by intro p; fin_cases p <;> simp [slot, Fin.ext_iff] <;> omega)]
              simp [A, insertions, prepend]
            · refine Fin.cases ?_ (fun j => ?_) j
              · exact atSlot 2
              · rw [away _ (by intro p; fin_cases p <;> simp [slot, Fin.ext_iff] <;> omega)]
                simp [A, insertions, prepend]
  have hfilter : Finset.univ.filter (fun i => ¬ (i = a' ∨ i = b')) =
      (Finset.univ.erase a').erase b' := by
    ext i
    simp [and_comm]
  change (∏ i ∈ (Finset.univ.erase a').erase b', ‖A i‖) = _
  rw [← hfilter, Finset.prod_filter]
  simp only [ite_not, hmask]
  have hw : w 0 * w 1 * w 2 = ‖K‖ := by fin_cases k <;> simp [w]
  change (∏ i : Fin (r.1.1.1 + (r.1.1.2 + (r.1.2 + (r.2 + 1) + 1) + 1)),
      prepend r.1.1.1 ‖H‖ (w 0) (prepend r.1.1.2 ‖H‖ (w 1)
        (prepend r.1.2 ‖H‖ (w 2) (fun _ : Fin r.2 => ‖H‖))) i) = _
  rw [prod_prepend, prod_prepend, prod_prepend, Fin.prod_const]
  rw [degree, pow_add, pow_add, pow_add, ← hw]
  ring

private theorem pow_multiplicity (d : ℝ) (r : Placement) :
    (2 : ℝ) ^ (wordLength r + 1) * d ^ degree r = 16 * (2 * d) ^ degree r := by
  rw [wordLength_eq, show degree r + 3 + 1 = 4 + degree r by omega, pow_add, mul_pow]
  ring

private def scaledTraceTerm (t s : ℝ) (H : Mat) (X : Fin 3 → Mat) (r : Placement) : ℂ :=
  (s : ℂ) ^ 3 * (signedWord t s H X r).trace

private theorem norm_scaledTraceTerm {t s : ℝ} (hs : 0 ≤ s)
    (H : Mat) (X : Fin 3 → Mat) (r : Placement) :
    ‖scaledTraceTerm t s H X r‖ = s ^ 3 * ‖(realResolventWord t s (insertions r H X)).trace‖ := by
  simp only [scaledTraceTerm, signedWord, Matrix.trace_smul, norm_mul, norm_smul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg hs]

private theorem hasSum_scaledTraceTerm {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    {H : Mat} (hH : ‖H‖ < 1) (X : Fin 3 → Mat) :
    HasSum (scaledTraceTerm t s H X) ((s : ℂ) ^ 3 * (perturbedWord t s H X).trace) := by
  let tr : Mat →L[ℂ] ℂ := (Matrix.traceLinearMap Occupation ℂ ℂ).toContinuousLinearMap
  have h := (hasSum_signedWord ht hs hH X).1
  have ht' := h.map tr.toLinearMap.toAddMonoidHom tr.continuous
  exact ht'.mul_left ((s : ℂ) ^ 3)

private theorem hasSum_geometric_placements {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) :
    HasSum (fun r : Placement => d ^ degree r) ((1 - d)⁻¹ ^ (4 : ℕ)) := by
  let g := fun n : ℕ => d ^ n
  have hg : HasSum g (1 - d)⁻¹ := hasSum_geometric_of_lt_one hd hd1
  have hg₀ : 0 ≤ g := fun n => pow_nonneg hd n
  have h₁ := hg.mul hg (hg.summable.mul_of_nonneg hg.summable hg₀ hg₀)
  have h₁₀ : ∀ p : ℕ × ℕ, 0 ≤ g p.1 * g p.2 := fun _ => mul_nonneg (hg₀ _) (hg₀ _)
  have h₂ := h₁.mul hg (h₁.summable.mul_of_nonneg hg.summable h₁₀ hg₀)
  have h₂₀ : ∀ p : (ℕ × ℕ) × ℕ, 0 ≤ (g p.1.1 * g p.1.2) * g p.2 :=
    fun p => mul_nonneg (h₁₀ p.1) (hg₀ _)
  have h₃ := h₂.mul hg (h₂.summable.mul_of_nonneg hg.summable h₂₀ hg₀)
  have hterm (r : Placement) :
      g r.1.1.1 * g r.1.1.2 * g r.1.2 * g r.2 = d ^ degree r := by
    simp only [g, degree, pow_add]
  have hvalue :
      (1 - d)⁻¹ * (1 - d)⁻¹ * (1 - d)⁻¹ * (1 - d)⁻¹ = (1 - d)⁻¹ ^ (4 : ℕ) := by ring
  simpa only [hterm, hvalue] using h₃

private theorem degree_pos {r : Placement} (hr : r ≠ zeroPlacement) : 0 < degree r := by
  rcases r with ⟨⟨⟨a, b⟩, c⟩, d⟩
  change 0 < a + b + c + d
  by_contra h
  have hz : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by omega
  rcases hz with ⟨rfl, rfl, rfl, rfl⟩
  exact hr rfl

open D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction (trace_reindex)

set_option maxHeartbeats 1000000 in
/-- The trace of the ordered word in the coordinates used for differentiation. -/
theorem trace_reindex_perturbedWord (e : Occupation ≃ Fin 4) (t s : ℝ)
    (H : Mat) (X : Fin 3 → Mat) :
    let E := Matrix.reindexAlgEquiv ℂ ℂ e
    let R := WuRealResolventDifferentiation.resolvent (E (M t (1 + H))) s
    (R * E (M t (X 0)) * R * E (M t (X 1)) * R * E (M t (X 2)) * R).trace =
      (perturbedWord t s H X).trace := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  have hR : WuRealResolventDifferentiation.resolvent (E (M t (1 + H))) s = E (WuRealResolventDifferentiation.resolvent (M t (1 + H)) s) := by
    have hS : E (M t (1 + H) + s • (1 : Mat)) =
        E (M t (1 + H)) + s • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [map_add, show s • (1 : Mat) = (s : ℂ) • (1 : Mat) by rfl, map_smul, map_one] <;> rfl
    simp only [WuRealResolventDifferentiation.resolvent, ← hS]
    exact Matrix.inv_reindex e e _
  let R := WuRealResolventDifferentiation.resolvent (E (M t (1 + H))) s
  change (R * E (M t (X 0)) * R * E (M t (X 1)) * R * E (M t (X 2)) * R).trace = _
  dsimp only [R]
  rw [hR]
  simp only [← map_mul]
  exact trace_reindex e (perturbedWord t s H X)

/-- The differentiation theorem counts each of these three words twice. -/
theorem orderedThird_eq_sum_perturbedWord (t s : ℝ) (H K Y : Mat) :
    orderedThird (WuRealResolventDifferentiation.resolvent (M t (1 + H)) s) (M t K) (M t Y) =
      ∑ k : Fin 3, perturbedWord t s H (directions k K Y) := by
  simp [Fin.sum_univ_three, orderedThird, perturbedWord, directions]

/-- Bounds for each of the three physical insertion orders. The large-shift
bound is for the residual after removing the degree-zero word in that order. -/
theorem norm_trace_perturbedWord_bounds {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 ≤ s) {H : Mat} (hH : 2 * ‖H‖ < 1) (K Y : Mat) (k : Fin 3) :
    let X := directions k K Y
    let G := (1 - 2 * ‖H‖)⁻¹ ^ (4 : ℕ)
    let W := 16 * weightedSq t Y * ‖K‖
    (s ≤ 1 → s ^ 3 * ‖(perturbedWord t s H X).trace‖ ≤ W * (s + t)⁻¹ * G) ∧
    (1 ≤ s → s ^ 3 * ‖(perturbedWord t s H X).trace -
      (perturbedWord t s 0 X).trace‖ ≤ W * (s ^ (-2 : ℤ)) * (G - 1)) := by
  dsimp only
  let X := directions k K Y
  let f := scaledTraceTerm t s H X
  let g := fun r => (2 * ‖H‖) ^ degree r
  have hsum : HasSum f ((s : ℂ) ^ 3 * (perturbedWord t s H X).trace) :=
    hasSum_scaledTraceTerm ht hs (show ‖H‖ < 1 by linarith) X
  have hgeom : HasSum g ((1 - 2 * ‖H‖)⁻¹ ^ (4 : ℕ)) :=
    hasSum_geometric_placements (by positivity) hH
  have hz : g zeroPlacement = 1 := by simp [g, zeroPlacement, degree]
  have hscale (z : ℂ) : ‖(s : ℂ) ^ 3 * z‖ = s ^ 3 * ‖z‖ := by
    simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs]
  constructor
  · intro hs1
    rw [← hscale]
    refine hsum.norm_le_of_bounded (hgeom.mul_left _) fun r => ?_
    obtain ⟨a, b, hab, ha, hb, hp⟩ := marked_slots r k H K Y
    have hn : 3 ≤ wordLength r := by rw [wordLength_eq]; omega
    have h := norm_trace_realResolventWord_small hn ht ht1 hs hs1
      (insertions r H X) Y hab ha hb
    rw [hp] at h
    change ‖scaledTraceTerm t s H X r‖ ≤ _
    rw [norm_scaledTraceTerm hs]
    refine h.trans_eq ?_
    change _ = (16 * weightedSq t Y * ‖K‖ * (s + t)⁻¹) * g r
    have hpow := pow_multiplicity ‖H‖ r
    dsimp [g]
    linear_combination ((s + t)⁻¹ * weightedSq t Y * ‖K‖) * hpow
  · intro hs1
    have hf0 := hasSum_ite_sub_hasSum hsum zeroPlacement
    have hg0 := hasSum_ite_sub_hasSum hgeom zeroPlacement
    have hremove : f zeroPlacement = (s : ℂ) ^ 3 * (perturbedWord t s 0 X).trace := by
      simp [f, scaledTraceTerm]
    rw [hremove] at hf0
    rw [hz] at hg0
    rw [← hscale, mul_sub]
    refine hf0.norm_le_of_bounded (hg0.mul_left _) fun r => ?_
    by_cases hr : r = zeroPlacement
    · simp [hr]
    · simp only [hr, if_false]
      obtain ⟨a, b, hab, ha, hb, hp⟩ := marked_slots r k H K Y
      have hn : 4 ≤ wordLength r := by
        have hq := degree_pos hr
        rw [wordLength_eq]
        omega
      have h := norm_trace_realResolventWord_large (show 3 ≤ wordLength r by omega)
        ht ht1 hs1 (insertions r H X) Y hab ha hb
      rw [hp] at h
      change ‖scaledTraceTerm t s H X r‖ ≤ _
      rw [norm_scaledTraceTerm hs]
      have he : s ^ (2 - (wordLength r : ℤ)) ≤ s ^ (-2 : ℤ) :=
        zpow_le_zpow_right₀ hs1 (by omega)
      have hw : 0 ≤ weightedSq t Y :=
        D5.S3.Quantum.Semigroups.WuUniformGibbsWeightedCubic.weightedSq_nonneg ht.le Y
      refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) hw) (by positivity)).trans_eq ?_)
      change _ = (16 * weightedSq t Y * ‖K‖ * s ^ (-2 : ℤ)) * g r
      have hpow := pow_multiplicity ‖H‖ r
      dsimp [g]
      linear_combination (s ^ (-2 : ℤ) * weightedSq t Y * ‖K‖) * hpow

end WuRealResolventExpansion
