/- GID: D5/S3/Quantum/Semigroups/WuRealWeightedResolvent
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuRealWeightedResolvent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted real-shift bounds for physical resolvent words and a paired cubic tail estimate. -/

import D5.S3.Quantum.Semigroups.WuClosedResolventCycles

/-! Real-shift bounds for one full ordered word with two marked insertions. -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator

namespace D5.S3.Quantum.Semigroups.WuRealWeightedResolvent

open WuCubicOperatorBridge (Mat)
open WuUniformGibbsWeightedCubic (Q Block block hsSq lowVisit weightedSq M relativeRoot scaleEntry)
open WuClosedResolventCycles (lowCount cycleBlocks weighted_cycle_block_product_le
  coldScalar resolventWord resolventCycleTerm trace_resolventWord_eq_sum)
open private norm_trace_block_le from D5.S3.Quantum.Semigroups.WuClosedResolventCycles

/-- A single ordered cycle, with the operator norm of each unmarked insertion. -/
theorem weighted_cycle_trace_individual_le {n : ℕ} (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (c : Fin n → Q)
    (A : Fin n → Mat) (Y : Mat) {a b : Fin n} (hab : a ≠ b)
    (ha : A a = Y) (hb : A b = Y) :
    t ^ lowCount c * ‖(cycleBlocks A c).trace‖ ≤
      2 * (weightedSq t Y * ∏ k ∈ (Finset.univ.erase a).erase b, ‖A k‖) := by
  have hprod : ‖cycleBlocks A c‖ ≤ ∏ k, ‖block (A k) (c k) (c (finRotate n k))‖ := by
    change ‖(List.ofFn fun k => block (A k) (c k) (c (finRotate n k))).prod‖ ≤ _
    exact (List.norm_prod_le _).trans_eq (by rw [← List.ofFn_comp', List.prod_ofFn])
  calc
    _ ≤ t ^ lowCount c * (2 * ‖cycleBlocks A c‖) :=
      mul_le_mul_of_nonneg_left (norm_trace_block_le _) (pow_nonneg ht _)
    _ = 2 * (t ^ lowCount c * ‖cycleBlocks A c‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hprod (pow_nonneg ht _)).trans
        (weighted_cycle_block_product_le hn ht ht1 c A Y hab ha hb)) (by norm_num)

private def realResolventScalar (t s : ℝ) (i : Q) : ℝ :=
  (s + (if i = 0 then t else 1))⁻¹

/-- The ordered physical word with the same real shift at every resolvent slot. -/
def realResolventWord {n : ℕ} (t s : ℝ) (A : Fin n → Mat) : Mat :=
  let R := ((s : ℂ) • (1 : Mat) + M t 1)⁻¹
  R * (List.ofFn fun k => M t (A k) * R).prod

private theorem coldScalar_realResolventScalar {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    coldScalar (fun i => (realResolventScalar t s i : ℂ)) =
      ((s : ℂ) • (1 : Mat) + M t 1)⁻¹ := by
  have hbase : M t (1 : Mat) = coldScalar (fun i => if i = 0 then (t : ℂ) else 1) := by
    rw [M, mul_one, relativeRoot, Matrix.diagonal_mul_diagonal]
    unfold coldScalar
    apply congrArg Matrix.diagonal
    funext o
    by_cases ho : o.2 = 0
    · simp only [scaleEntry, ho, ite_true]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
    · simp [scaleEntry, ho]
  have hshift : (s : ℂ) • (1 : Mat) + M t 1 =
      coldScalar (fun i => ((s + (if i = 0 then t else 1) : ℝ) : ℂ)) := by
    rw [hbase]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i.2 = 0 <;>
        simp [coldScalar, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hi]
    · simp [coldScalar, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, hij]
  symm
  apply Matrix.inv_eq_right_inv
  simp only [hshift, coldScalar, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext o
  have hpos : 0 < s + (if o.2 = 0 then t else 1) := by split <;> positivity
  have hne : ((s + (if o.2 = 0 then t else 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  rw [realResolventScalar, Complex.ofReal_inv, mul_inv_cancel₀ hne]

private theorem realResolventScalar_nonneg {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (i : Q) :
    0 ≤ realResolventScalar t s i := by
  unfold realResolventScalar
  split <;> positivity

private theorem realResolventScalar_le {t s d : ℝ} (hd : 0 < d)
    (hdt : d ≤ s + t) (hd1 : d ≤ s + 1) (i : Q) :
    realResolventScalar t s i ≤ d⁻¹ := by
  have h : d ≤ s + (if i = 0 then t else 1) := by split <;> assumption
  exact (inv_le_inv₀ (hd.trans_le h) hd).2 h

private theorem norm_realResolventCycleTerm {n : ℕ} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (A : Fin (n + 1) → Mat) (c : Fin (n + 1) → Q) :
    ‖resolventCycleTerm t (fun i => (realResolventScalar t s i : ℂ)) A c‖ =
      (realResolventScalar t s (c 0) * ∏ k, realResolventScalar t s (c k)) *
        (t ^ lowCount c * ‖(cycleBlocks A c).trace‖) := by
  have hr (i : Q) : ‖(realResolventScalar t s i : ℂ)‖ = realResolventScalar t s i := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (realResolventScalar_nonneg ht hs i)]
  have hpow : ‖(↑(t ^ lowCount c : ℝ) : ℂ)‖ = t ^ lowCount c := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht _)]
  simp only [resolventCycleTerm, norm_mul, norm_prod, hr, hpow, mul_assoc]

private theorem norm_trace_le_of_cycle_bounds {n : ℕ} {t s u C : ℝ}
    (ht : 0 < t) (hs : 0 ≤ s) (hu : 0 ≤ u) (A : Fin (n + 1) → Mat)
    (hC : ∀ c, u * ‖resolventCycleTerm t (fun i => (realResolventScalar t s i : ℂ)) A c‖ ≤ C) :
    u * ‖(realResolventWord t s A).trace‖ ≤ (2 : ℝ) ^ (n + 1) * C := by
  simp only [realResolventWord, ← coldScalar_realResolventScalar ht hs]
  change u * ‖(resolventWord t (fun i => (realResolventScalar t s i : ℂ)) A).trace‖ ≤ _
  rw [trace_resolventWord_eq_sum ht.le]
  calc
    _ ≤ u * ∑ c, ‖resolventCycleTerm t (fun i => (realResolventScalar t s i : ℂ)) A c‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hu
    _ ≤ ∑ _c : Fin (n + 1) → Q, C := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => hC c
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem sandwich_resolvent_product_le {n : ℕ} {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (c : Fin n → Q) :
    t ^ lowCount c * (∏ k, realResolventScalar t s (c k)) ≤
      (t / (s + t)) ^ lowCount c := by
  have h (i : Q) : t ^ lowVisit i * realResolventScalar t s i ≤
      (t / (s + t)) ^ lowVisit i := by
    by_cases hi : i = 0
    · simp [realResolventScalar, lowVisit, hi, div_eq_mul_inv]
    · simp only [realResolventScalar, lowVisit, hi, ite_false, pow_zero, one_mul]
      exact (inv_le_one₀ (by positivity : 0 < s + 1)).2 (by linarith)
  rw [lowCount, ← Finset.prod_pow_eq_pow_sum Finset.univ (fun k => lowVisit (c k)) t,
    ← Finset.prod_pow_eq_pow_sum Finset.univ (fun k => lowVisit (c k)) (t / (s + t)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀
    (fun k _ => mul_nonneg (pow_nonneg ht _) (realResolventScalar_nonneg ht hs _))
    (fun k _ => h (c k))

private theorem scaled_weightedSq_le {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (Y : Mat) :
    s ^ 3 * weightedSq (t / (s + t)) Y ≤ weightedSq t Y := by
  have hmul : s * (t / (s + t)) ≤ t := by
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < s + t by positivity)]
    nlinarith only [sq_nonneg t]
  have hs2 : s ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hs hs1 2
  have hs3 : s ^ 3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hs hs1 3
  have hcross : s ^ 3 * (t / (s + t)) ≤ t := by
    calc
      _ = s ^ 2 * (s * (t / (s + t))) := by ring
      _ ≤ 1 * t := mul_le_mul hs2 hmul (by positivity) zero_le_one
      _ = t := one_mul t
  have hlow : s ^ 3 * (t / (s + t)) ^ 3 ≤ t ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hmul 3
  have hhs (B : Block) : 0 ≤ hsSq B :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [weightedSq, mul_add, ← mul_assoc]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hlow (hhs _))
      (mul_le_mul_of_nonneg_right hcross ((hhs _).trans (le_max_left _ _))))
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs3 (hhs (block Y 1 1)))

/-- The full ordered trace on the small-shift interval, including the returning
resolvent and the original physical weight. The insertions may be complex. -/
theorem norm_trace_realResolventWord_small {n : ℕ} (hn : 3 ≤ n)
    {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (A : Fin n → Mat) (Y : Mat) {a b : Fin n} (hab : a ≠ b)
    (ha : A a = Y) (hb : A b = Y) :
    s ^ 3 * ‖(realResolventWord t s A).trace‖ ≤
      (2 : ℝ) ^ (n + 1) * (s + t)⁻¹ * weightedSq t Y *
        (∏ k ∈ (Finset.univ.erase a).erase b, ‖A k‖) := by
  cases n with
  | zero => omega
  | succ m =>
    let P := ∏ k ∈ (Finset.univ.erase a).erase b, ‖A k‖
    have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
    let ρ := t / (s + t)
    have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hst : 0 < s + t := by positivity
    have hρ1 : ρ ≤ 1 := (div_le_iff₀ hst).2 (by linarith)
    have hterm (c : Fin (m + 1) → Q) :
        s ^ 3 * ‖resolventCycleTerm t (fun i => (realResolventScalar t s i : ℂ)) A c‖ ≤
          (s + t)⁻¹ * (2 * (weightedSq t Y * P)) := by
      have hcycle := (mul_le_mul_of_nonneg_right
        (sandwich_resolvent_product_le ht.le hs c) (norm_nonneg (cycleBlocks A c).trace)).trans
        (weighted_cycle_trace_individual_le hn hρ hρ1 c A Y hab ha hb)
      have hscaled :
          s ^ 3 * ((t ^ lowCount c * ∏ k, realResolventScalar t s (c k)) *
            ‖(cycleBlocks A c).trace‖) ≤ 2 * (weightedSq t Y * P) := by
        calc
          _ ≤ s ^ 3 * (2 * (weightedSq ρ Y * P)) :=
            mul_le_mul_of_nonneg_left hcycle (pow_nonneg hs _)
          _ = 2 * ((s ^ 3 * weightedSq ρ Y) * P) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (scaled_weightedSq_le ht hs hs1 Y) hP) (by norm_num)
      have hprod₀ : 0 ≤ ∏ k, realResolventScalar t s (c k) :=
        Finset.prod_nonneg fun k _ => realResolventScalar_nonneg ht.le hs (c k)
      rw [norm_realResolventCycleTerm ht.le hs]
      calc
        _ = realResolventScalar t s (c 0) *
            (s ^ 3 * ((t ^ lowCount c * ∏ k, realResolventScalar t s (c k)) *
              ‖(cycleBlocks A c).trace‖)) := by ring
        _ ≤ _ := mul_le_mul (realResolventScalar_le hst le_rfl (by linarith) _) hscaled
          (mul_nonneg (pow_nonneg hs _) (mul_nonneg (mul_nonneg (pow_nonneg ht.le _) hprod₀)
            (norm_nonneg _))) (inv_nonneg.mpr hst.le)
    calc
      _ ≤ (2 : ℝ) ^ (m + 1) * ((s + t)⁻¹ * (2 * (weightedSq t Y * P))) :=
        norm_trace_le_of_cycle_bounds ht hs (pow_nonneg hs _) A hterm
      _ = _ := by
        change _ = (2 : ℝ) ^ ((m + 1) + 1) * (s + t)⁻¹ * weightedSq t Y * P
        rw [pow_succ (2 : ℝ) (m + 1)]
        ring

/-- The `n + 1` resolvents give the integer power `s ^ (2 - n)` after scaling. -/
theorem norm_trace_realResolventWord_large {n : ℕ} (hn : 3 ≤ n)
    {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 1 ≤ s)
    (A : Fin n → Mat) (Y : Mat) {a b : Fin n} (hab : a ≠ b)
    (ha : A a = Y) (hb : A b = Y) :
    s ^ 3 * ‖(realResolventWord t s A).trace‖ ≤
      (2 : ℝ) ^ (n + 1) * s ^ (2 - (n : ℤ)) * weightedSq t Y *
        (∏ k ∈ (Finset.univ.erase a).erase b, ‖A k‖) := by
  cases n with
  | zero => omega
  | succ m =>
    let P := ∏ k ∈ (Finset.univ.erase a).erase b, ‖A k‖
    have hspos : 0 < s := zero_lt_one.trans_le hs
    have hpow : s ^ (3 : ℕ) * (s⁻¹) ^ ((m + 1) + 1) = s ^ (2 - ((m + 1 : ℕ) : ℤ)) := by
      calc
        _ = s ^ (((3 : ℕ) : ℤ) - ((m + 1 + 1 : ℕ) : ℤ)) := by
          rw [zpow_natCast_sub_natCast₀ hspos.ne', inv_pow, div_eq_mul_inv]
        _ = _ := congrArg (fun k : ℤ => s ^ k) (by omega)
    have hr (i : Q) : realResolventScalar t s i ≤ s⁻¹ :=
      realResolventScalar_le hspos (by linarith) (by linarith) i
    have hterm (c : Fin (m + 1) → Q) :
        s ^ 3 * ‖resolventCycleTerm t (fun i => (realResolventScalar t s i : ℂ)) A c‖ ≤
          s ^ (2 - ((m + 1 : ℕ) : ℤ)) * (2 * (weightedSq t Y * P)) := by
      have hprod : (∏ k, realResolventScalar t s (c k)) ≤ (s⁻¹) ^ (m + 1) := by
        calc
          _ ≤ ∏ _k : Fin (m + 1), s⁻¹ := Finset.prod_le_prod₀
            (fun k _ => realResolventScalar_nonneg ht.le hspos.le (c k)) (fun k _ => hr (c k))
          _ = _ := Fin.prod_const _ _
      have hcoef : realResolventScalar t s (c 0) * (∏ k, realResolventScalar t s (c k)) ≤
          (s⁻¹) ^ ((m + 1) + 1) := by
        rw [pow_succ']
        exact mul_le_mul (hr _) hprod
          (Finset.prod_nonneg fun k _ => realResolventScalar_nonneg ht.le hspos.le (c k))
          (inv_nonneg.mpr hspos.le)
      have hcycle := weighted_cycle_trace_individual_le hn ht.le ht1 c A Y hab ha hb
      rw [norm_realResolventCycleTerm ht.le hspos.le]
      calc
        _ ≤ s ^ 3 * ((s⁻¹) ^ ((m + 1) + 1) * (2 * (weightedSq t Y * P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hcoef hcycle (by positivity) (by positivity))
            (pow_nonneg hspos.le _)
        _ = _ := by rw [← mul_assoc, hpow]
    calc
      _ ≤ (2 : ℝ) ^ (m + 1) * (s ^ (2 - ((m + 1 : ℕ) : ℤ)) * (2 * (weightedSq t Y * P))) :=
        norm_trace_le_of_cycle_bounds ht hspos.le (pow_nonneg hspos.le _) A hterm
      _ = _ := by
        change _ = (2 : ℝ) ^ ((m + 1) + 1) * s ^ (2 - ((m + 1 : ℕ) : ℤ)) *
          weightedSq t Y * P
        rw [pow_succ (2 : ℝ) (m + 1)]
        ring

/-- The four-resolvent cubic pairing, after factoring out its sandwich power. -/
theorem abs_pairedCubicScalar_le {s : ℝ} (hs : 1 ≤ s) (a : Fin 4 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    |(s + 1)⁻¹ - s ^ 3 * (∏ i, (s + a i)⁻¹)| ≤ 4 / s ^ 2 := by
  have hspos : 0 < s := zero_lt_one.trans_le hs
  let v := s * (s + 1)⁻¹
  let f (i : Fin 4) := s * (s + a i)⁻¹
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hf0 (i : Fin 4) : 0 ≤ f i :=
    mul_nonneg hspos.le (inv_nonneg.mpr (add_nonneg hspos.le (ha i)))
  have hvf (i : Fin 4) : v ≤ f i := by
    change s * (s + 1)⁻¹ ≤ s * (s + a i)⁻¹
    apply mul_le_mul_of_nonneg_left _ hspos.le
    have hpos : 0 < s + a i := add_pos_of_pos_of_nonneg hspos (ha i)
    exact (inv_le_inv₀ (by positivity : 0 < s + 1) hpos).2
      (add_le_add_right (ha1 i) s)
  have hf1 (i : Fin 4) : f i ≤ 1 := by
    change s * (s + a i)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_iff₀ (add_pos_of_pos_of_nonneg hspos (ha i)), one_mul]
    exact le_add_of_nonneg_right (ha i)
  have hv1 : v ≤ 1 := (hvf 0).trans (hf1 0)
  have hp : v ^ 4 ≤ ∏ i, f i := by
    rw [← Fin.prod_const 4 v]
    exact Finset.prod_le_prod₀ (fun _ _ => hv0) (fun i _ => hvf i)
  have hp1 : (∏ i, f i) ≤ 1 := by
    calc
      _ ≤ ∏ _i : Fin 4, (1 : ℝ) := Finset.prod_le_prod₀ (fun i _ => hf0 i) (fun i _ => hf1 i)
      _ = _ := by simp
  have hvpow (j : ℕ) : v ^ j ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hv0 hv1 j
  have h4v : v ^ 4 ≤ v := by
    rw [pow_succ v 3]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hvpow 3) hv0
  have hdef : 1 - v = (s + 1)⁻¹ := by
    dsimp [v]
    field_simp [show s + 1 ≠ 0 by positivity] <;> ring
  have h4 : 1 - v ^ 4 ≤ 4 * s⁻¹ := by
    calc
      _ = (1 - v) * (1 + v + v ^ 2 + v ^ 3) := by ring
      _ ≤ (1 - v) * 4 :=
        mul_le_mul_of_nonneg_left (by linarith [hvpow 2, hvpow 3]) (sub_nonneg.mpr hv1)
      _ ≤ _ := by
        rw [hdef, mul_comm (4 : ℝ)]
        exact mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ (by positivity : 0 < s + 1) hspos).2 (by linarith)) (by norm_num)
  have habs : |v - ∏ i, f i| ≤ 4 * s⁻¹ := by
    rw [abs_le]
    constructor <;> linarith
  have hfactor : s * ((s + 1)⁻¹ - s ^ 3 * (∏ i, (s + a i)⁻¹)) = v - ∏ i, f i := by
    dsimp [v, f]
    rw [Finset.prod_mul_distrib, Fin.prod_const]
    ring
  rw [← hfactor, abs_mul, abs_of_nonneg hspos.le] at habs
  calc
    _ ≤ (4 * s⁻¹) / s := (le_div_iff₀ hspos).2 (by simpa only [mul_comm s] using habs)
    _ = 4 * (s⁻¹) ^ 2 := by rw [div_eq_mul_inv, pow_two, mul_assoc]
    _ = _ := by rw [inv_pow, div_eq_mul_inv]

end D5.S3.Quantum.Semigroups.WuRealWeightedResolvent
