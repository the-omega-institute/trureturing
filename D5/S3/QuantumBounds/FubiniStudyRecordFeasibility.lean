/- GID: D5/S3/QuantumBounds/FubiniStudyRecordFeasibility
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/FubiniStudyRecordFeasibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A unique scalar cutoff decides simultaneous overlap budgets for finitely many records. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

open scoped BigOperators ComplexConjugate

namespace D5.S3.QuantumBounds.FubiniStudyRecordFeasibility

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem inner_weighted_sum_left (w : ι → ℝ) (v : ι → E) (y : E) :
    inner ℂ (∑ i, (w i : ℂ) • v i) y = ∑ i, (w i : ℂ) * inner ℂ (v i) y := by
  simp only [sum_inner, inner_smul_left, Complex.conj_ofReal]

private def recordGram [DecidableEq ι] (γ : ℝ) (i j : ι) : ℝ :=
  (if i = j then 1 - γ else 0) + γ

private theorem sum_mul_recordGram [DecidableEq ι] (γ : ℝ) (w : ι → ℝ) (j : ι) :
    ∑ i, w i * recordGram γ i j = (1 - γ) * w j + γ * ∑ i, w i := by
  simp only [recordGram, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
  ring

private theorem sum_weighted_record_rows (γ : ℝ) (w : ι → ℝ) :
    (∑ j, w j * ((1 - γ) * w j + γ * ∑ i, w i)) =
      (1 - γ) * (∑ i, w i ^ 2) + γ * (∑ i, w i) ^ 2 := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← Finset.sum_mul]
    ring

/-- Nonnegative weighted anchor overlaps are bounded by the uniform cap on distinct record
overlaps. The records and the anchor are unit vectors in a complex inner product space. -/
theorem weighted_record_overlap_bound (γ : ℝ) (c w : ι → ℝ) (a : E) (v : ι → E)
    (ha : ‖a‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 ≤ c i)
    (hbudget : ∀ i, c i ≤ ‖inner ℂ a (v i)‖) (hw : ∀ i, 0 ≤ w i)
    (hcap : ∀ i j, i ≠ j → ‖inner ℂ (v i) (v j)‖ ≤ γ) :
    (∑ i, c i * w i) ^ 2 ≤ (1 - γ) * (∑ i, w i ^ 2) + γ * (∑ i, w i) ^ 2 := by
  classical
  choose phase hphase halign using fun i =>
    Complex.exists_norm_eq_mul_self (inner ℂ a (v i))
  let u (i : ι) := phase i • v i
  let x := ∑ i, (w i : ℂ) • u i
  have hanchor : inner ℂ a x = ((∑ i, w i * ‖inner ℂ a (v i)‖ : ℝ) : ℂ) := by
    simp only [x, inner_sum, inner_smul_right, u, ← halign, Complex.ofReal_sum,
      Complex.ofReal_mul]
  have hlinear : ∑ i, c i * w i ≤ ‖x‖ := by
    calc
      _ ≤ ∑ i, w i * ‖inner ℂ a (v i)‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_comm (c i)]
        exact mul_le_mul_of_nonneg_left (hbudget i) (hw i)
      _ = ‖inner ℂ a x‖ := by
        rw [hanchor, Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ =>
          mul_nonneg (hw i) (norm_nonneg _))]
      _ ≤ ‖x‖ := by simpa only [ha, one_mul] using norm_inner_le_norm a x
  have hpair (i j : ι) : (inner ℂ (u i) (u j)).re ≤ recordGram γ i j := by
    have hnorm : ‖inner ℂ (u i) (u j)‖ = ‖inner ℂ (v i) (v j)‖ := by
      simp [u, inner_smul_left, inner_smul_right, hphase]
    refine (Complex.re_le_norm _).trans ?_
    rw [hnorm]
    by_cases hij : i = j
    · subst j
      simp [recordGram, inner_self_eq_norm_sq_to_K, hv]
    · simpa [recordGram, hij] using hcap i j hij
  have hnonneg : 0 ≤ ∑ i, c i * w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hw i)
  -- Expand the squared norm of the weighted sum of the phase-aligned records.
  calc
    _ ≤ ‖x‖ ^ 2 := by gcongr
    _ = ∑ j, ∑ i, w i * (w j * (inner ℂ (u i) (u j)).re) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), show inner ℂ x x =
        ∑ j, inner ℂ x ((w j : ℂ) • u j) from inner_sum _ _ _]
      change (∑ j, inner ℂ x ((w j : ℂ) • u j)).re = _
      simp only [x, inner_weighted_sum_left, inner_smul_right, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ j, ∑ i, w i * (w j * recordGram γ i j) := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpair i j) (hw j)) (hw i)
    _ = ∑ j, w j * ((1 - γ) * w j + γ * ∑ i, w i) := by
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [← sum_mul_recordGram γ w j, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := sum_weighted_record_rows γ w

private theorem exists_unique_cutoff (γ : ℝ) (c : ι → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) :
    ∃! t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - γ) * t = γ * ∑ i, max (c i - t) 0 := by
  let f (t : ℝ) := (1 - γ) * t - γ * ∑ i, max (c i - t) 0
  have hd : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hcont : Continuous f := by
    unfold f
    exact (continuous_const.mul continuous_id).sub (continuous_const.mul
      (continuous_finsetSum _ fun i _ => (continuous_const.sub continuous_id).max
        continuous_const))
  have hstrict : StrictMono f := by
    intro s t hst
    have hsum : ∑ i, max (c i - t) 0 ≤ ∑ i, max (c i - s) 0 :=
      Finset.sum_le_sum fun i _ => max_le_max (sub_le_sub_left hst.le _) le_rfl
    exact (sub_lt_sub_right (mul_lt_mul_of_pos_left hst hd) _).trans_le
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hsum hγ₀) _)
  have hzero : f 0 ≤ 0 := by
    simp only [f, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg hγ₀ (Finset.sum_nonneg fun i _ => le_max_right _ _)
  have hone : 0 ≤ f 1 := by
    simp [f, max_eq_right (sub_nonpos.mpr (hc _).2), hd.le]
  obtain ⟨t, ht, hft⟩ :=
    intermediate_value_Icc zero_le_one hcont.continuousOn ⟨hzero, hone⟩
  refine ⟨t, ⟨ht, sub_eq_zero.mp hft⟩, ?_⟩
  intro s hs
  exact hstrict.injective ((sub_eq_zero.mpr hs.2).trans hft.symm)

private theorem exists_euclidean_recordGram {n : ℕ} (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ v : Fin n → EuclideanSpace ℂ (Fin (max 1 n)),
      ∀ i j, inner ℂ (v i) (v j) = (recordGram γ i j : ℂ) := by
  let m := max 1 n
  have hm : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n))
  let coord (i : Fin n) : Fin m := ⟨i.val, i.isLt.trans_le (le_max_right 1 n)⟩
  have hcoord : Function.Injective coord := fun _ _ h =>
    Fin.ext (congrArg (fun k : Fin m => k.val) h)
  let e (i : Fin n) := EuclideanSpace.single (coord i) (1 : ℂ)
  let ones : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun _ => (1 : ℂ))
  let α := Real.sqrt (1 - γ)
  -- The constant coordinate shift supplies the common off-diagonal overlap.
  let β := (Real.sqrt (1 - γ + (m : ℝ) * γ) - α) / (m : ℝ)
  have hα : α ^ 2 = 1 - γ := Real.sq_sqrt (sub_nonneg.mpr hγ₁.le)
  have hsqrt : (α + (m : ℝ) * β) ^ 2 = 1 - γ + (m : ℝ) * γ := by
    have hsum : α + (m : ℝ) * β = Real.sqrt (1 - γ + (m : ℝ) * γ) := by
      dsimp [β]
      field_simp [hm.ne']
      ring
    rw [hsum, Real.sq_sqrt (add_nonneg (sub_nonneg.mpr hγ₁.le) (mul_nonneg hm.le hγ₀))]
  have hβ : 2 * α * β + (m : ℝ) * β ^ 2 = γ := by
    apply mul_left_cancel₀ hm.ne'
    calc
      (m : ℝ) * (2 * α * β + (m : ℝ) * β ^ 2) = (α + (m : ℝ) * β) ^ 2 - α ^ 2 := by ring
      _ = (m : ℝ) * γ := by rw [hsqrt, hα]; ring
  have hee (i j : Fin n) : inner ℂ (e i) (e j) = if i = j then 1 else 0 := by
    simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply, hcoord.eq_iff]
  have heo (i : Fin n) : inner ℂ (e i) ones = 1 := by
    simp [e, ones, EuclideanSpace.inner_single_left]
  have hoe (i : Fin n) : inner ℂ ones (e i) = 1 := by
    simp [e, ones, EuclideanSpace.inner_single_right]
  have hoo : inner ℂ ones ones = (m : ℂ) := by
    rw [PiLp.inner_apply]
    simp [ones]
  refine ⟨fun i => (α : ℂ) • e i + (β : ℂ) • ones, ?_⟩
  intro i j
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hee, heo, hoe, hoo, mul_one, recordGram]
  rw [Complex.ofReal_add]
  have hαC : (α : ℂ) ^ 2 = ((1 - γ : ℝ) : ℂ) := by exact_mod_cast hα
  have hβC : 2 * (α : ℂ) * (β : ℂ) + (m : ℂ) * (β : ℂ) ^ 2 = (γ : ℂ) := by
    exact_mod_cast hβ
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij, ← hαC, ← hβC]
    ring
  · rw [ite_eq_right hij, ite_eq_right hij, Complex.ofReal_zero, ← hβC]
    ring

/-- A unique cutoff determines the exact simultaneous feasibility criterion for nonuniform
anchor overlap budgets. The construction uses one coordinate per record and an ambient
dimension of one when the family is empty. -/
theorem record_overlap_feasibility {n : ℕ} (γ : ℝ) (c : Fin n → ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) :
    ∃! t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - γ) * t = γ * ∑ i, max (c i - t) 0 ∧
      ((∑ i, c i * (max (c i - t) 0 / (1 - γ))) ≤ 1 ↔
        ∃ (a : EuclideanSpace ℂ (Fin (max 1 n)))
          (v : Fin n → EuclideanSpace ℂ (Fin (max 1 n))),
          ‖a‖ = 1 ∧ (∀ i, ‖v i‖ = 1) ∧ (∀ i, c i ≤ ‖inner ℂ a (v i)‖) ∧
          ∀ i j, i ≠ j → ‖inner ℂ (v i) (v j)‖ ≤ γ) := by
  obtain ⟨t, ⟨ht, hcutoff⟩, hunique⟩ := exists_unique_cutoff γ c hγ₀ hγ₁ hc
  refine ⟨t, ⟨ht, hcutoff, ?_⟩, fun s hs => hunique s ⟨hs.1, hs.2.1⟩⟩
  let w (i : Fin n) := max (c i - t) 0 / (1 - γ)
  let Q := ∑ i, c i * w i
  change Q ≤ 1 ↔ _
  have hd : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hw (i : Fin n) : 0 ≤ w i := div_nonneg (le_max_right _ _) hd.le
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_nonneg (hc i).1 (hw i)
  have hlevel : γ * ∑ i, w i = t := by
    simp only [w, ← Finset.sum_div, ← mul_div_assoc, ← hcutoff]
    exact mul_div_cancel_left₀ t hd.ne'
  -- The Gram row sums recover the clipped overlap levels.
  have hrow (j : Fin n) : (1 - γ) * w j + γ * ∑ i, w i = max (c j) t := by
    rw [hlevel, mul_comm (1 - γ), show w j * (1 - γ) = max (c j - t) 0 from
      div_mul_cancel₀ _ hd.ne', ← max_add_add_right]
    simp
  have hterm (j : Fin n) : w j * max (c j) t = c j * w j := by
    by_cases hj : t ≤ c j
    · rw [max_eq_left hj, mul_comm]
    · simp [w, max_eq_right (sub_nonpos.mpr (le_of_not_ge hj))]
  constructor
  · intro hQle
    obtain ⟨v, hgram⟩ := exists_euclidean_recordGram (n := n) γ hγ₀ hγ₁
    have hv (i : Fin n) : ‖v i‖ = 1 := by
      have hself := congrArg (RCLike.re (K := ℂ) ·) (hgram i i)
      rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at hself
      rcases (by simpa [recordGram] using hself : ‖v i‖ = 1 ∨ ‖v i‖ = -1) with h | h
      · exact h
      · linarith [norm_nonneg (v i)]
    have hcap (i j : Fin n) (hij : i ≠ j) : ‖inner ℂ (v i) (v j)‖ ≤ γ := by
      rw [hgram]
      simp [recordGram, hij, abs_of_nonneg hγ₀]
    let x := ∑ i, (w i : ℂ) • v i
    have hxv (j : Fin n) : inner ℂ x (v j) = (max (c j) t : ℝ) := by
      simp only [x, inner_weighted_sum_left, hgram, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, sum_mul_recordGram, hrow]
    have hx : ‖x‖ ^ 2 = Q := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),
        show inner ℂ x x = ∑ j, inner ℂ x ((w j : ℂ) • v j) from inner_sum _ _ _]
      change (∑ j, inner ℂ x ((w j : ℂ) • v j)).re = _
      simp only [inner_smul_right, hxv, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.ofReal_re, hterm, Q]
    by_cases hQzero : Q = 0
    · have hxzero : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x])
      let a := EuclideanSpace.single
        (⟨0, Nat.zero_lt_one.trans_le (le_max_left 1 n)⟩ : Fin (max 1 n)) (1 : ℂ)
      refine ⟨a, v, by simp [a, PiLp.norm_single], hv, ?_, hcap⟩
      intro j
      have hz := congrArg Complex.re (hxv j)
      simp [hxzero] at hz
      exact ((le_max_left (c j) t).trans_eq hz.symm).trans (norm_nonneg _)
    · have hnorm : 0 < ‖x‖ := by
        exact lt_of_le_of_ne (norm_nonneg _) (fun h => hQzero (by simpa [← h] using hx.symm))
      have hnorm_le : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
      have hinv : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hnorm).2 hnorm_le
      refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, v, ?_, hv, ?_, hcap⟩
      · rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
          inv_mul_cancel₀ hnorm.ne']
      · intro j
        rw [inner_smul_left, Complex.conj_ofReal, hxv, norm_mul,
          Complex.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
          Complex.norm_of_nonneg ((hc j).1.trans (le_max_left _ _))]
        exact (le_max_left _ _).trans (le_mul_of_one_le_left
          ((hc j).1.trans (le_max_left _ _)) hinv)
  · rintro ⟨a, v, ha, hv, hbudget, hcap⟩
    have hbound := weighted_record_overlap_bound γ c w a v ha hv (fun i => (hc i).1)
      hbudget hw hcap
    have hquad : (1 - γ) * (∑ i, w i ^ 2) + γ * (∑ i, w i) ^ 2 = Q := by
      calc
        _ = ∑ j, w j * ((1 - γ) * w j + γ * ∑ i, w i) := (sum_weighted_record_rows γ w).symm
        _ = Q := by simp only [hrow, hterm, Q]
    rw [hquad] at hbound
    exact le_of_not_gt fun h => (not_lt_of_ge hbound) (by nlinarith)

#print axioms weighted_record_overlap_bound
#print axioms record_overlap_feasibility

end D5.S3.QuantumBounds.FubiniStudyRecordFeasibility
