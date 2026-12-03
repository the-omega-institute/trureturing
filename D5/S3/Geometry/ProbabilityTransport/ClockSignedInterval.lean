/- GID: D5/S3/Geometry/ProbabilityTransport/ClockSignedInterval
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ClockSignedInterval
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact interval verification for one signed paired clock certificate. -/

module

public import D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation
public import D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The active terms for one cell share a rate, so the signed sum has two exponential terms. -/

set_option autoImplicit false

public section

open D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation
open D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability
open D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
open Finset Set

namespace D5.S3.Geometry.ProbabilityTransport.ClockSignedInterval

noncomputable section

private def slopeScore (A B x : ℝ) : ℝ := A * x + B / x

private theorem score_sub (A B : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    slopeScore A B x - slopeScore A B y = (x - y) * (A - B / (x * y)) := by
  unfold slopeScore
  field_simp
  ring

private theorem score_lt_max_critical (A B : ℝ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    ∃ z ∈ Icc l r,
      (z = l ∨ z = r ∨ (A < 0 ∧ B < 0 ∧ z = Real.sqrt (B / A))) ∧
      ∀ x ∈ Icc l r, slopeScore A B x ≤ slopeScore A B z := by
  have hr := hl.trans_le hlr
  by_cases hB : 0 ≤ B
  · have hmax (x : ℝ) (hx : x ∈ Icc l r) :
        slopeScore A B x ≤ max (slopeScore A B l) (slopeScore A B r) := by
      have hxpos := hl.trans_le hx.1
      by_contra! h
      have ha : B / (x*l) < A := by
        by_contra! hn
        have hd := score_sub A B hxpos hl
        have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hn)
        linarith [le_max_left (slopeScore A B l) (slopeScore A B r)]
      have hb : A < B / (x*r) := by
        by_contra! hn
        have hd := score_sub A B hxpos hr
        have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sub_nonneg.mpr hn)
        linarith [le_max_right (slopeScore A B l) (slopeScore A B r)]
      have hab : B / (x*r) ≤ B / (x*l) :=
        div_le_div_of_nonneg_left hB (mul_pos hxpos hl)
          (mul_le_mul_of_nonneg_left hlr hxpos.le)
      exact (ha.trans hb).not_ge hab
    rcases le_total (slopeScore A B l) (slopeScore A B r) with h | h
    · exact ⟨r, ⟨hlr, le_rfl⟩, Or.inr (Or.inl rfl),
        fun x hx => (hmax x hx).trans_eq (max_eq_right h)⟩
    · exact ⟨l, ⟨le_rfl, hlr⟩, Or.inl rfl,
        fun x hx => (hmax x hx).trans_eq (max_eq_left h)⟩
  · have hBneg := lt_of_not_ge hB
    by_cases hA : 0 ≤ A
    · refine ⟨r, ⟨hlr, le_rfl⟩, Or.inr (Or.inl rfl), fun x hx => ?_⟩
      have hxpos := hl.trans_le hx.1
      have hc := div_nonpos_of_nonpos_of_nonneg hBneg.le (mul_pos hxpos hr).le
      exact sub_nonpos.mp ((score_sub A B hxpos hr).trans_le
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sub_nonneg.mpr (hc.trans hA))))
    · have hAneg := lt_of_not_ge hA
      let z := Real.sqrt (B / A)
      have hz : 0 < z := Real.sqrt_pos.2 (div_pos_of_neg_of_neg hBneg hAneg)
      have hzsq : z ^ 2 = B / A := Real.sq_sqrt (div_pos_of_neg_of_neg hBneg hAneg).le
      have hBz : B = A * z^2 := by rw [hzsq, mul_comm, div_mul_cancel₀ _ hAneg.ne]
      by_cases hzr : r ≤ z
      · refine ⟨r, ⟨hlr, le_rfl⟩, Or.inr (Or.inl rfl), fun x hx => ?_⟩
        have hxpos := hl.trans_le hx.1
        have hp : x*r ≤ z^2 := by
          simpa only [pow_two] using
            mul_le_mul (hx.2.trans hzr) hzr hr.le hz.le
        have hc : B / (x*r) ≤ A := (div_le_iff₀ (mul_pos hxpos hr)).2 (by
          rw [hBz]
          exact mul_le_mul_of_nonpos_left hp hAneg.le)
        exact sub_nonpos.mp ((score_sub A B hxpos hr).trans_le
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sub_nonneg.mpr hc)))
      · by_cases hzl : z ≤ l
        · refine ⟨l, ⟨le_rfl, hlr⟩, Or.inl rfl, fun x hx => ?_⟩
          have hxpos := hl.trans_le hx.1
          have hp : z^2 ≤ x*l := by
            simpa only [pow_two] using mul_le_mul (hzl.trans hx.1) hzl hz.le hxpos.le
          have hc : A ≤ B / (x*l) := (le_div_iff₀ (mul_pos hxpos hl)).2 (by
            rw [hBz]
            exact mul_le_mul_of_nonpos_left hp hAneg.le)
          exact sub_nonpos.mp ((score_sub A B hxpos hl).trans_le
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hc)))
        · refine ⟨z, ⟨le_of_not_ge hzl, le_of_not_ge hzr⟩, Or.inr (Or.inr ⟨hAneg,hBneg,rfl⟩),
            fun x hx => ?_⟩
          have hxpos := hl.trans_le hx.1
          have heq : slopeScore A B x - slopeScore A B z = A * (x-z)^2 / x := by
            unfold slopeScore
            rw [hBz]
            field_simp
            ring
          exact sub_nonpos.mp (heq.trans_le (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hAneg.le (sq_nonneg _)) hxpos.le))

/-- The weighted response of one active cell as a function of the shared offset. -/
@[expose] def expScore (A B s u : ℝ) : ℝ :=
  A * Real.exp (s * u) + B * Real.exp (-(s * u))

private theorem exp_score_eq (A B s u : ℝ) :
    expScore A B s u = slopeScore A B (Real.exp (s*u)) := by
  simp [expScore, slopeScore, Real.exp_neg, div_eq_mul_inv]

/-- An endpoint or the negative-coefficient stationary point attains the maximum. -/
theorem exp_score_has_endpoint_or_stationary_max (A B s : ℝ) {l r : ℝ}
    (hs : 0 < s) (hlr : l ≤ r) :
    ∃ u ∈ Icc l r,
      (u = l ∨ u = r ∨ (A < 0 ∧ B < 0 ∧ u = Real.log (B / A) / (2*s))) ∧
      ∀ v ∈ Icc l r, expScore A B s v ≤ expScore A B s u := by
  let toScore (u : ℝ) := Real.exp (s*u)
  have hmon : StrictMono toScore := fun a b hab =>
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hs)
  have hpos (u : ℝ) : 0 < toScore u := Real.exp_pos _
  obtain ⟨x, hx, hcases, hmax⟩ := score_lt_max_critical A B (hpos l) (hmon.monotone hlr)
  have hxpos := (hpos l).trans_le hx.1
  let u := Real.log x / s
  have hu : toScore u = x := by
    change Real.exp (s * (Real.log x / s)) = x
    rw [show s * (Real.log x / s) = Real.log x by field_simp, Real.exp_log hxpos]
  refine ⟨u, ⟨hmon.le_iff_le.mp (hu ▸ hx.1), hmon.le_iff_le.mp (hu ▸ hx.2)⟩, ?_, ?_⟩
  · rcases hcases with h | h | ⟨hA,hB,hx⟩
    · exact Or.inl (hmon.injective (hu.trans h))
    · exact Or.inr (Or.inl (hmon.injective (hu.trans h)))
    · refine Or.inr (Or.inr ⟨hA,hB,?_⟩)
      change Real.log x / s = _
      have hx2 : x ^ 2 = B / A := by rw [hx, Real.sq_sqrt (div_pos_of_neg_of_neg hB hA).le]
      have hlog := congrArg Real.log hx2
      rw [Real.log_pow] at hlog
      push_cast at hlog
      field_simp
      linarith
  · intro v hv
    rw [exp_score_eq, exp_score_eq]
    change slopeScore A B (toScore v) ≤ slopeScore A B (toScore u)
    rw [hu]
    exact hmax _ ⟨hmon.monotone hv.1,hmon.monotone hv.2⟩

/-- The two exponential coefficients from the rows active at this cell. -/
@[expose] def signedParts {I : Type*} [Fintype I] {n : ℕ}
    (rate : Fin n → ℝ) (b : ℝ) (cmd : I → Fin n × Fin 2)
    (w : I → ℝ) (j : Fin n) : ℝ × ℝ :=
  let g := Real.log 2 / Real.sqrt 2
  let q i := pairedCommand rate b (cmd i) * rate j - Real.log 2
  let active := univ.filter fun i => j ≤ (cmd i).1
  (∑ i ∈ active, (g / 2) * w i * Real.exp (q i),
   ∑ i ∈ active, -(g / 2) * w i * Real.exp (-q i))

private theorem signed_aggregation {I : Type*} [Fintype I] {n : ℕ}
    (rate : Fin n → ℝ) (b : ℝ) (cmd : I → Fin n × Fin 2)
    (w : I → ℝ) (j : Fin n) (u : ℝ)
    (hb : 0 < b) (hu : |u| ≤ b) (hpos : ∀ i, 0 < rate i)
    (horder : StrictAnti rate)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i) :
    pairing w (fun i => coeff rate (pairedCommand rate b (cmd i)) u j) =
      (signedParts rate b cmd w j).1 * Real.exp (rate j * u) +
      (signedParts rate b cmd w j).2 * Real.exp (-(rate j * u)) := by
  let g := Real.log 2 / Real.sqrt 2
  let q i := pairedCommand rate b (cmd i) * rate j - Real.log 2
  unfold signedParts
  simp only [pairing, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j ≤ (cmd i).1
  · have harg := active_arg_pos (cmd i).2 hb hu hpos horder h
    rw [coeff, max_eq_right harg.le, Real.sinh_eq]
    have hx : (pairedCommand rate b (cmd i) + u) * rate j - Real.log 2 =
        q i + rate j * u := by dsimp [q]; ring
    rw [hx, neg_add, Real.exp_add, Real.exp_add]
    simp only [ite_eq_left h]
    change w i * (g * ((Real.exp (q i) * Real.exp (rate j * u) -
      Real.exp (-q i) * Real.exp (-(rate j * u))) / 2)) = _
    ring
  · have hz := coeff_eq_zero (cmd i).2 hb hu hpos hgap (lt_of_not_ge h)
    rw [hz]
    simp [h]

/-- A final-rate pair can exclude the entire offset window even when the center fits
at the inflated tolerance. -/
theorem final_pair_strictly_improves_uniform_inflation {n : ℕ} (rate : Fin (n+1) → ℝ) (b : ℝ)
    (hb : 0 < b) (hr : 0 < rate (Fin.last n) ∧ rate (Fin.last n) ≤ 1)
    (hmin : ∀ j, rate (Fin.last n) ≤ rate j)
    (hwindow : ∀ k x, |x| ≤ b → pairedCommand rate b (Fin.last n,k) + x ≤ Real.log 3) :
    let jlast := Fin.last n
    let columns (u : ℝ) (j : Fin (n+1)) (i : Fin 2) :=
      coeff rate (pairedCommand rate b (jlast,i)) u j
    ∃ readings w : Fin 2 → ℝ,
      (∀ u, |u| ≤ b → Separates (columns u) readings w 0) ∧
      Fits (columns 0) readings (2*b) := by
  dsimp only
  let jlast := Fin.last n
  let columns (u : ℝ) (j : Fin (n+1)) (i : Fin 2) :=
    coeff rate (pairedCommand rate b (jlast,i)) u j
  let g := Real.log 2 / Real.sqrt 2
  let h := g * rate jlast * b / 2
  have hpos (j : Fin (n+1)) : 0 < rate j := hr.1.trans_le (hmin j)
  have hh : 0 < h := half_pos (mul_pos (mul_pos gain_positive hr.1) hb)
  have hgain : 0 < g := gain_positive
  let w : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  let readings : Fin 2 → ℝ := fun i => if i = 0 then columns 0 jlast 1 - h else columns 0 jlast 1
  have lower (u : ℝ) (hu : |u| ≤ b) (j : Fin (n+1)) :
      2*h ≤ columns u j 1 - columns u j 0 := by
    let t (i : Fin 2) := (pairedCommand rate b (jlast,i) + u) * rate j - Real.log 2
    have ht₂ : t 1 - t 0 = b * rate j := by
      dsimp [t, pairedCommand]
      norm_num
      ring
    have ht := sub_nonneg.mp (ht₂.symm ▸ mul_nonneg hb.le (hpos j).le)
    have hex := Real.sinh_sub_id_strictMono.monotone ht
    have h₀ (i : Fin 2) : columns u j i = g * Real.sinh (t i) := by
      unfold columns coeff
      have hfirst : activation rate j ≤ activation rate jlast :=
        div_le_div_of_nonneg_left log_positive.le hr.1 (hmin j)
      have hafter : activation rate jlast < pairedCommand rate b (jlast,i) + u := by
        have hi : (0 : ℝ) ≤ i.val := by positivity
        unfold pairedCommand
        dsimp only
        nlinarith [(abs_le.mp hu).1, mul_nonneg hi hb.le]
      have htime := hfirst.trans_lt hafter
      have harg := sub_pos.mpr ((div_lt_iff₀ (hpos j)).mp htime)
      rw [max_eq_right harg.le]
    rw [h₀ 1, h₀ 0, ← mul_sub]
    have hslope : b * rate j ≤ Real.sinh (t 1) - Real.sinh (t 0) := by linarith
    have hj := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (hmin j) hb.le).trans hslope) hgain.le
    dsimp [h]
    nlinarith only [hj]
  refine ⟨readings,w,?_,?_⟩
  · intro u hu j
    change pairing w (columns u j) + 0 * weightNorm w < pairing w readings
    simp [pairing, w,readings, Fin.sum_univ_two]
    linarith [lower u hu j]
  · let p : Fin (n+1) → ℝ := Pi.single jlast 1
    have hp (j : Fin (n+1)) : 0 ≤ p j := by simp [p, Pi.single_apply]; split <;> norm_num
    have hsum : ∑ j, p j = 1 := by simp [p, Pi.single_apply]
    have hweight (i : Fin 2) : weightedReadout (columns 0) p i = columns 0 jlast i := by
      simp [weightedReadout, p, Pi.single_apply, ite_mul]
    have hnext : columns 0 jlast 1 = columns b jlast 0 := by
      have heq : pairedCommand rate b (jlast, (1 : Fin 2)) + 0 =
          pairedCommand rate b (jlast, (0 : Fin 2)) + b := by
        simp [pairedCommand]
        ring
      unfold columns coeff
      rw [heq]
    let singleRate : Fin 1 → ℝ := fun _ => rate jlast
    have singleGap (i j : Fin 1) (hij : i < j) :
        4 * b ≤ activation singleRate j - activation singleRate i := by
      have hi : i = j := Subsingleton.elim _ _
      exact False.elim (hij.ne hi)
    have singleWindow (i : Fin 1) (k : Fin 2) (x : ℝ) (hx : |x| ≤ b) :
        pairedCommand singleRate b (i,k) + x ≤ Real.log 3 := by
      exact hwindow k x hx
    have hupper := (paired_command_bounds hb (fun (_ : Fin 1) => hr)
      singleGap singleWindow).2.2 0 0 0 b 0
      (by simp [abs_of_pos hb]) (by simpa using hb.le)
    change |columns b jlast 0 - columns 0 jlast 0| ≤ 2 * |b-0| at hupper
    rw [← hnext, sub_zero, abs_of_pos hb] at hupper
    have hd := (le_abs_self _).trans hupper
    have hdlo := lower 0 (by simpa using hb.le) jlast
    refine ⟨p,hp,hsum,fun i => ?_⟩
    rw [hweight]
    fin_cases i
    · change |columns 0 jlast 0 - (columns 0 jlast 1 - h)| ≤ 2*b
      apply abs_le.mpr
      constructor <;> linarith
    · simp [readings, hb.le]

/-- Candidate points that can attain the maximum of the signed response. -/
@[expose] def EndpointOrCritical (A B s l r u : ℝ) : Prop :=
  u = l ∨ u = r ∨ (A < 0 ∧ B < 0 ∧ u = Real.log (B / A) / (2*s))

/-- A single witness is valid throughout the interval exactly when it passes every
cell’s attained-maximum candidate. -/
theorem paired_certificate_iff_candidates {I : Type*} [Fintype I] {n : ℕ}
    (rate : Fin n → ℝ) (b : ℝ) (cmd : I → Fin n × Fin 2) (w readings : I → ℝ)
    (τ l r : ℝ) (hl : -b ≤ l) (hr : r ≤ b) (hlr : l ≤ r)
    (hb : 0 < b) (hpos : ∀ i, 0 < rate i)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i) :
    (∀ u ∈ Icc l r,
      Separates (fun j i => coeff rate (pairedCommand rate b (cmd i)) u j) readings w τ) ↔
    ∀ (j : Fin n) u, u ∈ Icc l r →
      EndpointOrCritical (signedParts rate b cmd w j).1
        (signedParts rate b cmd w j).2 (rate j) l r u →
      expScore (signedParts rate b cmd w j).1 (signedParts rate b cmd w j).2 (rate j) u +
        τ * weightNorm w < pairing w readings := by
  have horder : StrictAnti rate := by
    intro i j hij
    by_contra! hle
    have hact : activation rate j ≤ activation rate i :=
      div_le_div_of_nonneg_left log_positive.le (hpos i) hle
    linarith [hgap i j hij]
  have hbound (u : ℝ) (hu : u ∈ Icc l r) : |u| ≤ b :=
    abs_le.mpr ⟨hl.trans hu.1, hu.2.trans hr⟩
  constructor
  · intro h j u hu _
    have hcell := h u hu j
    rw [signed_aggregation rate b cmd w j u hb (hbound u hu) hpos horder hgap] at hcell
    exact hcell
  · intro h u hu j
    let A := (signedParts rate b cmd w j).1
    let B := (signedParts rate b cmd w j).2
    obtain ⟨z, hz, hzcase, hmax⟩ :=
      exp_score_has_endpoint_or_stationary_max A B (rate j) (hpos j) hlr
    change pairing w _ + τ * weightNorm w < pairing w readings
    rw [signed_aggregation rate b cmd w j u hb (hbound u hu) hpos horder hgap]
    exact (add_le_add_left (hmax u hu) _).trans_lt (h j z hz hzcase)


end

end D5.S3.Geometry.ProbabilityTransport.ClockSignedInterval
