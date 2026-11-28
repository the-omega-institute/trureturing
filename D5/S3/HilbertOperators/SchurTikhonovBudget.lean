/- GID: D5/S3/HilbertOperators/SchurTikhonovBudget
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/SchurTikhonovBudget
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The positive regularization path realizes every positive Schur norm budget. -/

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import OmegaBuild.Commands

/-! The regularized Gram equation and norm-constrained Schur minimization. -/

compile_only_with_mathlib

open RCLike Set Filter
open scoped NNReal Topology

namespace D5.S3.HilbertOperators.SchurTikhonovBudget

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private noncomputable def shift (T : E →L[𝕜] F) (a : ℝ) : E →L[𝕜] E :=
  T.adjoint ∘L T + (a : 𝕜) • ContinuousLinearMap.id 𝕜 E

private theorem shift_inner (T : E →L[𝕜] F) (a : ℝ) (x : E) :
    re (inner 𝕜 (shift T a x) x) = ‖T x‖ ^ 2 + a * ‖x‖ ^ 2 := by
  simp [shift, inner_add_left, T.adjoint_inner_left, inner_smul_left,
    conj_ofReal]

private theorem shift_bijective (T : E →L[𝕜] F) {a : ℝ} (ha : 0 < a) :
    Function.Bijective (shift T a) := by
  let c : ℝ≥0 := ⟨a, ha.le⟩
  apply ContinuousLinearMap.isUnit_iff_bijective.mp
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (shift T a)
    (c := c) ha fun x => ?_
  calc
    ‖x‖ ^ 2 * (c : ℝ) ≤ re (inner 𝕜 (shift T a x) x) := by
      rw [shift_inner]
      change ‖x‖ ^ 2 * a ≤ _
      linarith only [sq_nonneg ‖T x‖, mul_comm a (‖x‖ ^ 2)]
    _ ≤ _ := re_le_norm _

private theorem norm_le_of_shift (T : E →L[𝕜] F) {a : ℝ} (x : E) :
    a * ‖x‖ ≤ ‖shift T a x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx)).mp
  have h := re_inner_le_norm (𝕜 := 𝕜) (shift T a x) x
  rw [shift_inner] at h
  nlinarith only [h, sq_nonneg ‖T x‖]

private theorem shift_sub (T : E →L[𝕜] F) {a c : ℝ} {x y b : E}
    (hx : shift T a x = b) (hy : shift T c y = b) :
    shift T a (x - y) = ((c - a : ℝ) : 𝕜) • y := by
  calc
    shift T a (x - y) = shift T c y - shift T a y := by rw [map_sub, hx, hy]
    _ = _ := by
      simp only [shift, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ofReal_sub, sub_smul]
      abel

private theorem sq_dist_le_sq_norm_sub (T : E →L[𝕜] F) {a c : ℝ} {x y b : E}
    (ha : 0 < a) (hac : a < c) (hx : shift T a x = b) (hy : shift T c y = b) :
    ‖x - y‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  have h := shift_inner T a (x - y)
  rw [shift_sub T hx hy, inner_smul_left, conj_ofReal, re_ofReal_mul] at h
  have hcross : 0 ≤ re (inner 𝕜 y (x - y)) := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hac)
    rw [h]
    positivity
  have hexpand := norm_add_sq (𝕜 := 𝕜) y (x - y)
  rw [add_sub_cancel] at hexpand
  linarith only [hexpand, hcross]

private theorem strictAntiOn_norm (T : E →L[𝕜] F) {b : E} (hb : b ≠ 0)
    (x : ℝ → E) (hx : ∀ a > 0, shift T a (x a) = b) :
    StrictAntiOn (fun a => ‖x a‖) (Ioi 0) := by
  intro a ha c hc hac
  have ha' : 0 < a := ha
  have hc' : 0 < c := hc
  have hne : x a ≠ x c := by
    intro heq
    have hd := shift_sub T (hx a ha') (hx c hc')
    rw [heq, sub_self, map_zero] at hd
    have hs : (((c - a : ℝ) : 𝕜)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hac).ne'
    have hz : x c = 0 := (smul_eq_zero.mp hd.symm).resolve_left hs
    exact hb (by simpa [hz] using (hx c hc').symm)
  have h := sq_dist_le_sq_norm_sub T ha' hac (hx a ha') (hx c hc')
  have hpos : 0 < ‖x a - x c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hlt : ‖x c‖ ^ 2 < ‖x a‖ ^ 2 := by linarith only [h, hpos]
  exact lt_of_not_ge fun hle => (not_le_of_gt hlt)
    (pow_le_pow_left₀ (norm_nonneg _) hle 2)

private theorem continuousOn_path (T : E →L[𝕜] F) (b : E) (x : ℝ → E)
    (hx : ∀ a > 0, shift T a (x a) = b) {l : ℝ} (hl : 0 < l) :
    ContinuousOn x (Ici l) := by
  let K : ℝ≥0 := ⟨‖b‖ / (l * l), by positivity⟩
  apply (show LipschitzOnWith K x (Ici l) from
    lipschitzOnWith_iff_dist_le_mul.mpr ?_).continuousOn
  intro a ha c hc
  have ha' : 0 < a := hl.trans_le ha
  have hc' : 0 < c := hl.trans_le hc
  have hbound : l * ‖x c‖ ≤ ‖b‖ := calc
    l * ‖x c‖ ≤ c * ‖x c‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ ‖b‖ := hx c hc' ▸ norm_le_of_shift T (a := c) (x c)
  have hd := norm_le_of_shift T (a := a) (x a - x c)
  rw [shift_sub T (hx a ha') (hx c hc'), norm_smul, norm_ofReal] at hd
  rw [dist_eq_norm, Real.dist_eq, abs_sub_comm a c]
  change ‖x a - x c‖ ≤ ‖b‖ / (l * l) * |c - a|
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hl hl)]
  calc
    ‖x a - x c‖ * (l * l) = l * (l * ‖x a - x c‖) := by ring
    _ ≤ l * (a * ‖x a - x c‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hl.le
    _ ≤ l * (|c - a| * ‖x c‖) := mul_le_mul_of_nonneg_left hd hl.le
    _ = (l * ‖x c‖) * |c - a| := by ring
    _ ≤ ‖b‖ * |c - a| := mul_le_mul_of_nonneg_right hbound (abs_nonneg _)

private theorem exists_norm_gt (T : E →L[𝕜] F) {b : E}
    (hb : b ∉ (T.adjoint ∘L T).range) (x : ℝ → E)
    (hx : ∀ a > 0, shift T a (x a) = b) (r : ℝ) :
    ∃ a > 0, r < ‖x a‖ := by
  by_contra! hbound
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let u : ℕ → E := x ∘ a
  let s : ℕ → ℝ := fun n => ‖u n‖ ^ 2
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haanti : StrictAnti a := by
    intro m n hmn
    apply one_div_lt_one_div_of_lt (by positivity)
    have hcast : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith only [hcast]
  have hcompare {m n : ℕ} (hmn : m ≤ n) : ‖u n - u m‖ ^ 2 ≤ s n - s m := by
    obtain h | rfl := hmn.lt_or_eq
    · exact sq_dist_le_sq_norm_sub T (ha n) (haanti h) (hx _ (ha n)) (hx _ (ha m))
    · simp
  have hs : Monotone s := fun m n hmn => by
    linarith only [hcompare hmn, sq_nonneg ‖u n - u m‖]
  have hsb : BddAbove (range s) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ (norm_nonneg _) (hbound _ (ha n)) 2⟩
  have hsc := (tendsto_atTop_ciSup hs hsb).cauchySeq
  have huc : CauchySeq u := Metric.cauchySeq_iff'.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hsc (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hdiff := (le_abs_self (s n - s N)).trans_lt (by simpa [Real.dist_eq] using hN n hn)
    rw [dist_eq_norm]
    exact lt_of_not_ge fun hle =>
      (not_le_of_gt ((hcompare hn).trans_lt hdiff)) (pow_le_pow_left₀ hε.le hle 2)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete huc
  have hzero : Tendsto (fun n => ((a n : ℝ) : 𝕜)) atTop (𝓝 0) := by
    simpa only [a, Function.comp_def, ofReal_zero] using
      (continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Tendsto (fun n => (T.adjoint ∘L T) (u n) + (a n : 𝕜) • u n) atTop
      (𝓝 ((T.adjoint ∘L T) v)) := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      ((T.adjoint ∘L T).continuous.continuousAt.tendsto.comp hv).add (hzero.smul hv)
  have heq : (fun n => (T.adjoint ∘L T) (u n) + (a n : 𝕜) • u n) = fun _ => b :=
    funext fun n => hx _ (ha n)
  rw [heq] at hlim
  exact hb ⟨v, tendsto_nhds_unique hlim tendsto_const_nhds⟩

private theorem strict_minimum (T : E →L[𝕜] F) {a : ℝ} {x b z : E}
    (ha : 0 < a) (hx : shift T a x = b) (hz : ‖z‖ ≤ ‖x‖) (hne : z ≠ x) :
    ‖T x‖ ^ 2 - 2 * re (inner 𝕜 b x) < ‖T z‖ ^ 2 - 2 * re (inner 𝕜 b z) := by
  have hTx := norm_sub_sq (𝕜 := 𝕜) (T x) (T z)
  have hnorm := norm_sub_sq (𝕜 := 𝕜) x z
  have hpair := congrArg (fun w => re (inner 𝕜 w (z - x))) hx
  simp only [shift, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_add_left,
    T.adjoint_inner_left, inner_smul_left, conj_ofReal, map_add, re_ofReal_mul,
    inner_sub_right, map_sub, inner_self_eq_norm_sq] at hpair
  have hpos : 0 < a * ‖x - z‖ ^ 2 :=
    mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))
  have hbudget := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) ha.le
  linarith only [hTx, hnorm, hpair, hpos, hbudget, sq_nonneg ‖T x - T z‖,
    congrArg (a * ·) hnorm]

/-- Every positive radius is realized by a unique positive shift of the Gram equation.
The corresponding solution strictly minimizes the Schur quadratic on the closed ball. -/
theorem exists_unique_budget_pair (T : E →L[𝕜] F) (b : E)
    (hb : b ∉ (T.adjoint ∘L T).range) (r : ℝ) (hr : 0 < r) :
    let admissible := fun p : ℝ × E =>
      0 < p.1 ∧ T.adjoint (T p.2) + (p.1 : 𝕜) • p.2 = b ∧ ‖p.2‖ = r
    let q := fun x : E => ‖T x‖ ^ 2 - 2 * re (inner 𝕜 b x)
    (∃! p, admissible p) ∧
      ∀ p, admissible p → ∀ z : E, ‖z‖ ≤ r → z ≠ p.2 → q p.2 < q z := by
  classical
  dsimp only
  have hb0 : b ≠ 0 := fun h => hb (h ▸ Submodule.zero_mem _)
  let x : ℝ → E := fun a => if ha : 0 < a then (shift_bijective T ha).2 b |>.choose else 0
  have hx (a : ℝ) (ha : 0 < a) : shift T a (x a) = b := by
    simpa only [x, dite_eq_left ha] using ((shift_bijective T ha).2 b).choose_spec
  obtain ⟨l, hl, hbig⟩ := exists_norm_gt T hb x hx r
  let c := max l (‖b‖ / r + 1)
  have hlc : l ≤ c := le_max_left _ _
  have hc : 0 < c := hl.trans_le hlc
  have hsmall : ‖x c‖ ≤ r := by
    have hxbound := norm_le_of_shift T (a := c) (x c)
    rw [hx c hc] at hxbound
    have hh : ‖b‖ / r ≤ c := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hh' := (div_le_iff₀ hr).mp hh
    exact (mul_le_mul_iff_right₀ hc).mp (by simpa only [mul_comm _ c] using hxbound.trans hh')
  have hcont : ContinuousOn (fun a => ‖x a‖) (Icc l c) :=
    ((continuousOn_path T b x hx hl).mono fun _ hm => hm.1).norm
  obtain ⟨a, ha, hnr⟩ := intermediate_value_Icc' hlc hcont ⟨hsmall, hbig.le⟩
  have ha' : 0 < a := hl.trans_le ha.1
  refine ⟨⟨(a, x a), ⟨ha', hx a ha', hnr⟩, ?_⟩, ?_⟩
  · rintro ⟨d, y⟩ ⟨hd, hdy, hyr⟩
    have hy : y = x d := (shift_bijective T hd).1 (hdy.trans (hx d hd).symm)
    have hda : d = a := (strictAntiOn_norm T hb0 x hx).injOn hd ha'
      (by simpa only [← hy, hnr] using hyr)
    subst d
    exact Prod.ext rfl hy
  · intro p hp z hz hne
    exact strict_minimum T hp.1 hp.2.1 (hp.2.2 ▸ hz) hne

end D5.S3.HilbertOperators.SchurTikhonovBudget
