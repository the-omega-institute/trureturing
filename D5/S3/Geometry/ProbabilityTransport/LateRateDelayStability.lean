/- GID: D5/S3/Geometry/ProbabilityTransport/LateRateDelayStability
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/LateRateDelayStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One late clipped-sinh command per rate gives stable joint recovery of a probability law and common delay. -/

module

public import D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability
import all D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equally spaced late commands separate a dominant positive exponential term from a uniformly
small negative exponential perturbation. -/

set_option autoImplicit false

public section

namespace D5.S3.Geometry.ProbabilityTransport.LateRateDelayStability

open scoped Matrix Matrix.Norms.Operator
open FiniteRateDelayStability (finiteMean exp_difference_bounds log_positive gain_positive)

noncomputable section

variable {n : ℕ}

private def weight (rate : Fin n → ℝ) (t : ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.exp (rate i * t) * p i

private theorem weight_sub (rate : Fin n → ℝ) (t : ℝ) (p q : Fin n → ℝ) :
    weight rate t (p - q) = weight rate t p - weight rate t q := by
  ext i
  simp [weight, mul_sub]

private theorem weight_cancel (rate : Fin n → ℝ) (t : ℝ) (p : Fin n → ℝ) :
    weight rate (-t) (weight rate t p) = p := by
  ext i
  simp only [weight, mul_neg, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private theorem weight_norm {rate : Fin n → ℝ} {s m : ℝ}
    (hs : 0 ≤ s) (hm : ∀ i, m ≤ rate i) (p : Fin n → ℝ) :
    ‖weight rate (-s) p‖ ≤ Real.exp (-(m * s)) * ‖p‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  intro i
  have hExp : Real.exp (rate i * -s) ≤ Real.exp (-(m * s)) := by
    rw [mul_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hm i) hs))
  rw [Real.norm_eq_abs, weight, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hExp (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i)
    (abs_nonneg _) (Real.exp_nonneg _)

private theorem rate_mul_abs {rate : Fin n → ℝ} {M b t : ℝ}
    (hpos : ∀ i, 0 < rate i) (hhi : ∀ i, rate i ≤ M) (ht : |t| ≤ b) (i : Fin n) :
    |rate i * t| ≤ M * b := by
  rw [abs_mul, abs_of_pos (hpos i)]
  exact mul_le_mul (hhi i) ht (abs_nonneg _) ((hpos i).le.trans (hhi i))

private theorem exp_rate_diff {rate : Fin n → ℝ} {M b x y : ℝ}
    (hpos : ∀ i, 0 < rate i) (hhi : ∀ i, rate i ≤ M)
    (hx : |x| ≤ b) (hy : |y| ≤ b) (i : Fin n) :
    |Real.exp (rate i * x) - Real.exp (rate i * y)| ≤
      Real.exp (M * b) * M * |x - y| := by
  have h := (exp_difference_bounds (rate_mul_abs hpos hhi hx i) (rate_mul_abs hpos hhi hy i)).2
  rw [show rate i * x - rate i * y = rate i * (x - y) by ring, abs_mul,
    abs_of_pos (hpos i), ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hhi i) (Real.exp_nonneg _)) (abs_nonneg _))

private theorem offset_from_positive {rate p q : Fin n → ℝ} {b m M x y ε : ℝ}
    (hmin : 0 < m) (hlo : ∀ i, m ≤ rate i) (hhi : ∀ i, rate i ≤ M)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hamp : ‖weight rate x p - weight rate y q‖ ≤ ε) :
    |x - y| ≤ ((n : ℝ) * Real.exp (M * b) / (Real.exp (-(2 * (M * b))) * m)) * ε := by
  let E := Real.exp (M * b)
  let lower := Real.exp (-(2 * (M * b))) * m
  let R (i : Fin n) := p i * (Real.exp (rate i * (x - y)) - 1)
  let e (i : Fin n) := Real.exp (-(rate i * y)) * (weight rate x p i - weight rate y q i)
  have hpos (i : Fin n) : 0 < rate i := hmin.trans_le (hlo i)
  have hlower : 0 < lower := mul_pos (Real.exp_pos _) hmin
  have he (i : Fin n) : e i = R i + (p i - q i) := by
    simp only [e, R, weight, mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
    rw [show -(rate i * y) + rate i * x = rate i * (x - y) by ring]
    ring_nf
  have htotal : ∑ i, e i = ∑ i, R i := by
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1, sub_self, add_zero]
  have hupper (i : Fin n) : |e i| ≤ E * ε := by
    have hscale : Real.exp (-(rate i * y)) ≤ E := Real.exp_le_exp.mpr
      ((neg_le_abs _).trans (rate_mul_abs hpos hhi hy i))
    have hi := (norm_le_pi_norm (weight rate x p - weight rate y q) i).trans hamp
    rw [Pi.sub_apply, Real.norm_eq_abs] at hi
    dsimp only [e]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hscale hi (abs_nonneg _) (Real.exp_nonneg _)
  have hsupper : |∑ i, R i| ≤ (n : ℝ) * (E * ε) := by
    rw [← htotal]
    calc
      _ ≤ ∑ i, |e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, E * ε := Finset.sum_le_sum (fun i _ => hupper i)
      _ = _ := by simp
  have hpoint (i : Fin n) : p i * (lower * |x - y|) ≤ |R i| := by
    have hx' := rate_mul_abs hpos hhi hx i
    have hy' := rate_mul_abs hpos hhi hy i
    have harg : |rate i * (x - y)| ≤ 2 * (M * b) := by
      rw [mul_sub]
      linarith [abs_sub (rate i * x) (rate i * y)]
    have h0 : |(0 : ℝ)| ≤ 2 * (M * b) := by
      simpa only [abs_zero] using (abs_nonneg _).trans harg
    have h := (exp_difference_bounds harg h0).1
    rw [Real.exp_zero, sub_zero, abs_mul, abs_of_pos (hpos i)] at h
    dsimp only [R]
    rw [abs_mul, abs_of_nonneg (hp i)]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    change (Real.exp (-(2 * (M * b))) * m) * |x - y| ≤ _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hlo i) (abs_nonneg _)) (Real.exp_nonneg _)).trans h
  have hsign : (∑ i, |R i|) = |∑ i, R i| := by
    rcases le_total y x with hxy | hyx
    · have hr (i : Fin n) : 0 ≤ R i := mul_nonneg (hp i)
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (hpos i).le (sub_nonneg.mpr hxy))))
      rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => hr i))]
      simp only [abs_of_nonneg (hr _)]
    · have hr (i : Fin n) : R i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp i)
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
          (hpos i).le (sub_nonpos.mpr hyx))))
      rw [abs_of_nonpos (Finset.sum_nonpos (fun i _ => hr i))]
      simp only [abs_of_nonpos (hr _), Finset.sum_neg_distrib]
  have hslower := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => hpoint i)
  rw [← Finset.sum_mul, hp1, one_mul, hsign] at hslower
  change |x - y| ≤ ((n : ℝ) * E / lower) * ε
  rw [div_mul_eq_mul_div, le_div_iff₀ hlower]
  simpa only [mul_assoc, mul_comm (|x - y|) lower] using hslower.trans hsupper

private theorem mass_from_positive {rate p q : Fin n → ℝ} {b M x y ε : ℝ}
    (hpos : ∀ i, 0 < rate i) (hhi : ∀ i, rate i ≤ M)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hamp : ‖weight rate x p - weight rate y q‖ ≤ ε) (i : Fin n) :
    |p i - q i| ≤ Real.exp (M * b) * (ε + Real.exp (M * b) * M * |x - y|) := by
  let u := rate i * x
  let v := rate i * y
  let E := Real.exp (M * b)
  have hpmax : p i ≤ 1 := by
    rw [← hp1]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hscale : Real.exp (-v) ≤ E :=
    Real.exp_le_exp.mpr (by dsimp only [v]; linarith [(abs_le.mp (rate_mul_abs hpos hhi hy i)).1])
  have ha := (norm_le_pi_norm (weight rate x p - weight rate y q) i).trans hamp
  rw [Pi.sub_apply, Real.norm_eq_abs] at ha
  have hmul : Real.exp v * (p i - q i) =
      (weight rate x p i - weight rate y q i) - p i * (Real.exp u - Real.exp v) := by
    simp only [weight]
    change Real.exp v * (p i - q i) =
      (Real.exp u * p i - Real.exp v * q i) - p i * (Real.exp u - Real.exp v)
    ring
  have hweighted : |Real.exp v * (p i - q i)| ≤
      ε + E * M * |x - y| := calc
    _ ≤ |weight rate x p i - weight rate y q i| + |p i * (Real.exp u - Real.exp v)| :=
      hmul ▸ abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (hp i)]
      exact add_le_add ha ((mul_le_of_le_one_left (abs_nonneg _) hpmax).trans
        (exp_rate_diff hpos hhi hx hy i))
  have hnonneg : 0 ≤ ε + E * M * |x - y| := (abs_nonneg _).trans hweighted
  calc
    |p i - q i| = Real.exp (-v) * |Real.exp v * (p i - q i)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul hscale hweighted (abs_nonneg _) (Real.exp_nonneg _)

private theorem weight_difference_bound {rate p q : Fin n → ℝ} {b M x y mErr xErr : ℝ}
    (hpos : ∀ i, 0 < rate i) (hhi : ∀ i, rate i ≤ M)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hm : ∀ i, |p i - q i| ≤ mErr) (hxy : |x - y| ≤ xErr) :
    ‖weight rate x p - weight rate y q‖ ≤
      Real.exp (M * b) * (mErr + M * xErr) := by
  let E := Real.exp (M * b)
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hp1
    norm_num at hp1
  obtain ⟨j, _⟩ := hnonempty
  have hM : 0 ≤ M := (hpos j).le.trans (hhi j)
  have hm0 : 0 ≤ mErr := (abs_nonneg _).trans (hm j)
  have hx0 : 0 ≤ xErr := (abs_nonneg _).trans hxy
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_nonneg _)
    (add_nonneg hm0 (mul_nonneg hM hx0)))]
  intro i
  have hpmax : p i ≤ 1 := by
    rw [← hp1]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hscale : Real.exp (rate i * y) ≤ E :=
    Real.exp_le_exp.mpr (abs_le.mp (rate_mul_abs hpos hhi hy i)).2
  rw [Pi.sub_apply, Real.norm_eq_abs, weight, weight]
  calc
    _ = |Real.exp (rate i * y) * (p i - q i) +
        p i * (Real.exp (rate i * x) - Real.exp (rate i * y))| := by congr 1; ring
    _ ≤ |Real.exp (rate i * y) * (p i - q i)| +
        |p i * (Real.exp (rate i * x) - Real.exp (rate i * y))| := abs_add_le _ _
    _ ≤ E * mErr + E * M * xErr := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hp i)]
      refine add_le_add (mul_le_mul hscale (hm i) (abs_nonneg _) (Real.exp_nonneg _)) ?_
      exact (mul_le_of_le_one_left (abs_nonneg _) hpmax).trans
        ((exp_rate_diff hpos hhi hx hy i).trans
          (mul_le_mul_of_nonneg_left hxy (mul_nonneg (Real.exp_nonneg _) hM)))
    _ = _ := by dsimp only [E]; ring

/-- The equally spaced commands with start time `T`. -/
def lateCommand (T : ℝ) (i : Fin n) : ℝ := T + i.val

private def exponentialMatrix (rate : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.vandermonde (fun i => Real.exp (rate i))).transpose

private theorem exponentialMatrix_apply (rate : Fin n → ℝ) (i j : Fin n) :
    exponentialMatrix rate i j = Real.exp (rate j * i.val) := by
  rw [exponentialMatrix, Matrix.transpose_apply, Matrix.vandermonde_apply, ← Real.exp_nat_mul]
  rw [mul_comm]

private theorem exponentialMatrix_det_ne_zero {rate : Fin n → ℝ}
    (hr : Function.Injective rate) : (exponentialMatrix rate).det ≠ 0 := by
  rw [exponentialMatrix, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  exact Real.exp_injective.comp hr

private theorem late_model {rate p : Fin n → ℝ} {T x : ℝ}
    (hclip : ∀ i j : Fin n, 0 ≤ (lateCommand T i + x) * rate j - Real.log 2) :
    (4 / (Real.log 2 / Real.sqrt 2)) • (fun i => finiteMean rate p x (lateCommand T i)) =
      exponentialMatrix rate *ᵥ weight rate T (weight rate x p) -
        (4 : ℝ) • (exponentialMatrix (-rate) *ᵥ weight rate (-T) (weight rate (-x) p)) := by
  ext i
  have hlog : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hneglog : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, hlog]
    norm_num
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, finiteMean, Matrix.mulVec, dotProduct]
  rw [← mul_assoc, show (4 / (Real.log 2 / Real.sqrt 2)) * (Real.log 2 / Real.sqrt 2) = 4 by
    field_simp [gain_positive.ne'], Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [max_eq_right (hclip i j), Real.sinh_eq, exponentialMatrix_apply, exponentialMatrix_apply]
  have harg : (lateCommand T i + x) * rate j - Real.log 2 =
      rate j * i.val + rate j * T + rate j * x + -Real.log 2 := by unfold lateCommand; ring
  rw [harg, neg_add, neg_add, neg_add, neg_neg]
  simp only [Real.exp_add, hlog, hneglog, Pi.neg_apply, neg_mul, weight]
  ring_nf

private theorem observation_controls_amplitude {rate : Fin n → ℝ} {T m : ℝ}
    (hT : 0 ≤ T) (hlo : ∀ j, m ≤ rate j) (hr : Function.Injective rate)
    (u v d : Fin n → ℝ)
    (hmodel : (4 / (Real.log 2 / Real.sqrt 2)) • d =
      exponentialMatrix rate *ᵥ weight rate T u -
        (4 : ℝ) • (exponentialMatrix (-rate) *ᵥ weight rate (-T) v)) :
    ‖u‖ ≤
      Real.exp (-(m * T)) * ‖(exponentialMatrix rate)⁻¹‖ *
        ((4 / (Real.log 2 / Real.sqrt 2)) * ‖d‖) +
      ((4 : ℝ) * ‖(exponentialMatrix rate)⁻¹‖ * ‖exponentialMatrix (-rate)‖) *
        (Real.exp (-(m * T)) * Real.exp (-(m * T))) * ‖v‖ := by
  let A := exponentialMatrix rate
  let B := exponentialMatrix (-rate)
  let E := Real.exp (-(m * T))
  let g := 4 / (Real.log 2 / Real.sqrt 2)
  have hgs : 0 ≤ g := div_nonneg (by norm_num) gain_positive.le
  have he : E ≥ 0 := Real.exp_nonneg _
  have hsum : g • d + (4 : ℝ) • (B *ᵥ weight rate (-T) v) = A *ᵥ weight rate T u := by
    rw [hmodel]
    exact sub_add_cancel _ _
  have hsolve : weight rate (-T) (A⁻¹ *ᵥ (g • d + (4 : ℝ) •
      (B *ᵥ weight rate (-T) v))) = u := by
    rw [hsum, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (exponentialMatrix_det_ne_zero hr)),
      Matrix.one_mulVec, weight_cancel]
  have hinner : ‖g • d + (4 : ℝ) • (B *ᵥ weight rate (-T) v)‖ ≤
      g * ‖d‖ + (4 : ℝ) * (‖B‖ * (E * ‖v‖)) := by
    calc
      _ ≤ ‖g • d‖ + ‖(4 : ℝ) • (B *ᵥ weight rate (-T) v)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hgs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((Matrix.linfty_opNorm_mulVec B _).trans (mul_le_mul_of_nonneg_left
            (weight_norm hT hlo v) (norm_nonneg B))) (by norm_num : (0 : ℝ) ≤ 4))
  have h := (weight_norm hT hlo (A⁻¹ *ᵥ (g • d + (4 : ℝ) •
      (B *ᵥ weight rate (-T) v)))).trans (mul_le_mul_of_nonneg_left
    ((Matrix.linfty_opNorm_mulVec A⁻¹ _).trans
      (mul_le_mul_of_nonneg_left hinner (norm_nonneg A⁻¹))) he)
  rw [hsolve] at h
  exact h.trans_eq (by dsimp only [E, A, B, g]; ring)

/-- One sufficiently late equally spaced command per rate gives a uniform joint inverse. -/
theorem exists_late_uniform_stable_schedule (rate : Fin n → ℝ)
    (hpos : ∀ i, 0 < rate i) (hr : Function.Injective rate) (b : ℝ) :
    ∃ T C : ℝ, 0 < C ∧ ∀ (p q : Fin n → ℝ) (x y η : ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∑ i, q i) = 1 →
      |x| ≤ b → |y| ≤ b →
      (∀ i : Fin n, |finiteMean rate p x (lateCommand T i) - finiteMean rate q y (lateCommand T i)| ≤ η) →
      |x - y| ≤ C * η ∧ ∀ i, |p i - q i| ≤ C * η := by
  by_cases hn : n = 0
  · subst n
    refine ⟨0, 1, by norm_num, ?_⟩
    intro p q x y η hp hp1
    simp at hp1
  by_cases hb : 0 ≤ b
  swap
  · refine ⟨0, 1, by norm_num, ?_⟩
    intro p q x y η hp hp1 hq1 hx
    exact (hb ((abs_nonneg _).trans hx)).elim
  let _ : NeZero n := ⟨hn⟩
  obtain ⟨imin, _, hlo'⟩ := Finset.exists_min_image Finset.univ rate Finset.univ_nonempty
  obtain ⟨imax, _, hhi'⟩ := Finset.exists_max_image Finset.univ rate Finset.univ_nonempty
  let m := rate imin
  let M := rate imax
  have hm : 0 < m := hpos imin
  have hM : 0 < M := hpos imax
  have hlo (i : Fin n) : m ≤ rate i := hlo' i (Finset.mem_univ i)
  have hhi (i : Fin n) : rate i ≤ M := hhi' i (Finset.mem_univ i)
  let E := Real.exp (M * b)
  let Cx := (n : ℝ) * E / (Real.exp (-(2 * (M * b))) * m)
  let Cp := E * (1 + E * M * Cx)
  let L := E * (Cp + M * Cx)
  let ky := (4 : ℝ) * ‖(exponentialMatrix rate)⁻¹‖ * ‖exponentialMatrix (-rate)‖
  let K := ky * L
  let T := b + (Real.log 2 + 2 * K + 1) / m
  let D := Real.exp (-(m * T))
  let J := D * ‖(exponentialMatrix rate)⁻¹‖ * (4 / (Real.log 2 / Real.sqrt 2))
  have hCx : 0 ≤ Cx := by dsimp only [Cx]; positivity
  have hCp : 0 ≤ Cp := by dsimp only [Cp]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hK : 0 ≤ K := by dsimp only [K, ky]; positivity
  have hky : 0 ≤ ky := by dsimp only [ky]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hT : 0 ≤ T := by
    dsimp only [T]
    have hlog := log_positive
    positivity
  have htm : T * m = b * m + (Real.log 2 + 2 * K + 1) := by
    dsimp only [T]
    rw [add_mul, div_mul_cancel₀ _ hm.ne']
  have hD0 : 0 ≤ D := Real.exp_nonneg _
  have hD1 : D ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hm.le hT))
  have htail : K * (D * D) ≤ 1 / 2 := by
    have he : 2 * K ≤ Real.exp (m * T) := by
      have hlog := log_positive
      linarith [Real.add_one_le_exp (m * T), mul_nonneg hb hm.le, mul_comm m T]
    calc
      _ = (K * D) * D := by ring
      _ ≤ K * D * 1 := mul_le_mul_of_nonneg_left hD1 (mul_nonneg hK hD0)
      _ = K * D := mul_one _
      _ ≤ (Real.exp (m * T) / 2) * D :=
        mul_le_mul_of_nonneg_right (by linarith) hD0
      _ = 1 / 2 := by
        dsimp only [D]
        rw [div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hclip (z : ℝ) (hz : |z| ≤ b) (i j : Fin n) :
      0 ≤ (lateCommand T i + z) * rate j - Real.log 2 := by
    have hk : 0 ≤ (i.val : ℝ) := by positivity
    have htb : 0 ≤ T - b := by
      dsimp only [T]
      have hlog := log_positive
      linarith [div_nonneg (by linarith : 0 ≤ Real.log 2 + 2 * K + 1) hm.le]
    have hj : T - b ≤ lateCommand T i + z := by
      unfold lateCommand
      linarith [(abs_le.mp hz).1]
    have hsep : Real.log 2 ≤ (T - b) * m := by
      rw [sub_mul, htm]
      linarith
    exact sub_nonneg.mpr (hsep.trans (mul_le_mul hj (hlo j) hm.le (htb.trans hj)))
  let C := 1 + (Cx + Cp) * (2 * J)
  refine ⟨T, C, ?_, ?_⟩
  · dsimp only [C]
    positivity
  intro p q x y η hp hp1 hq1 hx hy hread
  let u := weight rate x p - weight rate y q
  let v := weight rate (-x) p - weight rate (-y) q
  let d := (fun i : Fin n => finiteMean rate p x (lateCommand T i)) -
    (fun i : Fin n => finiteMean rate q y (lateCommand T i))
  have hη : 0 ≤ η := (abs_nonneg _).trans (hread 0)
  have hd : ‖d‖ ≤ η := by
    rw [pi_norm_le_iff_of_nonneg hη]
    intro i
    simpa only [d, Pi.sub_apply, Real.norm_eq_abs] using hread i
  have hmodel : (4 / (Real.log 2 / Real.sqrt 2)) • d =
      exponentialMatrix rate *ᵥ weight rate T u -
        (4 : ℝ) • (exponentialMatrix (-rate) *ᵥ weight rate (-T) v) := by
    dsimp only [d, u, v]
    rw [smul_sub, late_model (hclip x hx), late_model (hclip y hy), weight_sub, weight_sub,
      Matrix.mulVec_sub, Matrix.mulVec_sub, smul_sub]
    abel
  have hdx : |x - y| ≤ Cx * ‖u‖ :=
    offset_from_positive hm hlo hhi hp hp1 hq1 hx hy le_rfl
  have hdp (i : Fin n) : |p i - q i| ≤ Cp * ‖u‖ := calc
    _ ≤ E * (‖u‖ + E * M * |x - y|) :=
      mass_from_positive hpos hhi hp hp1 hx hy le_rfl i
    _ ≤ E * (‖u‖ + E * M * (Cx * ‖u‖)) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdx
        (mul_nonneg (Real.exp_nonneg _) hM.le))) (Real.exp_nonneg _)
    _ = _ := by dsimp only [Cp]; ring
  have hv : ‖v‖ ≤ L * ‖u‖ := calc
    _ ≤ E * (Cp * ‖u‖ + M * (Cx * ‖u‖)) := by
      have hneg : |-x - -y| ≤ Cx * ‖u‖ := by simpa only [neg_sub_neg, abs_sub_comm] using hdx
      exact weight_difference_bound hpos hhi hp hp1
        (by simpa only [abs_neg] using hx) (by simpa only [abs_neg] using hy) hdp hneg
    _ = _ := by dsimp only [L]; ring
  have hobs := observation_controls_amplitude hT hlo hr u v d hmodel
  have hobs' : ‖u‖ ≤ J * ‖d‖ + (K * (D * D)) * ‖u‖ := calc
    _ ≤ J * ‖d‖ + (ky * (D * D)) * ‖v‖ := by
      refine hobs.trans_eq ?_
      dsimp only [J, ky, D]
      ring
    _ ≤ J * ‖d‖ + (ky * (D * D)) * (L * ‖u‖) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hv (mul_nonneg hky (mul_nonneg hD0 hD0)))
    _ = _ := by dsimp only [K]; ring
  have hhalf : ‖u‖ ≤ J * η + (1 / 2) * ‖u‖ :=
    hobs'.trans (add_le_add (mul_le_mul_of_nonneg_left hd hJ)
      (mul_le_mul_of_nonneg_right htail (norm_nonneg _)))
  have hu : ‖u‖ ≤ (2 * J) * η := by linarith
  have hbound (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ Cx + Cp) : c * ‖u‖ ≤ C * η := calc
    _ ≤ c * ((2 * J) * η) := mul_le_mul_of_nonneg_left hu hc0
    _ = (c * (2 * J)) * η := by ring
    _ ≤ C * η := by
      apply mul_le_mul_of_nonneg_right _ hη
      have h := mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hJ)
      dsimp only [C]
      linarith
  refine ⟨hdx.trans (hbound Cx hCx (by linarith)), fun i => ?_⟩
  exact (hdp i).trans (hbound Cp hCp (by linarith))

end

end D5.S3.Geometry.ProbabilityTransport.LateRateDelayStability
