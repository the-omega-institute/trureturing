/- GID: D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredTwoPhaseDeadline
   generality: G
   mirror-B: D5/B/S3/QuantumChannels/ProjectionDiagnostics/MonitoredTwoPhaseDeadline
   mirror-E: none(waiver:algebraically-proved)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.Projection.Basic]
   utility: none
   digest: Two eigenvector slots give exact monitored returns and sharp deadlines. -/

import D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredReturnConservation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Module

/-!
The actual no-return projection reduces the invariant plane to a line. Its
evolution gives the probability law, with finite conservation supplying the
first-return differences. The deadline bound optimizes the resulting law over
preparations of the same unitary, while the excess uses its infinite tail.

Admission basis: escape-witness. The projection and history computation,
same-unitary optimizing preparations, and summation of the actual tails are
general symbolic arguments. None is an enumeration, checker, numerical
reduction, or certified instance.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredReturnConservation

namespace D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredTwoPhaseDeadline

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (U : E ≃ₗᵢ[ℂ] E) {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
  (hef : ⟪e, f⟫_ℂ = 0) {lam mu : ℂ} (hlam : U e = lam • e) (hmu : U f = mu • f)

omit [CompleteSpace E] in
include he hf hef in
private theorem planeInner (a b c d : ℂ) :
    ⟪a • e + b • f, c • e + d • f⟫_ℂ = conj a * c + conj b * d := by
  have hfe : ⟪f, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hef]; simp
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hef, hfe, he, hf, mul_comm]

omit [CompleteSpace E] in
include he hf hef in
private theorem planeUnit (x y : ℂ) (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) :
    ‖x • e + y • f‖ = 1 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
    (x • e) (y • f) (by simp [inner_smul_left, inner_smul_right, hef])
  have hsq : ‖x • e + y • f‖ ^ 2 = 1 := by
    simpa only [← pow_two, norm_smul, he, hf, mul_one, hxy] using h
  nlinarith [norm_nonneg (x • e + y • f)]

omit [CompleteSpace E] in
private theorem eigen_norm {a : E} {z : ℂ} (ha : ‖a‖ = 1) (hz : U a = z • a) :
    ‖z‖ = 1 := by
  simpa [norm_smul, ha] using (congrArg norm hz).symm

omit [CompleteSpace E] in
include hlam hmu he hf in
private theorem chord_bound : ‖lam - mu‖ ^ 2 / 4 ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := norm_sub_le lam mu
  rw [eigen_norm U he hlam, eigen_norm U hf hmu] at ht
  exact ⟨by positivity, by nlinarith [norm_nonneg (lam - mu)]⟩

omit [CompleteSpace E] in
include he hf hef hlam hmu in
private theorem step_on_plane (x y : ℂ) (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) (a b : ℂ) :
    monitoredStep U (x • e + y • f) (a • e + b • f) =
      (-y * (a * lam) + x * (b * mu)) • (-conj y • e + conj x • f) := by
  have hu : U (a • e + b • f) = (a * lam) • e + (b * mu) • f := by
    simp only [map_add, map_smul, hlam, hmu, smul_smul]
  have hc (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm]
    simpa [mul_comm] using Complex.mul_conj z
  have hn : conj x * x + conj y * y = 1 := by
    rw [hc, hc, ← Complex.ofReal_add, hxy, Complex.ofReal_one]
  calc
    _ = ((a * lam) • e + (b * mu) • f) -
        (conj x * (a * lam) + conj y * (b * mu)) • (x • e + y • f) := by
      simp only [monitoredStep, ContinuousLinearMap.comp_apply,
        sub_apply, ContinuousLinearMap.id_apply,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
        hu, Submodule.starProjection_singleton, planeInner he hf hef]
      simp [planeUnit he hf hef x y hxy]
    _ = ((a * lam) - (conj x * (a * lam) + conj y * (b * mu)) * x) • e +
        ((b * mu) - (conj x * (a * lam) + conj y * (b * mu)) * y) • f := by module
    _ = _ := by
      rw [smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1
        linear_combination -(a * lam) * hn
      · congr 1
        linear_combination -(b * mu) * hn

include he hf hef hlam hmu in
/-- Survival and first-return probabilities for preparations on two orthonormal eigenvectors. -/
theorem two_phase_law (x y : ℂ) (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) :
    let v := x • e + y • f
    let p := ‖x‖ ^ 2
    let g := ‖lam - mu‖ ^ 2 / 4
    let r := 4 * p * (1 - p) * g
    (∀ k : ℕ, survivalProbability U v (k + 1) = r * (1 - r) ^ k) ∧
      returnProbability U v 1 = 1 - r ∧
      ∀ k : ℕ, returnProbability U v (k + 2) = r ^ 2 * (1 - r) ^ k := by
  dsimp only
  let v := x • e + y • f
  let w := -conj y • e + conj x • f
  let a := x * y * (mu - lam)
  let b := conj y * y * lam + conj x * x * mu
  let r := 4 * ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) * (‖lam - mu‖ ^ 2 / 4)
  change (∀ k : ℕ, survivalProbability U v (k + 1) = r * (1 - r) ^ k) ∧
    returnProbability U v 1 = 1 - r ∧
    ∀ k : ℕ, returnProbability U v (k + 2) = r ^ 2 * (1 - r) ^ k
  have hv : ‖v‖ = 1 := planeUnit he hf hef x y hxy
  have hw : ‖w‖ = 1 := planeUnit he hf hef _ _ (by simpa [add_comm] using hxy)
  have hsv : monitoredStep U v v = a • w := by
    dsimp [v]
    rw [step_on_plane U he hf hef hlam hmu x y hxy]
    congr 1
    dsimp [a]
    ring
  have hsw : monitoredStep U v w = b • w := by
    dsimp [v, w]
    rw [step_on_plane U he hf hef hlam hmu x y hxy]
    congr 1
    dsimp [b]
    ring
  have hr : ‖a‖ ^ 2 = r := by
    have hy : ‖y‖ ^ 2 = 1 - ‖x‖ ^ 2 := by linarith
    simp only [a, r, norm_mul, mul_pow, hy, norm_sub_rev mu lam]
    ring
  have hinner : ⟪v, U w⟫_ℂ = conj x * conj y * (mu - lam) := by
    have hu : U w = (-conj y * lam) • e + (conj x * mu) • f := by
      simp only [w, map_add, map_smul, hlam, hmu, smul_smul]
    rw [hu]
    dsimp [v]
    rw [planeInner he hf hef]
    ring
  have hclick : ‖⟪v, U w⟫_ℂ‖ ^ 2 = r := by
    rw [← hr, hinner]
    simp [a]
  have hb : ‖b‖ ^ 2 = 1 - r := by
    have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (U w) (ℂ ∙ v)
    have hproj : (ℂ ∙ v).starProjection (U w) = ⟪v, U w⟫_ℂ • v := by
      simp [Submodule.starProjection_singleton, hv]
    have hmiss : (ℂ ∙ v)ᗮ.starProjection (U w) = b • w := by
      simpa [monitoredStep, Submodule.starProjection_orthogonal] using hsw
    rw [hproj, hmiss, norm_smul, norm_smul, hv, hw, mul_one, mul_one,
      hclick, LinearIsometryEquiv.norm_map, hw] at h
    linarith
  have hist (k : ℕ) : monitoredHistory U v (k + 1) = (a * b ^ k) • w := by
    induction k with
    | zero => simpa [monitoredHistory] using hsv
    | succ k ih =>
      rw [monitoredHistory, pow_succ', mul_apply_eq_comp, ← monitoredHistory]
      rw [ih, map_smul, hsw, smul_smul]
      congr 1
      rw [pow_succ]
      ring
  have hs (k : ℕ) : survivalProbability U v (k + 1) = r * (1 - r) ^ k := by
    rw [survivalProbability, hist, norm_smul, hw, mul_one, norm_mul, norm_pow, mul_pow, hr,
      ← pow_mul, Nat.mul_comm k 2, pow_mul, hb]
  obtain ⟨hzero, hstep, _⟩ := monitored_return_conservation U v hv
  refine ⟨hs, ?_, ?_⟩
  · rw [hstep 0, hzero, hs 0, pow_zero, mul_one]
  · intro k
    rw [show k + 2 = (k + 1) + 1 by rfl, hstep, hs k, hs (k + 1), pow_succ]
    ring

private theorem miss_bounds {p g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hg : 0 ≤ g) :
    4 * p * (1 - p) * g ∈ Set.Icc 0 g := by
  obtain ⟨hp0, hp1⟩ := hp
  exact ⟨mul_nonneg (by positivity) hg,
    le_trans (mul_le_mul_of_nonneg_right (show 4 * p * (1 - p) ≤ 1 by
      nlinarith [sq_nonneg (2 * p - 1)]) hg) (by simp)⟩

private theorem weight_roots {p g s : ℝ} (hg : 0 < g) (hs : s ≤ g) :
    4 * p * (1 - p) * g = s ↔
      p = (1 - √(1 - s / g)) / 2 ∨ p = (1 + √(1 - s / g)) / 2 := by
  have hsq : (√(1 - s / g)) ^ 2 = 1 - s / g :=
    Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hg).mpr hs))
  have hfactor :
      4 * p * (1 - p) * g = s ↔
        (2 * p - 1 + √(1 - s / g)) * (2 * p - 1 - √(1 - s / g)) = 0 := by
    have hratio : s / g * g = s := div_mul_cancel₀ s hg.ne'
    have hid : (2 * p - 1 + √(1 - s / g)) * (2 * p - 1 - √(1 - s / g)) * g =
        s - 4 * p * (1 - p) * g := by
      linear_combination -g * hsq + hratio
    constructor
    · intro h
      rw [h, sub_self] at hid
      exact (mul_eq_zero.mp hid).resolve_right hg.ne'
    · intro h
      rw [h, zero_mul] at hid
      linarith
  rw [hfactor, mul_eq_zero]
  constructor <;> rintro (h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

omit [CompleteSpace E] in
include he hf hef in
private theorem realize_miss {g t : ℝ} (hg0 : 0 ≤ g) (ht : t ∈ Set.Icc (0 : ℝ) g) :
    ∃ x y : ℂ, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 ∧ ‖x • e + y • f‖ = 1 ∧
      4 * ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) * g = t := by
  have hex : ∃ p ∈ Set.Icc (0 : ℝ) 1, 4 * p * (1 - p) * g = t := by
    rcases eq_or_lt_of_le hg0 with hg0 | hg0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hs : t = 0 := le_antisymm (ht.2.trans_eq hg0.symm) ht.1
      simp [hs]
    · have ht0 : 0 ≤ 1 - t / g := sub_nonneg.mpr ((div_le_one hg0).mpr ht.2)
      have ht1 : √(1 - t / g) ≤ 1 := by
        have hs' := Real.sq_sqrt ht0
        nlinarith [Real.sqrt_nonneg (1 - t / g), div_nonneg ht.1 hg0.le]
      refine ⟨(1 - √(1 - t / g)) / 2, ⟨by linarith, ?_⟩, ?_⟩
      · linarith [Real.sqrt_nonneg (1 - t / g)]
      · exact (weight_roots hg0 ht.2).mpr (Or.inl rfl)
  obtain ⟨p, hp, hps⟩ := hex
  let x : ℂ := Real.sqrt p
  let y : ℂ := Real.sqrt (1 - p)
  have hx : ‖x‖ ^ 2 = p := by
    simp [x, abs_of_nonneg (Real.sqrt_nonneg p), Real.sq_sqrt hp.1]
  have hy : ‖y‖ ^ 2 = 1 - p := by
    simp [y, abs_of_nonneg (Real.sqrt_nonneg (1 - p)), Real.sq_sqrt (sub_nonneg.mpr hp.2)]
  have hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by rw [hx, hy]; ring
  exact ⟨x, y, hxy, planeUnit he hf hef x y hxy, by simpa only [hx] using hps⟩

private theorem strict_deadline {g r : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) g) (k : ℕ) :
    let s := min g (1 / ((k : ℝ) + 1))
    r ≠ s → r * (1 - r) ^ k < s * (1 - s) ^ k := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, div_one, min_eq_left hg.2, pow_zero, mul_one]
    exact fun h => lt_of_le_of_ne hr.2 h
  | succ m =>
    let c : ℝ := 1 / ((m : ℝ) + 1 + 1)
    let s := min g c
    let D : ℝ → ℝ := fun t => t * (1 - t) ^ (m + 1)
    have hd : 0 < (m : ℝ) + 1 + 1 := by positivity
    have hc0 : 0 ≤ c := by positivity
    have hc1 : c ≤ 1 := (div_le_one hd).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hs0 : 0 ≤ s := le_min hg.1 hc0
    have hcs : s ≤ c := min_le_right _ _
    have hcont : Continuous D := by unfold D; fun_prop
    have hder (t : ℝ) : deriv D t = (1 - t)^m * (1 - ((m : ℝ) + 1 + 1)*t) := by
      have hbase := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h := (hasDerivAt_id t).mul (hbase.pow (m + 1))
      change HasDerivAt D _ t at h
      rw [h.deriv]
      simp only [id_eq, Pi.sub_apply, Pi.pow_apply, zero_sub, Nat.cast_add,
        Nat.cast_one, Nat.add_sub_cancel, pow_succ' _ m]
      ring
    have hincr : StrictMonoOn D (Set.Icc 0 c) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      have ht1 := ht.2.trans_le hc1
      have htc : t * ((m : ℝ) + 1 + 1) < 1 := (lt_div_iff₀ hd).mp ht.2
      rw [hder]
      exact mul_pos (pow_pos (sub_pos.mpr ht1) _) (by linarith)
    have hdecr : StrictAntiOn D (Set.Icc c 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      have hct : 1 < t * ((m : ℝ) + 1 + 1) := (div_lt_iff₀ hd).mp ht.1
      rw [hder]
      exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr ht.2) _) (by linarith)
    simp only [Nat.cast_succ]
    change r ≠ s → D r < D s
    intro hne
    rcases lt_or_gt_of_ne hne with hrs | hsr
    · exact hincr ⟨hr.1, hrs.le.trans hcs⟩ ⟨hs0, hcs⟩ hrs
    · have hcg : c ≤ g := by
        by_contra! hgc
        exact (hsr.trans_le hr.2).not_ge (min_eq_left hgc.le).ge
      have eqs : s = c := min_eq_right hcg
      rw [eqs] at hsr ⊢
      exact hdecr ⟨le_rfl, hc1⟩ ⟨hsr.le, hr.2.trans hg.2⟩ hsr

include he hf hef hlam hmu in
/-- The sharp deadline bound, equality weights, and attainment for the same eigenvector pair. -/
theorem sharp_deadline (N : ℕ) (hN : 1 ≤ N) :
    let g := ‖lam - mu‖ ^ 2 / 4
    let s := min g (1 / (N : ℝ))
    let best := s * (1 - s) ^ (N - 1)
    (∀ (x y : ℂ), ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 →
      let p := ‖x‖ ^ 2
      let r := 4 * p * (1 - p) * g
      let tail := survivalProbability U (x • e + y • f) N
      tail ≤ best ∧ (tail = best ↔ r = s) ∧
        (0 < g → (tail = best ↔
          p = (1 - √(1 - s / g)) / 2 ∨ p = (1 + √(1 - s / g)) / 2))) ∧
    ∃ x y : ℂ, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 ∧ ‖x • e + y • f‖ = 1 ∧
      survivalProbability U (x • e + y • f) N = best := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  dsimp only
  simp only [Nat.cast_succ]
  let g := ‖lam - mu‖ ^ 2 / 4
  let s := min g (1 / ((k : ℝ) + 1))
  let best := s * (1 - s) ^ k
  have hg : g ∈ Set.Icc (0 : ℝ) 1 := chord_bound U he hf hlam hmu
  have hs0 : 0 ≤ s := le_min hg.1 (by positivity)
  have hsg : s ≤ g := min_le_left _ _
  have bound (x y : ℂ) (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) :
      let p := ‖x‖ ^ 2
      let r := 4 * p * (1 - p) * g
      let tail := survivalProbability U (x • e + y • f) (k + 1)
      tail ≤ best ∧ (tail = best ↔ r = s) ∧
        (0 < g → (tail = best ↔
          p = (1 - √(1 - s / g)) / 2 ∨ p = (1 + √(1 - s / g)) / 2)) := by
    dsimp only
    let p := ‖x‖ ^ 2
    let r := 4 * p * (1 - p) * g
    have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by dsimp [p]; nlinarith⟩
    have hr : r ∈ Set.Icc (0 : ℝ) g := miss_bounds hp hg.1
    have htail : survivalProbability U (x • e + y • f) (k + 1) = r * (1 - r) ^ k :=
      (two_phase_law U he hf hef hlam hmu x y hxy).1 k
    have hlt (hne : r ≠ s) : r * (1 - r) ^ k < best := strict_deadline hg hr k hne
    have heq : survivalProbability U (x • e + y • f) (k + 1) = best ↔ r = s := by
      rw [htail]
      exact ⟨fun h => by by_contra hne; exact (hlt hne).ne h,
        fun h => by simp only [best, h]⟩
    refine ⟨?_, heq, fun hg0 => heq.trans (weight_roots hg0 hsg)⟩
    by_cases h : r = s
    · exact (heq.mpr h).le
    · exact htail.trans_le (hlt h).le
  refine ⟨bound, ?_⟩
  obtain ⟨x, y, hxy, hv, hmiss⟩ := realize_miss he hf hef hg.1 ⟨hs0, hsg⟩
  exact ⟨x, y, hxy, hv, (bound x y hxy).2.1.mpr hmiss⟩

include he hf hef hlam hmu in
private theorem excess_sums (x y : ℂ) (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) (k : ℕ) :
    let v := x • e + y • f
    let p := ‖x‖ ^ 2
    let r := 4 * p * (1 - p) * (‖lam - mu‖ ^ 2 / 4)
    let excess := if r = 0 then 0 else (1 - r) ^ k
    HasSum (fun n : ℕ => survivalProbability U v (k + 1 + n)) excess ∧
      HasSum (fun n : ℕ => ((n : ℝ) + 1) * returnProbability U v (k + 1 + n + 1)) excess := by
  dsimp only
  let v := x • e + y • f
  let p := ‖x‖ ^ 2
  let r := 4 * p * (1 - p) * (‖lam - mu‖ ^ 2 / 4)
  let q := 1 - r
  change HasSum (fun n : ℕ => survivalProbability U v (k + 1 + n))
      (if r = 0 then 0 else q ^ k) ∧
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * returnProbability U v (k + 1 + n + 1))
      (if r = 0 then 0 else q ^ k)
  obtain ⟨hs, _, hp⟩ := two_phase_law U he hf hef hlam hmu x y hxy
  have hS (n : ℕ) : survivalProbability U v (k + 1 + n) = r * q ^ k * q ^ n := by
    rw [show k + 1 + n = (k + n) + 1 by omega, hs (k + n), pow_add, ← mul_assoc]
  have hP (n : ℕ) : returnProbability U v (k + 1 + n + 1) = r ^ 2 * q ^ k * q ^ n := by
    rw [show k + 1 + n + 1 = (k + n) + 2 by omega, hp (k + n), pow_add, ← mul_assoc]
  by_cases hz : r = 0
  · rw [ite_eq_left hz]
    simpa only [hS, hP, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero] using And.intro
        (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
        (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  · have hg := chord_bound U he hf hlam hmu
    have hweight : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by dsimp [p]; nlinarith⟩
    have hr := miss_bounds hweight hg.1
    have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
    have hq0 : 0 ≤ q := sub_nonneg.mpr (hr.2.trans hg.2)
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
    have hqr : 1 - q = r := by dsimp [q]; ring
    simp only [ite_eq_right hz]
    constructor
    · have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (r * q ^ k)
      rw [hqr, show (r * q ^ k) * r⁻¹ = q ^ k by field_simp] at h
      simpa only [hS] using h
    · have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hqn).mul_left (r ^ 2 * q ^ k)
      rw [hqr, show r ^ 2 * q ^ k * (1 / r ^ (1 + 1)) = q ^ k by field_simp; ring] at h
      convert h using 1
      ext n
      rw [hP, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
      ring

include he hf hef hlam hmu in
/-- Expected excess probes by both actual series, with strict ordering for positive misses. -/
theorem excess_probes (x y : ℂ) (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) (N : ℕ) (hN : 1 ≤ N) :
    let v := x • e + y • f
    let g := ‖lam - mu‖ ^ 2 / 4
    let p := ‖x‖ ^ 2
    let r := 4 * p * (1 - p) * g
    let excess := if r = 0 then 0 else (1 - r) ^ (N - 1)
    HasSum (fun n : ℕ => survivalProbability U v (N + n)) excess ∧
      HasSum (fun n : ℕ => ((n : ℝ) + 1) * returnProbability U v (N + n + 1)) excess ∧
      (∀ (x' y' : ℂ), ‖x'‖ ^ 2 + ‖y'‖ ^ 2 = 1 →
        let p' := ‖x'‖ ^ 2
        let r' := 4 * p' * (1 - p') * g
        2 ≤ N → 0 < r → r < r' →
          (∑' n : ℕ, survivalProbability U (x' • e + y' • f) (N + n)) < excess) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨hs, hp⟩ := excess_sums U he hf hef hlam hmu x y hxy k
  refine ⟨hs, hp, ?_⟩
  intro x' y' hxy'
  dsimp only
  let g := ‖lam - mu‖ ^ 2 / 4
  let r := 4 * ‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) * g
  let r' := 4 * ‖x'‖ ^ 2 * (1 - ‖x'‖ ^ 2) * g
  intro hN2 (hr0 : 0 < r) (hrr' : r < r')
  have hsum := (excess_sums U he hf hef hlam hmu x' y' hxy' k).1.tsum_eq
  change (∑' n : ℕ, survivalProbability U (x' • e + y' • f) (k + 1 + n)) <
    if r = 0 then 0 else (1 - r) ^ k
  change (∑' n : ℕ, survivalProbability U (x' • e + y' • f) (k + 1 + n)) =
    (if r' = 0 then 0 else (1 - r') ^ k) at hsum
  rw [hsum, ite_eq_right (hr0.trans hrr').ne', ite_eq_right hr0.ne']
  have hg : g ∈ Set.Icc (0 : ℝ) 1 := chord_bound U he hf hlam hmu
  have hp' : ‖x'‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have hr' : r' ≤ 1 := (miss_bounds hp' hg.1).2.trans hg.2
  exact pow_lt_pow_left₀ (sub_lt_sub_left hrr' 1) (sub_nonneg.mpr hr') (by omega)

#print axioms two_phase_law
#print axioms sharp_deadline
#print axioms excess_probes

end D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredTwoPhaseDeadline
