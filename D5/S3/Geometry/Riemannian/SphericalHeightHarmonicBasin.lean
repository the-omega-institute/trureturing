/- GID: D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin
   generality: G
   mirror-B: D5/B/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: South-pole convergence and landing for harmonic spherical height steps. -/

import D5.S3.Geometry.Riemannian.SphericalHeightBasin

/-! The basin and exceptional latitudes of the nonautonomous normalized step. -/

open Filter Set Real
open scoped InnerProductSpace Topology

namespace D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin

open SphericalHeightRetraction SphericalHeightBasin

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The offset time at iteration n. -/
def time (N : ℝ) (n : ℕ) : ℝ := (n : ℝ) + N

/-- The step approaches the critical value two. -/
def stepSize (c N : ℝ) (n : ℕ) : ℝ := 2 - c / time N n

/-- Iterate the normalized spherical height step at the current step size. -/
def orbit (p x : E) (c N : ℝ) : ℕ → E
  | 0 => x
  | n + 1 => step p (stepSize c N n) (orbit p x c N n)

public theorem time_pos {c N : ℝ} (hc : 0 ≤ c) (hN : c < N) (n : ℕ) :
    0 < time N n := by
  have hN0 := hc.trans_lt hN
  unfold time
  positivity

public theorem stepSize_mem {c N : ℝ} (hc : 0 ≤ c) (hN : c < N) (n : ℕ) :
    stepSize c N n ∈ Ioc 1 2 := by
  have ht := time_pos hc hN n
  have hlt : c < time N n := hN.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact ⟨by unfold stepSize; linarith [(div_lt_one ht).2 hlt],
    sub_le_self _ (div_nonneg hc ht.le)⟩

private theorem stepSize_mono {c N : ℝ} (hc : 0 ≤ c) (hN : c < N) :
    Monotone (stepSize c N) := by
  intro n m hnm
  unfold stepSize
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left hc (time_pos hc hN n)
    (add_le_add_left (Nat.cast_le.mpr hnm) N)

public theorem time_tendsto (N : ℝ) : Tendsto (time N) atTop atTop :=
  tendsto_atTop_add_const_right atTop N tendsto_natCast_atTop_atTop

public theorem stepSize_tendsto (c N : ℝ) : Tendsto (stepSize c N) atTop (𝓝 2) := by
  have h := (tendsto_inv_atTop_zero.comp (time_tendsto N)).const_mul c
  unfold stepSize
  simpa only [div_eq_mul_inv, mul_zero, sub_zero, Function.comp_def] using
    tendsto_const_nhds.sub h

public theorem unit_orbit {p x : E} (hx : ‖x‖ = 1) (c N : ℝ) (n : ℕ) :
    ‖orbit p x c N n‖ = 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact (step_geometry (p := p) ih _).2.2.1

public theorem radius_orbit_succ {p x : E} {c N : ℝ} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hc : 0 ≤ c) (hN : c < N) (n : ℕ) :
    radius p (orbit p x c N (n + 1)) = radialStep (stepSize c N n) (radius p (orbit p x c N n)) :=
  radius_step hp (unit_orbit hx c N n) (zero_le_one.trans (stepSize_mem hc hN n).1.le)

public theorem error_sq {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    ‖x + p‖ ^ 2 = 2 - 2 * cos (radius p x) := by
  have h := abs_le.mp (show |⟪p, x⟫_ℝ| ≤ 1 by simpa [hp, hx] using abs_real_inner_le_norm p x)
  rw [radius, cos_arccos (by linarith [h.2]) (by linarith [h.1]),
    norm_add_sq_real, hp, hx, real_inner_comm x p]
  ring

private theorem radius_tendsto {p x : E} {c N : ℝ} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) (hc : 0 ≤ c) (hN : c < N) :
    Tendsto (fun n => radius p (orbit p x c N n)) atTop (𝓝 0) := by
  let r := fun n => radius p (orbit p x c N n)
  have h0 (n : ℕ) : 0 ≤ r n := arccos_nonneg _
  have hsucc (n : ℕ) : r (n + 1) = radialStep (stepSize c N n) (r n) :=
    radius_orbit_succ hp hx hc hN n
  have hnorth : r 0 < π := (radius_lt_pi_iff hp hx).2 hn
  have hle (n : ℕ) (hrπ : r n < π) : r (n + 1) ≤ r n := by
    rw [hsucc]
    by_cases hz : r n = 0
    · simp [hz, radialStep, turning]
    · exact (radialStep_lt_self (by linarith [(stepSize_mem hc hN n).1])
        (stepSize_mem hc hN n).2 ⟨lt_of_le_of_ne (h0 n) (Ne.symm hz), hrπ⟩).le
  have hmem (n : ℕ) : r n < π := by
    induction n with
    | zero => exact hnorth
    | succ n ih => exact (hle n ih).trans_lt ih
  have ha : Antitone r := antitone_nat_of_succ_le fun n => hle n (hmem n)
  let L := ⨅ n, r n
  have hlim : Tendsto r atTop (𝓝 L) :=
    tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩
  have hL0 : 0 ≤ L := le_ciInf h0
  have hLπ : L < π := (ha.le_of_tendsto hlim 0).trans_lt hnorth
  have ht : Tendsto (fun n => radialStep (stepSize c N n) (r n)) atTop
      (𝓝 (radialStep 2 L)) :=
    (hlim.sub (continuous_arctan.continuousAt.tendsto.comp
      ((stepSize_tendsto c N).mul (continuous_sin.continuousAt.tendsto.comp hlim)))).abs
  have hfix : radialStep 2 L = L :=
    tendsto_nhds_unique (ht.congr fun n => (hsucc n).symm)
      (hlim.comp (tendsto_add_atTop_nat 1))
  have hz : L = 0 := by
    by_contra h
    exact (radialStep_lt_self (by norm_num) le_rfl
      ⟨lt_of_le_of_ne hL0 (Ne.symm h), hLπ⟩).ne hfix
  simpa [hz] using hlim

/-- A unit start converges to the south pole exactly when it differs from the north pole.
Any finite arrival at the south pole persists. -/
theorem south_basin {p x : E} {c N : ℝ} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hc : 0 ≤ c) (hN : c < N) :
    (Tendsto (orbit p x c N) atTop (𝓝 (-p)) ↔ x ≠ p) ∧
      ∀ k, orbit p x c N k = -p → ∀ m, orbit p x c N (k + m) = -p := by
  constructor
  · constructor
    · intro hs he
      subst x
      have hnorth : orbit p p c N = fun _ => p := by
        funext n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [orbit, ih]
          exact (step_fixed_iff hp hp _).2 (Or.inr (Or.inl rfl))
      rw [hnorth] at hs
      have hpneg : p = -p := tendsto_nhds_unique tendsto_const_nhds hs
      have hzero : (2 : ℝ) • p = 0 := by
        simpa only [two_smul, neg_add_cancel] using congrArg (· + p) hpneg
      have hnorm := congrArg norm hzero
      norm_num [norm_smul, hp] at hnorm
    · intro hn
      rw [tendsto_iff_dist_tendsto_zero]
      have hcos := continuous_cos.continuousAt.tendsto.comp (radius_tendsto hp hx hn hc hN)
      have h := (tendsto_const_nhds (x := (2 : ℝ))).sub (hcos.const_mul 2)
      have h' := continuous_sqrt.continuousAt.tendsto.comp h
      simpa only [Function.comp_def, ← error_sq hp (unit_orbit hx c N _), sqrt_sq (norm_nonneg _),
        dist_eq_norm, sub_neg_eq_add, cos_zero, mul_one, sub_self, sqrt_zero] using h'
  · intro k hk m
    induction m with
    | zero => simpa using hk
    | succ m ih =>
      rw [Nat.add_succ, orbit, ih]
      exact (step_fixed_iff hp (by simpa only [norm_neg] using hp) _).2 (Or.inr (Or.inr rfl))

public theorem inner_step_bound {c N r : ℝ} (hc : 0 ≤ c) (hN : c < N) (n : ℕ)
    (hr : r ∈ Ioo 0 (reversalRadius (stepSize c N n))) :
    0 < radialStep (stepSize c N n) r ∧
      radialStep (stepSize c N n) r < (stepSize c N n - 1) * r := by
  have hη := (stepSize_mem hc hN n).1
  have hi := radialStep_inner hη hr
  have hπ : r < π := by linarith [hr.2, (reversalRadius_bounds hη).2, pi_pos]
  have hpos : 0 < stepSize c N n := by linarith
  have hlt : turning (stepSize c N n) r < stepSize c N n * r :=
    (arctan_le_self (mul_nonneg hpos.le (sin_pos_of_pos_of_lt_pi hr.1 hπ).le)).trans_lt
      (mul_lt_mul_of_pos_left (sin_lt hr.1) hpos)
  refine ⟨hi.2.1, ?_⟩
  rw [hi.1, sub_mul, one_mul]
  linarith

private theorem inner_next_mem {c N r : ℝ} (hc : 0 ≤ c) (hN : c < N) (n : ℕ)
    (hr : r ∈ Ioo 0 (reversalRadius (stepSize c N n))) :
    radialStep (stepSize c N n) r ∈ Ioo 0 (reversalRadius (stepSize c N (n + 1))) := by
  have hη := (stepSize_mem hc hN n).1
  have hi := (radialStep_inner hη hr).2
  have hmono : reversalRadius (stepSize c N n) ≤ reversalRadius (stepSize c N (n + 1)) := by
    apply arccos_le_arccos
    apply one_div_le_one_div_of_le (zero_lt_one.trans hη)
    exact stepSize_mono hc hN (Nat.le_succ n)
  exact ⟨hi.1, hi.2.trans_le hmono⟩

public theorem inner_orbit {p x : E} {c N : ℝ} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hc : 0 ≤ c) (hN : c < N) {m : ℕ}
    (hr : radius p (orbit p x c N m) ∈ Ioo 0 (reversalRadius (stepSize c N m))) (n : ℕ) :
    radius p (orbit p x c N (m + n)) ∈ Ioo 0 (reversalRadius (stepSize c N (m + n))) := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    rw [Nat.add_succ, radius_orbit_succ hp hx hc hN]
    exact inner_next_mem hc hN _ ih

/-- A positive radius lands in one step exactly at the current reversal latitude. -/
theorem landing_iff_reversal {p x : E} {c N : ℝ} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hc : 0 ≤ c) (hN : c < N) (n : ℕ) (hs : orbit p x c N n ≠ -p) :
    orbit p x c N (n + 1) = -p ↔
      radius p (orbit p x c N n) = reversalRadius (stepSize c N n) := by
  let η := stepSize c N n
  let r := radius p (orbit p x c N n)
  have hη : 1 < η := (stepSize_mem hc hN n).1
  have hr0 : 0 < r := lt_of_le_of_ne (arccos_nonneg _) (fun h =>
    hs ((radius_eq_zero_iff hp (unit_orbit hx c N n)).1 h.symm))
  rw [← radius_eq_zero_iff hp (unit_orbit hx c N (n + 1)), radius_orbit_succ hp hx hc hN]
  change radialStep η r = 0 ↔ r = reversalRadius η
  have hmem : reversalRadius η ∈ Icc (reversalRadius η) π :=
    ⟨le_rfl, by linarith [(reversalRadius_bounds hη).2, pi_pos]⟩
  have hzero : outerStep η (reversalRadius η) = 0 := by
    simp [outerStep, turning_at_reversal hη]
  constructor
  · intro hz
    by_cases hr : r < reversalRadius η
    · exact False.elim ((radialStep_inner hη ⟨hr0, hr⟩).2.1.ne' hz)
    · exact (outerStep_bijective hη).1.injOn ⟨le_of_not_gt hr, arccos_le_pi _⟩ hmem
        ((abs_eq_zero.mp hz).trans hzero.symm)
  · intro he
    rw [he]
    exact abs_eq_zero.mpr hzero


/-- Radius at time n that first reaches zero k steps later, using the outer inverses. -/
def landingRadius (c N : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, n =>
    Function.invFunOn (outerStep (stepSize c N n)) (Icc (reversalRadius (stepSize c N n)) π)
      (landingRadius c N k (n + 1))

private theorem landingRadius_data {c N : ℝ} (hc : 0 ≤ c) (hN : c < N) :
    ∀ k n, landingRadius c N k n ∈ Ico 0 π ∧
      (landingRadius c N (k + 1) n ∈ Icc (reversalRadius (stepSize c N n)) π ∧
        outerStep (stepSize c N n) (landingRadius c N (k + 1) n) =
          landingRadius c N k (n + 1)) := by
  have hmem (k : ℕ) : ∀ n, landingRadius c N k n ∈ Ico 0 π := by
    induction k with
    | zero => exact fun n => ⟨le_rfl, pi_pos⟩
    | succ k ih =>
      intro n
      have hη := (stepSize_mem hc hN n).1
      have ht := ih (n + 1)
      have hh := Function.invFunOn_pos ((outerStep_bijective hη).2.surjOn ⟨ht.1, ht.2.le⟩)
      change landingRadius c N (k + 1) n ∈ Icc _ π ∧
        outerStep _ (landingRadius c N (k + 1) n) = landingRadius c N k (n + 1) at hh
      refine ⟨(reversalRadius_bounds hη).1.le.trans hh.1.1, lt_of_le_of_ne hh.1.2 ?_⟩
      intro he
      rw [he, outerStep, turning, sin_pi, mul_zero, arctan_zero, sub_zero] at hh
      exact ht.2.ne hh.2.symm
  intro k n
  have h := hmem k (n + 1)
  exact ⟨hmem k n, Function.invFunOn_pos
    ((outerStep_bijective (stepSize_mem hc hN n).1).2.surjOn ⟨h.1, h.2.le⟩)⟩

/-- The backward outer compositions characterize every finite first arrival. -/
theorem first_south_iff {p x : E} {c N : ℝ} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hc : 0 ≤ c) (hN : c < N) (k : ℕ) :
    (orbit p x c N k = -p ∧ ∀ j < k, orbit p x c N j ≠ -p) ↔
      radius p x = landingRadius c N k 0 := by
  let r := fun n => radius p (orbit p x c N n)
  let first := fun n k => r (n + k) = 0 ∧ ∀ j < k, r (n + j) ≠ 0
  have hr (n : ℕ) : r n = 0 ↔ orbit p x c N n = -p :=
    radius_eq_zero_iff hp (unit_orbit hx c N n)
  have hs (n k : ℕ) : first n (k + 1) ↔ r n ≠ 0 ∧ first (n + 1) k := by
    constructor
    · rintro ⟨h, ht⟩
      refine ⟨by simpa using ht 0 (Nat.zero_lt_succ k), ?_, ?_⟩
      · simpa [show n + 1 + k = n + (k + 1) by omega] using h
      · intro j hj
        simpa [show n + (j + 1) = n + 1 + j by omega] using ht (j + 1) (by omega)
    · rintro ⟨h0, h, ht⟩
      refine ⟨by simpa [show n + (k + 1) = n + 1 + k by omega] using h, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using h0
      | succ j => simpa [show n + (j + 1) = n + 1 + j by omega] using ht j (by omega)
  have hf (k : ℕ) : ∀ n, first n k ↔ r n = landingRadius c N k n := by
    induction k with
    | zero => intro n; simp [first, landingRadius]
    | succ k ih =>
      intro n
      have hη := (stepSize_mem hc hN n).1
      obtain ⟨_, hmem, hθ⟩ := landingRadius_data hc hN k n
      have hnext : r (n + 1) = radialStep (stepSize c N n) (r n) :=
        radius_orbit_succ hp hx hc hN n
      rw [hs, ih]
      constructor
      · rintro ⟨h0, h1⟩
        have hout : r n ∈ Icc (reversalRadius (stepSize c N n)) π := by
          refine ⟨le_of_not_gt fun hlt => ?_, arccos_le_pi _⟩
          have h := (inner_orbit hp hx hc hN
            (m := n) ⟨lt_of_le_of_ne (arccos_nonneg _) (Ne.symm h0), hlt⟩ (k + 1)).1
          have he : first n (k + 1) := (hs n k).2 ⟨h0, (ih (n + 1)).2 h1⟩
          exact h.ne' he.1
        apply (outerStep_bijective hη).2.injOn hout hmem
        exact (outerStep_eq_radial hη hout).symm.trans (hnext.symm.trans (h1.trans hθ.symm))
      · intro he
        refine ⟨((reversalRadius_bounds hη).1.trans_le (he ▸ hmem.1)).ne', ?_⟩
        rw [hnext, he, outerStep_eq_radial hη hmem, hθ]
  have hzero : r 0 = radius p x := rfl
  simpa only [first, Nat.zero_add, Ne, hr, hzero] using hf k 0

end

end D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin
