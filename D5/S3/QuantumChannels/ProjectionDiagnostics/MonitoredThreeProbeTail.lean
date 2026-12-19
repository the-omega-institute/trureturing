/- GID: D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail
   generality: G
   mirror-B: D5/B/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail.two_probes_determine_claim; result=D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail.two_probes_insufficient; claim=D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredThreeProbeTail.two_probes_determine_claim
   digest: Three probabilities identify delayed monitored return with a two-dimensional surviving space. -/

/-
proof_shape: three_probes_determine and two_probes_insufficient: content.
escape_witness: probe probabilities lose phase but determine the remaining phase up to conjugation.
admission_basis: escape-witness, research issue #44003 and Quantum Geometry Chapter 7.3.
The exact three-dimensional unitary construction refutes the two-probe sufficiency claim.
direct_frozen_dependencies: CyclicMonitoredContraction and MonitoredReturnConservation.
-/

import D5.S3.QuantumChannels.ProjectionDiagnostics.CyclicMonitoredContraction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
noncomputable section
open scoped InnerProductSpace
namespace D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail

open MonitoredReturnConservation CyclicMonitoredContraction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]

private def tailState (a b c : ℂ) (s : ℝ) : ℕ → ℂ × ℂ
  | 0 => (1, 0)
  | n + 1 =>
      let (x, y) := tailState a b c s n
      (-star a * (b * x + s * c * y), s * x - star b * c * y)

private def tailReadout (a b c : ℂ) (s : ℝ) (n : ℕ) : ℂ :=
  b * (tailState a b c s n).1 + s * c * (tailState a b c s n).2

private theorem gaugeState (a b c u v : ℂ) (s : ℝ)
    (hu : star u * u = 1) (hv : star v * v = 1) (n : ℕ) :
    tailState (u * a) (u * v * b) (u * v ^ 2 * c) s n =
      (v ^ n * (tailState a b c s n).1, v ^ n * star v * (tailState a b c s n).2) := by
  have hv' : v * star v = 1 := by rwa [mul_comm]
  induction n with
  | zero => simp [tailState]
  | succ n ih =>
    rcases hs : tailState a b c s n with ⟨x, y⟩
    rw [tailState, tailState, ih, hs]
    simp only [star_mul, pow_succ, Prod.mk.injEq]
    constructor
    · calc
        _ = (star u * u) * (v ^ n * v) *
            (-star a * (b * x + (v * star v) * s * c * y)) := by ring
        _ = _ := by rw [hu, hv']; ring
    · calc
        _ = v ^ n * (s * x - (star u * u) * (v * star v)^2 * star b * c * y) := by ring
        _ = v ^ n * (s * x - star b * c * y) := by rw [hu, hv']; ring
        _ = (v * star v) * (v ^ n * (s * x - star b * c * y)) := by rw [hv', one_mul]
        _ = _ := by ring

private theorem gaugeReadout (a b c u v : ℂ) (s : ℝ)
    (hu : star u * u = 1) (hv : star v * v = 1) (n : ℕ) :
    tailReadout (u * a) (u * v * b) (u * v ^ 2 * c) s n =
      u * v ^ (n + 1) * tailReadout a b c s n := by
  have hv' : v * star v = 1 := by rwa [mul_comm]
  rw [tailReadout, gaugeState _ _ _ _ _ _ hu hv, tailReadout, pow_succ]
  calc
    _ = u * (v ^ n * v) * (b * (tailState a b c s n).1 +
          (v * star v) * s * c * (tailState a b c s n).2) := by ring
    _ = _ := by rw [hv', one_mul, pow_succ]

private theorem conjugateState (a b c : ℂ) (s : ℝ) (n : ℕ) :
    tailState (star a) (star b) (star c) s n =
      (star (tailState a b c s n).1, star (tailState a b c s n).2) := by
  induction n with
  | zero => simp [tailState]
  | succ n ih =>
    rcases hs : tailState a b c s n with ⟨x, y⟩
    rw [tailState, tailState, ih, hs]
    simp only [Prod.mk.injEq, star_mul, star_add, star_sub,
      Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_conj]
    constructor <;> ring

private theorem conjugateReadout (a b c : ℂ) (s : ℝ) (n : ℕ) :
    tailReadout (star a) (star b) (star c) s n = star (tailReadout a b c s n) := by
  rw [tailReadout, conjugateState, tailReadout]
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private theorem unit_mul_star {z : ℂ} (h : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

private theorem turnToReal {z : ℂ} (hz : z ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne']

private theorem turnToOne {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * c = 1 :=
  ⟨star c, (Complex.norm_conj c).trans hc, by rw [mul_comm, unit_mul_star hc]⟩

private theorem unitSqrt {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ v ^ 2 = z := by
  have hnorm : Complex.normSq z = 1 := by
    rw [← Complex.sq_norm, hz, one_pow]
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, pow_two] using hnorm
  by_cases h : z.re = -1
  · have hi : z.im = 0 := by
      have hi2 : z.im ^ 2 = 0 := by rw [h] at hn; nlinarith
      nlinarith
    refine ⟨Complex.I, Complex.norm_I, ?_⟩
    rw [Complex.I_sq]
    exact Complex.ext (by simp [h]) (by simp [hi])
  have hpos : 0 < (1 + z.re) / 2 := by
    have hre : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
    linarith [lt_of_le_of_ne hre (Ne.symm h)]
  let x := Real.sqrt ((1 + z.re) / 2)
  let y := z.im / (2 * x)
  have hx : 0 < x := Real.sqrt_pos_of_pos hpos
  have hx2 : x ^ 2 = (1 + z.re) / 2 := Real.sq_sqrt hpos.le
  have hxy : 2 * x * y = z.im := by
    rw [mul_comm, div_mul_cancel₀ _ (by positivity : 2 * x ≠ 0)]
  have hy2 : y ^ 2 = (1 - z.re) / 2 := by
    dsimp [y]
    rw [div_pow, div_eq_iff (by positivity : (2 * x) ^ 2 ≠ 0)]
    calc
      z.im ^ 2 = 1 - z.re ^ 2 := by linarith
      _ = (1 - z.re) / 2 * (2 * x) ^ 2 := by
        rw [mul_pow, hx2]
        ring
  let v : ℂ := ⟨x, y⟩
  have e : v ^ 2 = z := by
    rw [pow_two]
    apply Complex.ext
    · change (v * v).re = z.re
      rw [Complex.mul_re]
      change x * x - y * y = z.re
      nlinarith
    · change (v * v).im = z.im
      rw [Complex.mul_im]
      change x * y + y * x = z.im
      nlinarith
  have hv := congrArg (fun w : ℂ => ‖w‖) e
  rw [norm_pow, hz] at hv
  exact ⟨v, by nlinarith [norm_nonneg v], e⟩

private theorem normalizeNonzero {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u * a = (‖a‖ : ℂ) ∧
      u * v * b = (‖b‖ : ℂ) := by
  obtain ⟨u, hu, hau⟩ := turnToReal ha
  have hne : u * b ≠ 0 := mul_ne_zero (by intro h; simp [h] at hu) hb
  obtain ⟨v, hv, hbv⟩ := turnToReal hne
  refine ⟨u, v, hu, hv, hau, ?_⟩
  rw [show u * v * b = v * (u * b) by ring, hbv, norm_mul, hu, one_mul]

private theorem normalizeZero {a b c : ℂ} (hz : a = 0 ∨ b = 0) (hc : ‖c‖ = 1) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u * a = (‖a‖ : ℂ) ∧
      u * v * b = (‖b‖ : ℂ) ∧ u * v ^ 2 * c = 1 := by
  obtain ⟨t, ht, htc⟩ := turnToOne hc
  rcases hz with rfl | rfl
  · by_cases hb : b = 0
    · subst b
      exact ⟨t, 1, ht, norm_one, by simp, by simp, by simpa using htc⟩
    obtain ⟨z, hz, hzb⟩ := turnToReal hb
    have hz' : z ≠ 0 := by intro h; simp [h] at hz
    let v := t / z
    have hv : ‖v‖ = 1 := by simp [v, ht, hz]
    have hv' : v ≠ 0 := by intro h; simp [h] at hv
    let u := z / v
    have hu : ‖u‖ = 1 := by simp [u, hv, hz]
    have huv : u * v = z := div_mul_cancel₀ _ hv'
    have hzv : z * v = t := by simpa [v, mul_comm] using div_mul_cancel₀ t hz'
    refine ⟨u, v, hu, hv, by simp, by rwa [huv], ?_⟩
    rw [show u * v ^ 2 = (u * v) * v by ring, huv, hzv, htc]
  · by_cases ha : a = 0
    · subst a
      exact ⟨t, 1, ht, norm_one, by simp, by simp, by simpa using htc⟩
    obtain ⟨u, hu, hau⟩ := turnToReal ha
    have hu' : u ≠ 0 := by intro h; simp [h] at hu
    obtain ⟨v, hv, hvs⟩ := unitSqrt (z := t / u) (by simp [ht, hu])
    refine ⟨u, v, hu, hv, hau, by simp, ?_⟩
    rw [hvs, mul_comm u (t/u), div_mul_cancel₀ _ hu', htc]

private theorem eq_or_conj_of_re {c d : ℂ}
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (hre : c.re = d.re) : c = d ∨ c = star d := by
  have hn : ‖c‖ ^ 2 = ‖d‖ ^ 2 := by rw [hc, hd]
  simp only [Complex.sq_norm, Complex.normSq_apply, hre] at hn
  have him : c.im ^ 2 = d.im ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with h | h
  · exact Or.inl (Complex.ext hre h)
  · exact Or.inr (Complex.ext (by simpa [Complex.star_def] using hre)
      (by simpa [Complex.star_def] using h))

private theorem phaseReadoutRe {c d : ℂ} {q r : ℝ} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hq : 0 < q) (hr : 0 < r) (h : ‖(q : ℂ) * c - r‖ ^ 2 = ‖(q : ℂ) * d - r‖ ^ 2) :
    c.re = d.re := by
  have normFormula (z : ℂ) (hz : ‖z‖ = 1) :
      ‖(q : ℂ) * z - r‖ ^ 2 = q ^ 2 + r ^ 2 - 2 * q * r * z.re := by
    have hn : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hz]
      norm_num
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination q ^ 2 * hn
  rw [normFormula c hc, normFormula d hd] at h
  have hqr : (2 : ℝ) * q * r ≠ 0 := (by positivity : 0 < (2 : ℝ) * q * r).ne'
  apply mul_left_cancel₀ hqr
  linarith

private theorem same_norm_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 = y ^ 2) : x = y := by
  nlinarith

private theorem gaugeNorm (a b c u v : ℂ) (s : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (n : ℕ) :
    ‖tailReadout (u * a) (u * v * b) (u * v ^ 2 * c) s n‖ =
      ‖tailReadout a b c s n‖ := by
  rw [gaugeReadout _ _ _ _ _ _
    (by rw [mul_comm, unit_mul_star hu]) (by rw [mul_comm, unit_mul_star hv])]
  simp [hu, hv]

private theorem readoutZero (a b c : ℂ) (s : ℝ) :
    tailReadout a b c s 0 = b := by
  simp [tailReadout, tailState]

private theorem readoutOne (a b c : ℂ) (s : ℝ) :
    tailReadout a b c s 1 = (s : ℂ) ^ 2 * c - star a * b ^ 2 := by
  simp only [tailReadout, tailState, mul_one, mul_zero, add_zero, sub_zero]
  ring

private theorem tailDetermined {a b c a' b' c' : ℂ} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖) (s : ℝ) (hs : 0 < s)
    (h₁ : a ≠ 0 → b ≠ 0 →
      ‖tailReadout a b c s 1‖ ^ 2 = ‖tailReadout a' b' c' s 1‖ ^ 2) (n : ℕ) :
    ‖tailReadout a b c s n‖ = ‖tailReadout a' b' c' s n‖ := by
  by_cases hz : a = 0 ∨ b = 0
  · have hz' : a' = 0 ∨ b' = 0 := by
      rcases hz with hx | hy
      · exact Or.inl (norm_eq_zero.mp (ha.symm.trans (by simp [hx])))
      · exact Or.inr (norm_eq_zero.mp (hb.symm.trans (by simp [hy])))
    obtain ⟨u, v, hu, hv, hua, hvb, hvc⟩ := normalizeZero hz hc
    obtain ⟨u', v', hu', hv', hua', hvb', hvc'⟩ := normalizeZero hz' hc'
    rw [← gaugeNorm a b c u v s hu hv n, ← gaugeNorm a' b' c' u' v' s hu' hv' n,
      hua, hvb, hvc, hua', hvb', hvc', ha, hb]
  have an := (not_or.mp hz).1
  have bn := (not_or.mp hz).2
  have an' : a' ≠ 0 := norm_pos_iff.mp (ha ▸ norm_pos_iff.mpr an)
  have bn' : b' ≠ 0 := norm_pos_iff.mp (hb ▸ norm_pos_iff.mpr bn)
  obtain ⟨u, v, hu, hv, hua, hvb⟩ := normalizeNonzero an bn
  obtain ⟨u', v', hu', hv', hua', hvb'⟩ := normalizeNonzero an' bn'
  let z := u * v ^ 2 * c
  let z' := u' * v' ^ 2 * c'
  have hzn : ‖z‖ = 1 := by simp [z, hu, hv, hc]
  have hzn' : ‖z'‖ = 1 := by simp [z', hu', hv', hc']
  have hthird := h₁ an bn
  rw [← gaugeNorm a b c u v s hu hv 1, ← gaugeNorm a' b' c' u' v' s hu' hv' 1,
    hua, hvb, hua', hvb', ← ha, ← hb] at hthird
  change ‖tailReadout (‖a‖ : ℂ) (‖b‖ : ℂ) z s 1‖ ^ 2 =
    ‖tailReadout (‖a‖ : ℂ) (‖b‖ : ℂ) z' s 1‖ ^ 2 at hthird
  simp only [readoutOne, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul] at hthird
  have hre := phaseReadoutRe hzn hzn' (pow_pos hs 2)
    (mul_pos (norm_pos_iff.mpr an) (pow_pos (norm_pos_iff.mpr bn) 2)) hthird
  rw [← gaugeNorm a b c u v s hu hv n, ← gaugeNorm a' b' c' u' v' s hu' hv' n,
    hua, hvb, hua', hvb', ← ha, ← hb]
  change ‖tailReadout (‖a‖ : ℂ) (‖b‖ : ℂ) z s n‖ =
    ‖tailReadout (‖a‖ : ℂ) (‖b‖ : ℂ) z' s n‖
  rcases eq_or_conj_of_re hzn hzn' hre with h | h
  · rw [h]
  · rw [h]
    convert congrArg (fun w : ℂ => ‖w‖)
      (conjugateReadout (‖a‖ : ℂ) (‖b‖ : ℂ) z' s n) using 1 <;>
      simp

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
private theorem norm_add_orth {x y : E} (h : inner ℂ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

omit [CompleteSpace E] in
private theorem terminal_columns
    (U : E ≃ₗᵢ[ℂ] E) (v : E) (hv : ‖v‖ = 1)
    (m : ℕ) (hm : 1 ≤ m) (hd : m + 2 = Module.finrank ℂ (cyclicSpace U v))
    (hvan : ∀ j : ℕ, 0 < j → j < m → inner ℂ v ((U.toLinearMap ^ j) v) = 0) :
    let a := returnAmplitude U v m
    ∃ (f g : E) (b c : ℂ) (ρ s : ℝ), 0 < ρ ∧ 0 < s ∧
      ρ ^ 2 = 1 - ‖a‖ ^ 2 ∧ s ^ 2 = 1 - ‖b‖ ^ 2 ∧ ‖c‖ = 1 ∧
      inner ℂ v f = 0 ∧ inner ℂ v g = 0 ∧
      monitoredHistory U v m = (ρ : ℂ) • f ∧
      U f = ((ρ : ℂ) * b) • v + (-(star a) * b) • f + (s : ℂ) • g ∧
      U g = ((ρ : ℂ) * s * c) • v + (-(star a) * s * c) • f + (-(star b) * c) • g := by
  dsimp only
  let e := fun j : ℕ => (U.toLinearMap ^ j) v
  let T := monitoredStep U v
  let C := cyclicSpace U v
  let F := orbitHead U v m
  let L := survivingSpace U v m
  let a := inner ℂ v (e m)
  let w := T (e (m - 1))
  have hdim : m < Module.finrank ℂ (cyclicSpace U v) := by omega
  obtain ⟨enorm, eorth, hFC, hFd, Tapply, Tvorth, hmw, hwL, hwnz⟩ :=
    orbit_head_geometry U v hv m hm hdim hvan
  have e0 : e 0 = v := rfl
  have es (j : ℕ) : e (j + 1) = U (e j) := by simp [e, pow_succ']
  have eF {j : ℕ} (hj : j < m) : e j ∈ F := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have vF : v ∈ F := e0 ▸ eF (by omega : 0 < m)
  have hLd : Module.finrank ℂ L = 2 :=
    Submodule.finrank_add_inf_finrank_orthogonal' hFC (by simpa only [hFd] using hd)
  have hhead := history_eq_iterate_before U v hv m hvan
  have heend : e m = U (e (m - 1)) := by rw [← es, Nat.sub_add_cancel hm]
  have hw : w = e m - a • v := by rw [show w = T (e (m - 1)) from rfl, Tapply, ← heend]
  have inL {x : E} (hx : x ∈ C) (ho : ∀ j : ℕ, j < m → inner ℂ (e j) x = 0) : x ∈ L := by
    refine ⟨?_, hx⟩
    apply (Submodule.mem_orthogonal F x).2
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ho _ i.isLt
    | zero => simp
    | add y z _ _ hy hz => simp [inner_add_left, hy, hz]
    | smul b y _ hy => simp [inner_smul_left, hy]
  have haa : returnAmplitude U v m = a := by
    unfold returnAmplitude
    rw [hhead _ (by omega), ← heend]
  let ρ : ℝ := ‖w‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hwnz
  have hρ₀ : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  let f : E := (ρ : ℂ)⁻¹ • w
  have hfL : f ∈ L := L.smul_mem _ hwL
  have hfw : (ρ : ℂ) • f = w := by
    simp [f, smul_smul, hρ₀]
  have hfn : ‖f‖ = 1 := by
    rw [show f = (ρ : ℂ)⁻¹ • w from rfl, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    exact inv_mul_cancel₀ hρ.ne'
  have hvf : inner ℂ v f = 0 := (Submodule.mem_orthogonal F f).mp hfL.1 _ vF
  have hhv : inner ℂ v v = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    norm_num
  have hhf : inner ℂ f f = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hfn]
    norm_num
  have hlast : U (e (m-1)) = a • v + (ρ : ℂ) • f := by
    rw [← heend, hfw, hw]
    abel
  have hρ2 : ρ ^ 2 = 1 - ‖a‖ ^ 2 := by
    have h := norm_add_orth (x := a • v) (y := (ρ : ℂ) • f) (by
      simp only [inner_smul_left, inner_smul_right, hvf, mul_zero])
    rw [← hlast, U.norm_map, enorm, norm_smul, norm_smul, hv, hfn, Complex.norm_real,
      Real.norm_of_nonneg hρ.le] at h
    nlinarith
  let h : E := (ρ : ℂ) • v - star a • f
  have hUorth : inner ℂ (U (e (m-1))) h = 0 := by
    rw [hlast]
    simp only [h, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hhv, hhf, hvf, (inner_eq_zero_symm).mp hvf, Complex.star_def, Complex.conj_ofReal,
      mul_zero, mul_one, zero_add, add_zero]
    ring
  have hhn : ‖h‖ = 1 := by
    have hh := norm_add_orth (x := (ρ : ℂ) • v) (y := (-star a) • f) (by
      simp only [inner_smul_left, inner_smul_right, hvf, mul_zero])
    have hh' : h = (ρ : ℂ) • v + (-star a) • f := by simp [h, sub_eq_add_neg]
    rw [← hh', norm_smul, norm_smul, hv, hfn, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, norm_neg] at hh
    have hstar : ‖star a‖ = ‖a‖ := Complex.norm_conj a
    rw [hstar] at hh
    nlinarith [norm_nonneg h]
  let b := inner ℂ h (U f)
  let y := U f - b • h
  have hhy : inner ℂ h y = 0 := by
    have hp : inner ℂ h h = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hhn]
      norm_num
    simp only [y, b, inner_sub_right, inner_smul_right, hp, mul_one, sub_self]
  have hUy : inner ℂ (U (e (m-1))) y = 0 := by
    have hfO : inner ℂ (e (m-1)) f = 0 :=
      (Submodule.mem_orthogonal F f).mp hfL.1 _ (eF (by omega))
    simpa [y, inner_sub_right, inner_smul_right, hUorth, U.inner_map_map] using hfO
  have hcoord {x : E}
      (hx₁ : inner ℂ (U (e (m-1))) x = 0) (hx₂ : inner ℂ h x = 0) :
      inner ℂ v x = 0 ∧ inner ℂ f x = 0 := by
    have hcoef : a * star a + (ρ : ℂ) * (ρ : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast (show ‖a‖ ^ 2 + ρ * ρ = 1 by nlinarith)
    have k₁ : star a * inner ℂ v x + (ρ : ℂ) * inner ℂ f x = 0 := by
      simpa only [hlast, inner_add_left, inner_smul_left, Complex.star_def,
        Complex.conj_ofReal] using hx₁
    have k₂ : (ρ : ℂ) * inner ℂ v x - a * inner ℂ f x = 0 := by
      simpa only [h, inner_sub_left, inner_smul_left, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_conj] using hx₂
    constructor
    · linear_combination a * k₁ + (ρ : ℂ) * k₂ - (inner ℂ v x) * hcoef
    · linear_combination (ρ : ℂ) * k₁ - star a * k₂ - (inner ℂ f x) * hcoef
  obtain ⟨hvy, hfy⟩ := hcoord hUy hhy
  have hhC : h ∈ C := C.sub_mem (C.smul_mem _ (initial_mem U v)) (C.smul_mem _ hfL.2)
  have hyC : y ∈ C := C.sub_mem (unitary_mem U v hfL.2) (C.smul_mem _ hhC)
  have hvh : inner ℂ v h = (ρ : ℂ) := by
    simp only [h, inner_sub_right, inner_smul_right, hhv, hvf, mul_one, mul_zero, sub_zero]
  have hhfor {j : ℕ} (hj : j < m) (hj0 : j ≠ 0) : inner ℂ (e j) h = 0 := by
    have ho : inner ℂ (e j) v = 0 := by
      rw [← e0]
      exact (inner_eq_zero_symm).mp (eorth 0 j (by omega) (by omega))
    have hfO := (Submodule.mem_orthogonal F f).mp hfL.1 _ (eF hj)
    simp only [h, inner_sub_right, inner_smul_right, ho, hfO, mul_zero, sub_self]
  have hshift {x : E} (hx : x ∈ L) {j : ℕ} (hj : j < m) (hj0 : j ≠ 0) :
      inner ℂ (e j) (U x) = 0 := by
    exact shift_inner_eq_zero U v m hx hj hj0
  have hyL : y ∈ L := by
    apply inL hyC
    intro j hj
    by_cases h0 : j = 0
    · rwa [h0, e0]
    · simp only [y, inner_sub_right, inner_smul_right, hshift hfL hj h0,
        hhfor hj h0, mul_zero, sub_self]
  have hyn : y ≠ 0 := by
    intro hz
    let V := F ⊔ (ℂ ∙ f)
    have hFV : F ≤ V := le_sup_left
    have hspanV : (ℂ ∙ f) ≤ V := le_sup_right
    have hfV : f ∈ V := hspanV (Submodule.mem_span_singleton_self f)
    have hvV : v ∈ V := hFV vF
    have hhV : h ∈ V := V.sub_mem (V.smul_mem _ hvV) (V.smul_mem _ hfV)
    have hUf : U f = b • h := sub_eq_zero.mp hz
    have hUF : Set.MapsTo U F V := by
      intro x hx
      change U x ∈ V
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        by_cases hi : i.val + 1 < m
        · rw [← es]; exact hFV (eF hi)
        · have hh : i.val = m - 1 := by have := i.isLt; omega
          change U (e i.val) ∈ V
          rw [hh, hlast]
          exact V.add_mem (V.smul_mem _ hvV) (V.smul_mem _ hfV)
      | zero => simp
      | add x y _ _ ihx ihy => simpa only [map_add] using V.add_mem ihx ihy
      | smul b x _ ih => simpa only [map_smul] using V.smul_mem b ih
    have hUV : Set.MapsTo U V V := by
      intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [map_add]
      apply V.add_mem (hUF hx₁)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
      rw [map_smul, hUf]
      exact V.smul_mem _ (V.smul_mem _ hhV)
    have hcV := cyclicSpace_le_of_invariant U v V hvV hUV
    have hVd : Module.finrank ℂ V ≤ m + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq F (ℂ ∙ f)
      have hfs : f ≠ 0 := by intro hh; simp [hh] at hfn
      rw [hFd, finrank_span_singleton hfs] at h
      change Module.finrank ℂ V + _ = _ at h
      omega
    have hh := Submodule.finrank_mono hcV
    change Module.finrank ℂ C ≤ Module.finrank ℂ V at hh
    change m + 2 = Module.finrank ℂ C at hd
    omega
  let s : ℝ := ‖y‖
  have hs : 0 < s := norm_pos_iff.mpr hyn
  have hs₀ : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let g : E := (s : ℂ)⁻¹ • y
  have hgL : g ∈ L := L.smul_mem _ hyL
  have hgy : (s : ℂ) • g = y := by simp [g, smul_smul, hs₀]
  have hgn : ‖g‖ = 1 := by
    rw [show g = (s : ℂ)⁻¹ • y from rfl, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    exact inv_mul_cancel₀ hs.ne'
  have hvg : inner ℂ v g = 0 := by simp only [g, inner_smul_right, hvy, mul_zero]
  have hfg : inner ℂ f g = 0 := by simp only [g, inner_smul_right, hfy, mul_zero]
  have hUg : U f = b • h + (s : ℂ) • g := by
    rw [hgy]
    unfold y
    abel
  have hs2 : s ^ 2 = 1 - ‖b‖ ^ 2 := by
    have ho : inner ℂ (b • h) y = 0 := by simp only [inner_smul_left, hhy, mul_zero]
    have H := norm_add_orth ho
    rw [← hgy, ← hUg, U.norm_map, hfn, norm_smul, norm_smul, hhn, hgn,
      Complex.norm_real, Real.norm_of_nonneg hs.le] at H
    nlinarith
  have hhg : inner ℂ h g = 0 := by
    simp only [h, inner_sub_left, inner_smul_left, hvg, hfg, mul_zero, sub_self]
  let k : E := (s : ℂ) • h - star b • g
  have hkC : k ∈ C := C.sub_mem (C.smul_mem _ hhC) (C.smul_mem _ hgL.2)
  have hhself : inner ℂ h h = 1 := by rw [inner_self_eq_norm_sq_to_K, hhn]; norm_num
  have hgself : inner ℂ g g = 1 := by rw [inner_self_eq_norm_sq_to_K, hgn]; norm_num
  have hhk : inner ℂ h k = (s : ℂ) := by
    simp only [k, inner_sub_right, inner_smul_right, hhg, hhself, mul_one, mul_zero, sub_zero]
  have hgk : inner ℂ g k = -star b := by
    simp only [k, inner_sub_right, inner_smul_right, (inner_eq_zero_symm).mp hhg,
      hgself, mul_one, mul_zero, zero_sub]
  have hkn : ‖k‖ = 1 := by
    have hkn' : k = (s : ℂ) • h + (-star b) • g := by simp only [k, sub_eq_add_neg, neg_smul]
    have ho : inner ℂ ((s : ℂ) • h) ((-star b) • g) = 0 := by
      simp only [inner_smul_left, inner_smul_right, hhg, mul_zero]
    have t := norm_add_orth ho
    rw [← hkn', norm_smul, norm_smul, hhn, hgn, Complex.norm_real,
      Real.norm_of_nonneg hs.le, norm_neg, show ‖star b‖ = ‖b‖ from Complex.norm_conj b] at t
    nlinarith [norm_nonneg k]
  let c := inner ℂ k (U g)
  let z := U g - c • k
  have hzC : z ∈ C := C.sub_mem (unitary_mem U v hgL.2) (C.smul_mem _ hkC)
  have hUk : inner ℂ (U (e (m-1))) k = 0 := by
    have h0 : inner ℂ (U (e (m-1))) g = 0 := by
      rw [hlast]
      simp only [inner_add_left, inner_smul_left, hvg, hfg, mul_zero, add_zero]
    simp only [k, inner_sub_right, inner_smul_right, hUorth, h0, mul_zero, sub_self]
  have hUz : inner ℂ (U (e (m-1))) z = 0 := by
    have hgO : inner ℂ (e (m-1)) g = 0 :=
      (Submodule.mem_orthogonal F g).mp hgL.1 _ (eF (by omega))
    simpa only [z, inner_sub_right, inner_smul_right, hUk, U.inner_map_map,
      mul_zero, sub_zero] using hgO
  have hfUk : inner ℂ (U f) k = 0 := by
    rw [hUg]
    simp only [inner_add_left, inner_smul_left, hhk, hgk, Complex.star_def, Complex.conj_ofReal]
    ring
  have hfUz : inner ℂ (U f) z = 0 := by
    simp only [z, inner_sub_right, inner_smul_right, hfUk, U.inner_map_map, hfg, mul_zero, sub_self]
  have hkz : inner ℂ k z = 0 := by
    have hh : inner ℂ k k = 1 := by rw [inner_self_eq_norm_sq_to_K, hkn]; norm_num
    simp only [z, c, inner_sub_right, inner_smul_right, hh, mul_one, sub_self]
  have hz_h : inner ℂ h z = 0 := by
    have hbs : b * star b + (s : ℂ) * (s : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast (show ‖b‖ ^ 2 + s * s = 1 by nlinarith)
    have t₁ : star b * inner ℂ h z + (s : ℂ) * inner ℂ g z = 0 := by
      simpa only [hUg, inner_add_left, inner_smul_left, Complex.star_def, Complex.conj_ofReal] using hfUz
    have t₂ : (s : ℂ) * inner ℂ h z - b * inner ℂ g z = 0 := by
      simpa only [k, inner_sub_left, inner_smul_left, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_conj] using hkz
    linear_combination b * t₁ + (s : ℂ) * t₂ - (inner ℂ h z) * hbs
  have hz_g : inner ℂ g z = 0 := by
    have t : (s : ℂ) * inner ℂ g z = 0 := by
      simpa only [hUg, inner_add_left, inner_smul_left, Complex.star_def,
        Complex.conj_ofReal, hz_h, mul_zero, zero_add] using hfUz
    exact (mul_eq_zero.mp t).resolve_left hs₀
  obtain ⟨hz_v, hz_f⟩ := hcoord hUz hz_h
  have hz₀ : z = 0 := by
    have horth : ∀ j : ℕ, j < m → inner ℂ (e j) z = 0 := by
      intro j hj
      by_cases j0 : j = 0
      · rwa [j0, e0]
      have hkO : inner ℂ (e j) k = 0 := by
        have hgO := (Submodule.mem_orthogonal F g).mp hgL.1 _ (eF hj)
        simp only [k, inner_sub_right, inner_smul_right, hhfor hj j0, hgO, mul_zero, sub_self]
      simp only [z, inner_sub_right, inner_smul_right, hshift hgL hj j0, hkO, mul_zero, sub_self]
    have hzL := inL hzC horth
    let pair : Fin 2 → L := ![⟨f, hfL⟩, ⟨g, hgL⟩]
    have hp : Orthonormal ℂ pair := by
      constructor
      · intro i
        fin_cases i
        · exact hfn
        · exact hgn
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hfg
        · exact (inner_eq_zero_symm).mp hfg
        · exact (hij rfl).elim
    have hspan : Submodule.span ℂ (Set.range pair) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hp.linearIndependent, Fintype.card_fin, hLd]
    have hspanOrth : ∀ x ∈ Submodule.span ℂ (Set.range pair),
        inner ℂ x (⟨z, hzL⟩ : L) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        · exact hz_f
        · exact hz_g
      | zero => simp
      | add x y _ _ hx hy => simp only [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => simp only [inner_smul_left, hx, mul_zero]
    have hz := hspanOrth ⟨z, hzL⟩ (by rw [hspan]; trivial)
    exact congrArg Subtype.val (inner_self_eq_zero.mp hz)
  have hUgf : U g = c • k := sub_eq_zero.mp hz₀
  have hc : ‖c‖ = 1 := by
    have hh := congrArg (fun x : E => ‖x‖) hUgf
    rw [U.norm_map, hgn, norm_smul, hkn, mul_one] at hh
    exact hh.symm
  rw [haa]
  refine ⟨f, g, b, c, ρ, s, hρ, hs, hρ2, hs2, hc, hvf, hvg, hmw.trans hfw.symm, ?_, ?_⟩
  · rw [hUg]
    simp only [h, smul_sub, smul_smul]
    module
  · rw [hUgf]
    simp only [k, h, smul_sub, smul_smul]
    module

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
private theorem delayed_tail_readout (U : E ≃ₗᵢ[ℂ] E) (v f g : E) (hv : ‖v‖ = 1)
    (a b c : ℂ) (ρ s : ℝ) (m : ℕ)
    (hvf : inner ℂ v f = 0) (hvg : inner ℂ v g = 0)
    (hh : monitoredHistory U v m = (ρ : ℂ) • f)
    (hf : U f = ((ρ : ℂ) * b) • v + (-(star a) * b) • f + (s : ℂ) • g)
    (hg : U g = ((ρ : ℂ) * s * c) • v + (-(star a) * s * c) • f + (-(star b) * c) • g)
    (n : ℕ) :
    returnAmplitude U v (m + n + 1) = (ρ : ℂ) ^ 2 * tailReadout a b c s n := by
  have hvv : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
  let w (z : ℂ × ℂ) : E := ((ρ : ℂ) * z.1) • f + ((ρ : ℂ) * z.2) • g
  have main (x y : ℂ) :
      inner ℂ v (U (w (x,y))) = (ρ : ℂ) ^ 2 * (b * x + s * c * y) := by
    simp only [w, map_add, map_smul, hf, hg, inner_add_right, inner_smul_right, hvv,
      hvf, hvg, mul_zero, mul_one, add_zero]
    ring
  have hist (j : ℕ) : monitoredHistory U v (m + j) = w (tailState a b c s j) := by
    induction j with
    | zero => simpa [w, tailState] using hh
    | succ j ih =>
      rw [show m + (j + 1) = (m + j) + 1 by omega]
      have step (t : ℕ) : monitoredHistory U v (t + 1) =
          monitoredStep U v (monitoredHistory U v t) := by
        simp [monitoredHistory, pow_succ', mul_apply_eq_comp]
      rw [step, ih]
      rcases hp : tailState a b c s j with ⟨x,y⟩
      rw [tailState, hp]
      have ht (e : E) : monitoredStep U v e = U e - inner ℂ v (U e) • v := by
        change U e - (ℂ ∙ v).starProjection (U e) = _
        simp [Submodule.starProjection_singleton, hv]
      rw [ht, main]
      simp only [w, map_add, map_smul, hf, hg, smul_add, smul_smul]
      module
  unfold returnAmplitude tailReadout
  rw [Nat.add_sub_cancel, hist]
  rcases hp : tailState a b c s n with ⟨x,y⟩
  exact main x y

private theorem early_probe_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℕ) (W : H ≃ₗᵢ[ℂ] H) (z : H) (hz : ‖z‖ = 1)
    (ho : ∀ j : ℕ, 0 < j → j < m → inner ℂ z ((W.toLinearMap ^ j) z) = 0)
    (n : ℕ) (hn : 0 < n) (hlt : n < m) : returnProbability W z n = 0 := by
  have hist := history_eq_iterate_before W z hz m ho
  rw [returnProbability, returnAmplitude, hist _ (by omega)]
  have e : n - 1 + 1 = n := by omega
  have he : (W.toLinearMap ^ n) z = W ((W.toLinearMap ^ (n - 1)) z) := by
    rw [← e, pow_succ']
    rfl
  rw [← he, ho _ hn hlt]
  simp

private local instance finiteComplexComplete {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.complete ℂ H

omit [CompleteSpace E] in
/-- If the first free overlaps vanish until two cyclic directions remain, three probes
determine the full monitored first-return law. A zero in either of the first two
potentially nonzero probabilities makes the third probe redundant. -/
theorem three_probes_determine {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (U : E ≃ₗᵢ[ℂ] E) (v : E) (hv : ‖v‖ = 1)
    (V : E' ≃ₗᵢ[ℂ] E') (v' : E') (hv' : ‖v'‖ = 1)
    (m : ℕ) (hm : 1 ≤ m)
    (hd : m + 2 = Module.finrank ℂ (cyclicSpace U v))
    (hd' : m + 2 = Module.finrank ℂ (cyclicSpace V v'))
    (hvan : ∀ j : ℕ, 0 < j → j < m → inner ℂ v ((U.toLinearMap ^ j) v) = 0)
    (hvan' : ∀ j : ℕ, 0 < j → j < m → inner ℂ v' ((V.toLinearMap ^ j) v') = 0)
    (h₀ : returnProbability U v m = returnProbability V v' m)
    (h₁ : returnProbability U v (m + 1) = returnProbability V v' (m + 1))
    (h₂ : 0 < returnProbability U v m → 0 < returnProbability U v (m + 1) →
      returnProbability U v (m + 2) = returnProbability V v' (m + 2)) :
    ∀ n : ℕ, 0 < n → returnProbability U v n = returnProbability V v' n := by
  let a := returnAmplitude U v m
  let a' := returnAmplitude V v' m
  obtain ⟨f, g, b, c, ρ, s, hp, hs, hp2, hs2, hc, hvf, hvg, hw, hf, hg⟩ :=
    terminal_columns U v hv m hm hd hvan
  obtain ⟨f', g', b', c', ρ', s', hp', hs', hp2', hs2', hc', hvf', hvg', hw', hf', hg'⟩ :=
    terminal_columns V v' hv' m hm hd' hvan'
  have law := delayed_tail_readout U v f g hv a b c ρ s m hvf hvg hw hf hg
  have law' := delayed_tail_readout V v' f' g' hv' a' b' c' ρ' s' m hvf' hvg' hw' hf' hg'
  have hnorm (k : ℕ) : returnProbability U v (m + k + 1) =
      ρ ^ 4 * ‖tailReadout a b c s k‖ ^ 2 := by
    rw [returnProbability, law, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le]
    ring
  have hnorm' (k : ℕ) : returnProbability V v' (m + k + 1) =
      ρ' ^ 4 * ‖tailReadout a' b' c' s' k‖ ^ 2 := by
    rw [returnProbability, law', norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp'.le]
    ring
  have ha : ‖a‖ = ‖a'‖ := same_norm_sq (norm_nonneg _) (norm_nonneg _) h₀
  have hρ : ρ = ρ' := same_norm_sq hp.le hp'.le (by rw [hp2, hp2', ha])
  have hρ4 : ρ ^ 4 ≠ 0 := pow_ne_zero _ hp.ne'
  rw [hnorm 0, hnorm' 0, readoutZero, readoutZero, ← hρ] at h₁
  have hb : ‖b‖ = ‖b'‖ :=
    same_norm_sq (norm_nonneg _) (norm_nonneg _) (mul_left_cancel₀ hρ4 h₁)
  have hss : s = s' := same_norm_sq hs.le hs'.le (by rw [hs2, hs2', hb])
  have hthird (an : a ≠ 0) (bn : b ≠ 0) :
      ‖tailReadout a b c s 1‖ ^ 2 = ‖tailReadout a' b' c' s 1‖ ^ 2 := by
    have hpos₀ : 0 < returnProbability U v m := pow_pos (norm_pos_iff.mpr an) 2
    have hpos₁ : 0 < returnProbability U v (m + 1) := by
      rw [hnorm 0, readoutZero]
      exact mul_pos (pow_pos hp 4) (pow_pos (norm_pos_iff.mpr bn) 2)
    have h := h₂ hpos₀ hpos₁
    rw [hnorm 1, hnorm' 1, ← hρ, ← hss] at h
    exact mul_left_cancel₀ hρ4 h
  have tail := tailDetermined hc hc' ha hb s hs hthird
  intro n hn
  rcases lt_trichotomy n m with h | h | h
  · rw [early_probe_zero m U v hv hvan n hn h, early_probe_zero m V v' hv' hvan' n hn h]
  · rwa [h]
  · let k := n - (m + 1)
    have ek : n = m + k + 1 := by dsimp [k]; omega
    rw [ek, hnorm k, hnorm' k, ← hρ, ← hss, tail k]

#print axioms three_probes_determine

private abbrev Space := EuclideanSpace ℂ (Fin 3)
private def basis : OrthonormalBasis (Fin 3) ℂ Space := EuclideanSpace.basisFun _ _
private def r : ℂ := (Real.sqrt 3 : ℝ) / 2
private theorem rstar : star r = r := by rw [show r = ((Real.sqrt 3 / 2 : ℝ) : ℂ) by push_cast; rfl]; exact Complex.conj_ofReal _
private theorem rsq : r ^ 2 = 3 / 4 := by
  have h : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold r
  have hC : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast h
  rw [div_pow, hC]
  norm_num
private def columns (c : ℂ) : Fin 3 → Space :=
  ![(1 / 2 : ℂ) • basis 0 + r • basis 1,
    (r / 2) • basis 0 + (-1 / 4 : ℂ) • basis 1 + r • basis 2,
    (r ^ 2 * c) • basis 0 + (-r / 2 * c) • basis 1 + (-c / 2) • basis 2]
private theorem baseInner (i j : Fin 3) :
    inner ℂ (basis i) (basis j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp basis.orthonormal i j
private theorem columns_orth (c : ℂ) (hc : c = 1 ∨ c = -1) : Orthonormal ℂ (columns c) := by
  rcases hc with rfl | rfl <;>
    apply orthonormal_iff_ite.mpr <;>
    intro i j <;> fin_cases i <;> fin_cases j <;>
    simp only [columns] <;>
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_neg_left, inner_neg_right, baseInner,
      starRingEnd_apply, rstar, -inner_self_eq_norm_sq_to_K] <;>
    ring_nf <;>
    norm_num [rsq, show r ^ 3 = r * (3 / 4) by rw [pow_succ, rsq]; ring,
      show r ^ 4 = (3 / 4 : ℂ) ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, rsq]] <;> ring
private def step (c : ℂ) (hc : c = 1 ∨ c = -1) : Space ≃ₗᵢ[ℂ] Space :=
  basis.equiv (OrthonormalBasis.mk (columns_orth c hc) (by
    apply (Submodule.eq_of_le_of_finrank_le le_top ?_).ge
    rw [finrank_span_eq_card (columns_orth c hc).linearIndependent, Fintype.card_fin,
      finrank_top, finrank_euclideanSpace, Fintype.card_fin])) (Equiv.refl _)
private theorem step_basis (c : ℂ) (hc : c = 1 ∨ c = -1) (i : Fin 3) :
    step c hc (basis i) = columns c i := by
  simp [step, OrthonormalBasis.coe_mk]

private theorem rne : r ≠ 0 := by
  intro h
  have hs := rsq
  simp [h] at hs
  norm_num at hs

private theorem witness_cyclic (c : ℂ) (hc : c = 1 ∨ c = -1) :
    3 = Module.finrank ℂ (cyclicSpace (step c hc) (basis 0)) := by
  let U := step c hc
  let C := cyclicSpace U (basis 0)
  have h0 : basis 0 ∈ C := initial_mem _ _
  have h1a : U (basis 0) = (1 / 2 : ℂ) • basis 0 + r • basis 1 := by
    rw [step_basis]; rfl
  have h1b := C.sub_mem (unitary_mem U (basis 0) h0) (C.smul_mem (1 / 2 : ℂ) h0)
  rw [h1a, add_sub_cancel_left] at h1b
  have h1 := C.smul_mem r⁻¹ h1b
  rw [smul_smul, inv_mul_cancel₀ rne, one_smul] at h1
  have h2a : U (basis 1) = (r / 2) • basis 0 + (-1 / 4 : ℂ) • basis 1 + r • basis 2 := by
    rw [step_basis]; rfl
  have h2b := C.sub_mem (unitary_mem U (basis 0) h1)
    (C.add_mem (C.smul_mem (r / 2) h0) (C.smul_mem (-1 / 4 : ℂ) h1))
  rw [h2a, add_sub_cancel_left] at h2b
  have h2 := C.smul_mem r⁻¹ h2b
  rw [smul_smul, inv_mul_cancel₀ rne, one_smul] at h2
  have allBasis (i : Fin 3) : basis i ∈ C := by fin_cases i <;> assumption
  have htop : C = ⊤ := by
    apply top_unique
    rw [← basis.toBasis.span_eq]
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    exact allBasis i
  change 3 = Module.finrank ℂ C
  rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin]

private theorem witness_amplitudes (c : ℂ) (hc : c = 1 ∨ c = -1) :
    returnAmplitude (step c hc) (basis 0) 1 = 1 / 2 ∧
    returnAmplitude (step c hc) (basis 0) 2 = 3 / 8 ∧
    returnAmplitude (step c hc) (basis 0) 3 = 9 / 16 * c - 3 / 32 := by
  let U := step c hc
  let v := basis 0
  let W := monitoredStep U v
  have hv : ‖v‖ = 1 := basis.orthonormal.norm_eq_one 0
  have stepW (x : Space) : W x = U x - inner ℂ v (U x) • v := by
    change U x - (ℂ ∙ v).starProjection (U x) = _
    simp [Submodule.starProjection_singleton, hv]
  have vU0 : U v = (1 / 2 : ℂ) • v + r • basis 1 := by rw [step_basis]; rfl
  have vU1 : U (basis 1) = (r / 2) • v + (-1 / 4 : ℂ) • basis 1 + r • basis 2 := by
    rw [step_basis]; rfl
  have vU2 : U (basis 2) =
      (r ^ 2 * c) • v + (-r / 2 * c) • basis 1 + (-c / 2) • basis 2 := by
    rw [step_basis]; rfl
  have hnext (n : ℕ) : monitoredHistory U v (n + 1) = W (monitoredHistory U v n) := by
    simp [monitoredHistory, W, pow_succ', mul_apply_eq_comp]
  have h0 : monitoredHistory U v 0 = v := rfl
  have a0 : inner ℂ v (U v) = 1 / 2 := by
    rw [vU0]
    simp [v, inner_add_right, inner_smul_right]
  have a1 : inner ℂ v (U (basis 1)) = r / 2 := by
    rw [vU1]
    simp [v, inner_add_right, inner_smul_right]
  have a2 : inner ℂ v (U (basis 2)) = r ^ 2 * c := by
    rw [vU2]
    simp [v, inner_add_right, inner_smul_right]
  have h1 : monitoredHistory U v 1 = r • basis 1 := by
    rw [show 1 = 0 + 1 by decide, hnext, h0, stepW, vU0]
    rw [← vU0, a0, vU0]
    abel
  have a1' : inner ℂ v (U (r • basis 1)) = 3 / 8 := by
    rw [map_smul, inner_smul_right, a1, show r * (r / 2) = r ^ 2 / 2 by ring, rsq]
    norm_num
  have h2 : monitoredHistory U v 2 = (-r / 4) • basis 1 + r ^ 2 • basis 2 := by
    rw [hnext 1, h1, stepW, a1']
    simp only [map_smul, vU1, smul_add, smul_smul]
    have h : r * (r / 2) = 3 / 8 := by rw [show r * (r / 2) = r ^ 2 / 2 by ring, rsq]; norm_num
    rw [h]
    module
  change returnAmplitude U v 1 = _ ∧ returnAmplitude U v 2 = _ ∧ returnAmplitude U v 3 = _
  constructor
  · change inner ℂ v (U (monitoredHistory U v 0)) = _
    rw [h0, a0]
  constructor
  · change inner ℂ v (U (monitoredHistory U v 1)) = _
    rw [h1, a1']
  · change inner ℂ v (U (monitoredHistory U v 2)) = _
    rw [h2, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
      inner_smul_right, a1, a2]
    calc
      _ = -(r ^ 2 / 8) + (r ^ 2) ^ 2 * c := by ring
      _ = _ := by rw [rsq]; ring

/-- In cyclic dimension three, equality at the first two probes would identify every
positive monitored first-return probability. -/
def two_probes_determine_claim : Prop :=
  ∀ (U V : Space ≃ₗᵢ[ℂ] Space) (v : Space), ‖v‖ = 1 →
    3 = Module.finrank ℂ (cyclicSpace U v) →
    3 = Module.finrank ℂ (cyclicSpace V v) →
    returnProbability U v 1 = returnProbability V v 1 →
    returnProbability U v 2 = returnProbability V v 2 →
    ∀ n : ℕ, 0 < n → returnProbability U v n = returnProbability V v n

/-- Two cyclic three-dimensional systems can match both early probes and differ at the third. -/
theorem two_probes_insufficient : ¬ two_probes_determine_claim := by
  intro h
  let U := step 1 (.inl rfl)
  let V := step (-1) (.inr rfl)
  obtain ⟨a, b, c⟩ := witness_amplitudes 1 (.inl rfl)
  obtain ⟨a', b', c'⟩ := witness_amplitudes (-1) (.inr rfl)
  have h₁ : returnProbability U (basis 0) 1 = returnProbability V (basis 0) 1 := by
    simp only [U, V, returnProbability, a, a']
  have h₂ : returnProbability U (basis 0) 2 = returnProbability V (basis 0) 2 := by
    simp only [U, V, returnProbability, b, b']
  have h₃ := h U V (basis 0) (basis.orthonormal.norm_eq_one 0)
    (witness_cyclic 1 (.inl rfl)) (witness_cyclic (-1) (.inr rfl)) h₁ h₂ 3 (by decide)
  simp only [U, V, returnProbability, c, c'] at h₃
  norm_num [← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h₃

#print axioms two_probes_insufficient

end D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail
