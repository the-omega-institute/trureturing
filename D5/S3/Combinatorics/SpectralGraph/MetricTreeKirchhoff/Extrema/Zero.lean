/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Zero
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Zero. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Strict

noncomputable section

open Set

namespace Pineda42339

namespace SpineCut

/-- Across a positive gap the angle grows by its arclength times the
frequency. At an attachment the nonnegative shear can only add to it. -/
private theorem angle_separation {last : ℝ} {xs : List Attachment}
    (p q : SpineCut last xs) {k θ : ℝ}
    (hlast : 0 ≤ last) (hg : ∀ e ∈ xs, 0 ≤ e.1)
    (ha : ∀ e ∈ xs, 0 ≤ coefficient e.2 k) (hpq : p.coordinate < q.coordinate) :
    p.left.angle k θ + k * (q.coordinate - p.coordinate) ≤ q.left.angle k θ := by
  induction p generalizing θ with
  | final t ht =>
    cases q with
    | final u hu =>
      change θ + k * t + k * (u - t) ≤ θ + k * u
      rw [mul_sub]
      linarith
  | @here g ls rest t ht =>
    cases q with
    | here u hu =>
      change θ + k * t + k * (u - t) ≤ θ + k * u
      rw [mul_sub]
      linarith
    | next q =>
      let α := θ + k * g + increment (coefficient ls k) (θ + k * g)
      have hqa := (q.split_coeffs (fun e he => ha e (by simp [he]))).1
      have hd := phase_lower_bound q.left.1 k α q.left.2 hqa
      change α + k * q.coordinate ≤ q.left.angle k α at hd
      change θ + k * t + k * (g + q.coordinate - t) ≤ q.left.angle k α
      have hi := increment_nonneg (θ := θ + k * g) (ha (g, ls) (by simp))
      change θ + k * g + increment (coefficient ls k) (θ + k * g) +
        k * q.coordinate ≤ q.left.angle k α at hd
      rw [mul_sub, mul_add]
      linarith
  | @next g ls rest p ih =>
    cases q with
    | here t ht =>
      have hpn := p.coordinate_nonneg ⟨hlast, fun e he => hg e (by simp [he])⟩
      change g + p.coordinate < t at hpq
      linarith [ht.2]
    | next q =>
      let α := θ + k * g + increment (coefficient ls k) (θ + k * g)
      change g + p.coordinate < g + q.coordinate at hpq
      have hh := ih q (θ := α) (fun e he => hg e (by simp [he]))
        (fun e he => ha e (by simp [he])) (lt_of_add_lt_add_left hpq)
      change p.left.angle k α + k * ((g + q.coordinate) - (g + p.coordinate)) ≤ q.left.angle k α
      rw [show g + q.coordinate - (g + p.coordinate) = q.coordinate - p.coordinate by ring]
      exact hh

private theorem half_pi_exists {last : ℝ} {xs : List Attachment} {k θ : ℝ}
    (hk : 0 < k) (hθ : θ ∈ Icc 0 (Real.pi / 2))
    (hg : ∀ e ∈ xs, 0 ≤ e.1) (ha : ∀ e ∈ xs, 0 ≤ coefficient e.2 k)
    (hπ : Real.pi / 2 ≤ phase last k xs θ) :
    ∃ p : SpineCut last xs, p.left.angle k θ = Real.pi / 2 := by
  induction xs generalizing θ with
  | nil =>
    change Real.pi / 2 ≤ θ + k * last at hπ
    let t := (Real.pi / 2 - θ) / k
    have ht : t ∈ Icc 0 last :=
      ⟨div_nonneg (sub_nonneg.mpr hθ.2) hk.le, (div_le_iff₀ hk).2 (by linarith)⟩
    refine ⟨.final t ht, ?_⟩
    change θ + k * t = Real.pi / 2
    dsimp [t]
    field_simp [hk.ne']
    ring
  | cons e rest ih =>
    obtain ⟨g, ls⟩ := e
    by_cases hcross : Real.pi / 2 ≤ θ + k * g
    · let t := (Real.pi / 2 - θ) / k
      have ht : t ∈ Icc 0 g :=
        ⟨div_nonneg (sub_nonneg.mpr hθ.2) hk.le, (div_le_iff₀ hk).2 (by linarith)⟩
      refine ⟨.here t ht, ?_⟩
      change θ + k * t = Real.pi / 2
      dsimp [t]
      field_simp [hk.ne']
      ring
    · have hrot : θ + k * g ∈ Ico 0 (Real.pi / 2) :=
        ⟨add_nonneg hθ.1 (mul_nonneg hk.le (hg (g, ls) (by simp))), lt_of_not_ge hcross⟩
      let α := θ + k * g + increment (coefficient ls k) (θ + k * g)
      have ha₀ := ha (g, ls) (by simp)
      have hα : α ∈ Icc 0 (Real.pi / 2) := ⟨add_nonneg hrot.1 (increment_nonneg ha₀),
        (shear_stays_below_half_pi ha₀ hrot).le⟩
      obtain ⟨p, hp⟩ :=
        ih hα (fun e he => hg e (by simp [he])) (fun e he => ha e (by simp [he])) hπ
      exact ⟨.next p, hp⟩

theorem existsUnique_zero_coordinate {last : ℝ} {xs : List Attachment} {k M : ℝ}
    (hk : 0 < k) (hM : 0 < M) (hg : NonnegativeGaps last xs)
    (ha : ∀ e ∈ xs, 0 ≤ coefficient e.2 k) (hπ : terminalPhase last xs k = Real.pi) :
    ∃! x, ∃ p : SpineCut last xs, p.coordinate = x ∧ (p.left.run k (M, 0)).1 = 0 := by
  have hz (p : SpineCut last xs) :
      (p.left.run k (M, 0)).1 = 0 ↔ p.left.angle k 0 = Real.pi / 2 := by
    obtain ⟨R, hR, he⟩ := transfer_has_phase p.left.1 k p.left.2 (θ := 0) hM
    rw [show polar M 0 = (M, 0) by simp [polar]] at he
    change p.left.run k (M, 0) = polar R (p.left.angle k 0) at he
    rw [he]
    change R * Real.cos (p.left.angle k 0) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hR.ne']
    have hr := p.angle_range hk.le (θ := 0) le_rfl hg ha hπ.le
    constructor
    · intro h
      apply Real.strictAntiOn_cos.injOn hr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [h, Real.cos_pi_div_two]
    · intro h
      rw [h, Real.cos_pi_div_two]
  have hend : Real.pi / 2 ≤ phase last k xs 0 := by
    change Real.pi / 2 ≤ terminalPhase last xs k
    rw [hπ]
    linarith [Real.pi_pos]
  obtain ⟨p, hp⟩ := half_pi_exists hk ⟨le_rfl, by linarith [Real.pi_pos]⟩ hg.2 ha hend
  refine ⟨p.coordinate, ⟨p, rfl, (hz p).2 hp⟩, ?_⟩
  rintro x ⟨q, rfl, hq⟩
  have hq' := (hz q).1 hq
  rcases lt_trichotomy q.coordinate p.coordinate with hn | he | hn
  · have hs := angle_separation q p (θ := 0) hg.1 hg.2 ha hn
    rw [hp, hq'] at hs
    linarith [mul_pos hk (sub_pos.mpr hn)]
  · exact he
  · have hs := angle_separation p q (θ := 0) hg.1 hg.2 ha hn
    rw [hp, hq'] at hs
    linarith [mul_pos hk (sub_pos.mpr hn)]

end SpineCut

namespace SpinalMode

theorem strict_unique_spine_zero {k last : ℝ} {xs : List Attachment}
    (m : SpinalMode k last xs) (hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1)
    (hf : Fits (totalLength last xs) xs) (hroot : IsLeast (neumannRoots last xs) k)
    (hm : m.satisfies) (hN : m.initial.2 = 0) (hM : 0 < m.initial.1) :
    ∃! x, ∃ p : SpineCut last xs, p.coordinate = x ∧ m.valueAt (.spine p) = 0 := by
  have hD := totalLength_pos last xs hlast hg
  have hk : k ∈ Ioo 0 (Real.pi / totalLength last xs) := ⟨hroot.1.1, hroot.1.2.1⟩
  have he (p : SpineCut last xs) :
      m.valueAt (.spine p) = (p.left.run k (m.initial.1, 0)).1 := by
    rw [valueAt_spine, m.cutState_eq_run p hm hlast hg
      (fun e he l hl => (hf e he l hl).1)
      (fun e he l hl => (Layout.cos_pos_of_fits hD hk (hf e he l hl)).ne')]
    exact congrArg (fun z => (p.left.run k z).1) (Prod.ext rfl hN)
  simpa only [he] using SpineCut.existsUnique_zero_coordinate hk.1 hM
    ⟨hlast.le, fun e he => (hg e he).le⟩ (Layout.coefficient_nonneg_of_fits hD hk hf)
    (first_root_phase_pi hD hf hroot)

end SpinalMode
end Pineda42339
