/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Points
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Points. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Layout

noncomputable section

open Set

namespace Pineda42339

inductive SpineCut (last : ℝ) : List Attachment → Type
  | final (t : ℝ) (ht : t ∈ Icc 0 last) : SpineCut last []
  | here {g : ℝ} {ls : List ℝ} {rest : List Attachment}
      (t : ℝ) (ht : t ∈ Icc 0 g) : SpineCut last ((g, ls) :: rest)
  | next {g : ℝ} {ls : List ℝ} {rest : List Attachment}
      (p : SpineCut last rest) : SpineCut last ((g, ls) :: rest)

namespace SpineCut

variable {last : ℝ} {xs : List Attachment}

def left : {xs : List Attachment} → SpineCut last xs → Layout
  | _, .final t _ | _, .here t _ => (t, [])
  | _, @next _ g ls _ p => Layout.prepend g ls p.left

def right : {xs : List Attachment} → SpineCut last xs → Layout
  | _, .final t _ => (last - t, [])
  | _, @here _ g ls rest t _ => (last, (g - t, ls) :: rest)
  | _, .next p => p.right

def coordinate (p : SpineCut last xs) : ℝ := p.left.length

@[simp] theorem coordinate_final (t : ℝ) (ht : t ∈ Icc 0 last) :
    (final t ht).coordinate = t := rfl
@[simp] theorem coordinate_here {g : ℝ} {ls : List ℝ} {rest : List Attachment}
    (t : ℝ) (ht : t ∈ Icc 0 g) :
    (@here last g ls rest t ht).coordinate = t := rfl
@[simp] theorem coordinate_next {g : ℝ} {ls : List ℝ} {rest : List Attachment}
    (p : SpineCut last rest) : (@next last g ls rest p).coordinate = g + p.coordinate := rfl

theorem join_eq (p : SpineCut last xs) : p.left.join p.right = (last, xs) := by
  induction p with
  | final t ht => simp [left, right, Layout.join]
  | @here g ls rest t ht =>
      have he : t + (g - t) = g := by ring
      simp [left, right, Layout.join, he]
  | @next g ls rest p ih =>
      rw [left, right, Layout.join_prepend, ih]
      rfl

theorem split_gaps (p : SpineCut last xs) (hg : NonnegativeGaps last xs) :
    NonnegativeGaps p.left.1 p.left.2 ∧ NonnegativeGaps p.right.1 p.right.2 := by
  induction p with
  | final t ht => exact ⟨⟨ht.1, by simp [left]⟩, ⟨sub_nonneg.mpr ht.2, by simp [right]⟩⟩
  | @here g ls rest t ht =>
      refine ⟨⟨ht.1, by simp [left]⟩, hg.1, ?_⟩
      intro e he
      change e ∈ (g - t, ls) :: rest at he
      rcases List.mem_cons.mp he with rfl | he
      · exact sub_nonneg.mpr ht.2
      · exact hg.2 e (List.mem_cons_of_mem _ he)
  | @next g ls rest p ih =>
      obtain ⟨hl, hr⟩ := ih ⟨hg.1, fun e he => hg.2 e (by simp [he])⟩
      refine ⟨⟨hl.1, ?_⟩, hr⟩
      intro e he
      change e ∈ (g, ls) :: p.left.2 at he
      rcases List.mem_cons.mp he with rfl | he
      · exact hg.2 (g, ls) (by simp)
      · exact hl.2 e he

theorem coordinate_nonneg (p : SpineCut last xs) (hg : NonnegativeGaps last xs) :
    0 ≤ p.coordinate := totalLength_nonneg _ _ (p.split_gaps hg).1

theorem right_length (p : SpineCut last xs) : p.right.length = totalLength last xs - p.coordinate := by
  have h := Layout.join_length p.left p.right
  rw [p.join_eq] at h
  change totalLength last xs = p.coordinate + p.right.length at h
  linarith

theorem split_coeffs (p : SpineCut last xs) {k : ℝ}
    (ha : ∀ e ∈ xs, 0 ≤ coefficient e.2 k) :
    (∀ e ∈ p.left.2, 0 ≤ coefficient e.2 k) ∧
      (∀ e ∈ p.right.2, 0 ≤ coefficient e.2 k) := by
  induction p with
  | final t ht => simp [left, right]
  | @here g ls rest t ht =>
      refine ⟨by simp [left], ?_⟩
      intro e he
      change e ∈ (g - t, ls) :: rest at he
      rcases List.mem_cons.mp he with rfl | he
      · exact ha (g, ls) (by simp)
      · exact ha e (by simp [he])
  | @next g ls rest p ih =>
      obtain ⟨hl, hr⟩ := ih (fun e he => ha e (by simp [he]))
      refine ⟨?_, hr⟩
      intro e he
      change e ∈ (g, ls) :: p.left.2 at he
      rcases List.mem_cons.mp he with rfl | he
      · exact ha (g, ls) (by simp)
      · exact hl e he

theorem angle_range (p : SpineCut last xs) {k θ : ℝ}
    (hk : 0 ≤ k) (hθ : 0 ≤ θ) (hg : NonnegativeGaps last xs)
    (ha : ∀ e ∈ xs, 0 ≤ coefficient e.2 k)
    (hπ : phase last k xs θ ≤ Real.pi) :
    p.left.angle k θ ∈ Icc 0 Real.pi := by
  obtain ⟨hgL, hgR⟩ := p.split_gaps hg
  obtain ⟨haL, haR⟩ := p.split_coeffs ha
  have hb := Layout.angle_nonneg_shift _ hk hgR haR (θ := p.left.angle k θ)
  rw [← Layout.join_angle, p.join_eq] at hb
  exact ⟨hθ.trans (Layout.angle_nonneg_shift _ hk hgL haL), hb.trans hπ⟩

private theorem phase_half_pi_order (p q : SpineCut last xs) {k θ : ℝ}
    (hk : 0 < k) (hθ : 0 ≤ θ) (hlast : 0 < last)
    (hg : ∀ e ∈ xs, 0 < e.1) (ha : ∀ e ∈ xs, 0 ≤ coefficient e.2 k)
    (hpφ : p.left.angle k θ < Real.pi / 2)
    (hqφ : Real.pi / 2 < q.left.angle k θ) : p.coordinate < q.coordinate := by
  induction p generalizing θ with
  | final t ht =>
      cases q with
      | final u hu =>
          change θ + k * t < Real.pi / 2 at hpφ
          change Real.pi / 2 < θ + k * u at hqφ
          change t < u
          exact lt_of_not_ge fun h => by linarith [mul_le_mul_of_nonneg_left h hk.le]
  | @here g ls rest t ht =>
      cases q with
      | here u hu =>
          change θ + k * t < Real.pi / 2 at hpφ
          change Real.pi / 2 < θ + k * u at hqφ
          change t < u
          exact lt_of_not_ge fun h => by linarith [mul_le_mul_of_nonneg_left h hk.le]
      | next q =>
          have hrestg : NonnegativeGaps last rest :=
            ⟨hlast.le, fun e he => (hg e (by simp [he])).le⟩
          have hq0 := q.coordinate_nonneg hrestg
          change t < g + q.coordinate
          by_contra! he
          have ht' : t = g := by linarith [ht.2]
          have hzero : q.coordinate = 0 := by linarith [ht.2]
          subst t
          have hinc : θ + k * g + increment (coefficient ls k) (θ + k * g) < Real.pi / 2 :=
            shear_stays_below_half_pi (ha (g, ls) (by simp))
              ⟨add_nonneg hθ (mul_nonneg hk.le ht.1), hpφ⟩
          have hEq : q.left.angle k (θ + k * g + increment (coefficient ls k) (θ + k * g)) =
              θ + k * g + increment (coefficient ls k) (θ + k * g) := by
            cases q with
            | final v hv => simp at hzero; simp [left, Layout.angle, phase, hzero]
            | here v hv => simp at hzero; simp [left, Layout.angle, phase, hzero]
            | @next a bs tail q =>
                have hpos := hg (a, bs) (by simp)
                have htail := q.coordinate_nonneg
                  ⟨hlast.le, fun e he => (hg e (by simp [he])).le⟩
                simp only [coordinate_next] at hzero
                linarith
          change Real.pi / 2 < q.left.angle k
            (θ + k * g + increment (coefficient ls k) (θ + k * g)) at hqφ
          linarith
  | @next g ls rest p ih =>
      let θ' := θ + k * g + increment (coefficient ls k) (θ + k * g)
      have ha0 := ha (g, ls) (by simp)
      have hg0 := hg (g, ls) (by simp)
      have hθ' : 0 ≤ θ' := by
        exact add_nonneg (add_nonneg hθ (mul_nonneg hk.le hg0.le)) (increment_nonneg ha0)
      have ha' : ∀ e ∈ rest, 0 ≤ coefficient e.2 k := fun e he => ha e (by simp [he])
      have hg' : ∀ e ∈ rest, 0 < e.1 := fun e he => hg e (by simp [he])
      cases q with
      | here u hu =>
          have hleft := (p.split_gaps ⟨hlast.le, fun e he => (hg' e he).le⟩).1
          have hcoeff := (p.split_coeffs ha').1
          have hb := Layout.angle_nonneg_shift _ hk.le hleft hcoeff (θ := θ')
          change p.left.angle k θ' < Real.pi / 2 at hpφ
          change Real.pi / 2 < θ + k * u at hqφ
          exfalso
          linarith [mul_le_mul_of_nonneg_left hu.2 hk.le, increment_nonneg (θ := θ + k * g) ha0]
      | next q =>
          have hlt := ih q hθ' hg' ha' hpφ hqφ
          change g + p.coordinate < g + q.coordinate
          linarith

/-- A shear cannot move a positive point past the sign transition, including
the two spine representatives of one attachment. -/
theorem positive_before_negative (p q : SpineCut last xs) {k r θ : ℝ}
    (hk : 0 < k) (hr : 0 < r) (hθ : 0 ≤ θ) (hlast : 0 < last)
    (hg : ∀ e ∈ xs, 0 < e.1) (ha : ∀ e ∈ xs, 0 ≤ coefficient e.2 k)
    (hπ : phase last k xs θ ≤ Real.pi)
    (hp : 0 < (p.left.run k (polar r θ)).1)
    (hq : (q.left.run k (polar r θ)).1 < 0) : p.coordinate < q.coordinate := by
  have hg' : NonnegativeGaps last xs := ⟨hlast.le, fun e he => (hg e he).le⟩
  apply phase_half_pi_order p q hk hθ hlast hg ha
  · obtain ⟨R, hR, hval⟩ := transfer_has_phase p.left.1 k p.left.2 hr
    change p.left.run k (polar r θ) = polar R (p.left.angle k θ) at hval
    rw [hval] at hp
    by_contra! hge
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hR.le
      (Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (by linarith [(p.angle_range hk.le hθ hg' ha hπ).2, Real.pi_pos])))) hp
  · obtain ⟨R, hR, hval⟩ := transfer_has_phase q.left.1 k q.left.2 hr
    change q.left.run k (polar r θ) = polar R (q.left.angle k θ) at hval
    rw [hval] at hq
    by_contra! hle
    exact (not_lt_of_ge (mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(q.angle_range hk.le hθ hg' ha hπ).1, Real.pi_pos], hle⟩))) hq

end SpineCut
end Pineda42339
