/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Layout
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Layout. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Phase
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Shooting
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Edge
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Extrema
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Midpoint
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Kirchhoff
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Reversal
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Cut

noncomputable section

open Set

namespace Pineda42339

abbrev Layout := ℝ × List Attachment

namespace Layout

def length (L : Layout) : ℝ := totalLength L.1 L.2
def run (L : Layout) (k : ℝ) (z : State) : State := transfer L.1 k L.2 z
def angle (L : Layout) (k θ : ℝ) : ℝ := phase L.1 k L.2 θ
def rev (L : Layout) : Layout := reverseLayout L.1 L.2

def prepend (g : ℝ) (ls : List ℝ) (L : Layout) : Layout := (L.1, (g, ls) :: L.2)
def snoc (L : Layout) (ls : List ℝ) (g : ℝ) : Layout := (g, L.2 ++ [(L.1, ls)])

def join (L R : Layout) : Layout :=
  match R.2 with
  | [] => (L.1 + R.1, L.2)
  | (g, ls) :: xs => (R.1, L.2 ++ (L.1 + g, ls) :: xs)

@[simp] theorem join_prepend (g : ℝ) (ls : List ℝ) (L R : Layout) :
    (prepend g ls L).join R = prepend g ls (L.join R) := by
  rcases R with ⟨last, _ | ⟨⟨g', ls'⟩, rest⟩⟩ <;> rfl

@[simp] theorem join_snoc (L R : Layout) (ls : List ℝ) (g : ℝ) :
    L.join (R.snoc ls g) = (L.join R).snoc ls g := by
  rcases R with ⟨last, _ | ⟨⟨g', ls'⟩, rest⟩⟩
  · rfl
  · simp [join, snoc, List.append_assoc]

@[simp] theorem rev_prepend (g : ℝ) (ls : List ℝ) (L : Layout) :
    (prepend g ls L).rev = L.rev.snoc ls g := rfl

@[simp] theorem rev_length (L : Layout) : L.rev.length = L.length :=
  totalLength_reverseLayout _ _

theorem rev_join (L R : Layout) : (L.join R).rev = R.rev.join L.rev := by
  obtain ⟨g, xs⟩ := L
  induction xs with
  | nil =>
      rcases R with ⟨last, _ | ⟨⟨h, ls⟩, rest⟩⟩
      · simp [join, rev, reverseLayout, add_comm]
      · cases (reverseLayout last rest).2 <;>
          simp [join, rev, reverseLayout, add_comm, *]
  | cons e xs ih =>
      obtain ⟨h, ls⟩ := e
      change ((prepend h ls (g, xs)).join R).rev = R.rev.join (prepend h ls (g, xs)).rev
      rw [join_prepend, rev_prepend, rev_prepend, join_snoc, ih]

@[simp] theorem join_length (L R : Layout) : (L.join R).length = L.length + R.length := by
  obtain ⟨g, xs⟩ := L
  induction xs with
  | nil =>
      rcases R with ⟨last, _ | ⟨⟨h, ls⟩, rest⟩⟩
      · rfl
      · simp [join, length, totalLength, add_assoc]
  | cons e xs ih =>
      obtain ⟨h, ls⟩ := e
      change ((prepend h ls (g, xs)).join R).length = _
      rw [join_prepend]
      change h + (join (g, xs) R).length = _
      rw [ih]
      change h + (length (g, xs) + R.length) = h + length (g, xs) + R.length
      ring

theorem join_run (L R : Layout) (k : ℝ) (z : State) :
    (L.join R).run k z = R.run k (L.run k z) := by
  obtain ⟨g, xs⟩ := L
  induction xs generalizing z with
  | nil =>
      rcases R with ⟨last, _ | ⟨⟨h, ls⟩, rest⟩⟩
      · simp [join, run, transfer, rotate_rotate, mul_add]
      · simp only [join, run, List.nil_append, transfer, step, rotate_rotate, mul_add]
  | cons e xs ih =>
      obtain ⟨h, ls⟩ := e
      change ((prepend h ls (g, xs)).join R).run k z = _
      rw [join_prepend]
      exact ih _

theorem join_angle (L R : Layout) (k θ : ℝ) :
    (L.join R).angle k θ = R.angle k (L.angle k θ) := by
  obtain ⟨g, xs⟩ := L
  induction xs generalizing θ with
  | nil =>
      rcases R with ⟨last, _ | ⟨⟨h, ls⟩, rest⟩⟩
      · simp [join, angle, phase, mul_add, add_assoc]
      · simp [join, angle, phase, mul_add, add_assoc]
  | cons e xs ih =>
      obtain ⟨h, ls⟩ := e
      change ((prepend h ls (g, xs)).join R).angle k θ = _
      rw [join_prepend]
      exact ih _

theorem join_fits {D : ℝ} {L R : Layout} (h : Fits D (L.join R).2) :
    Fits D L.2 ∧ Fits D R.2 := by
  rcases L with ⟨t, before⟩
  rcases R with ⟨last, _ | ⟨⟨g, ls⟩, rest⟩⟩
  · exact ⟨h, by simp [Fits]⟩
  · change Fits D (before ++ (t + g, ls) :: rest) at h
    refine ⟨fun e he => h e (List.mem_append_left _ he), ?_⟩
    intro e he l hl
    rcases List.mem_cons.mp he with rfl | he
    · exact h (t + g, ls) (by simp) l hl
    · exact h e (by simp [he]) l hl

theorem rev_gaps {L : Layout} (h : NonnegativeGaps L.1 L.2) :
    NonnegativeGaps L.rev.1 L.rev.2 := by
  obtain ⟨last, xs⟩ := L
  induction xs with
  | nil => exact h
  | cons e xs ih =>
      obtain ⟨g, ls⟩ := e
      have ht := ih ⟨h.1, fun a ha => h.2 a (by simp [ha])⟩
      refine ⟨h.2 (g, ls) (by simp), ?_⟩
      intro e he
      change e ∈ (reverseLayout last xs).2 ++ [((reverseLayout last xs).1, ls)] at he
      rcases List.mem_append.mp he with he | he
      · exact ht.2 e he
      · rw [List.mem_singleton.mp he]
        exact ht.1

theorem angle_nonneg_shift (L : Layout) {k θ : ℝ} (hk : 0 ≤ k)
    (hg : NonnegativeGaps L.1 L.2) (ha : ∀ e ∈ L.2, 0 ≤ coefficient e.2 k) :
    θ ≤ L.angle k θ :=
  (le_add_of_nonneg_right (mul_nonneg hk (totalLength_nonneg _ _ hg))).trans
    (phase_lower_bound _ _ _ _ ha)

theorem coefficient_nonneg_of_fits {D k : ℝ} {xs : List Attachment} (hD : 0 < D)
    (hk : k ∈ Ioo 0 (Real.pi / D)) (hfit : Fits D xs) :
    ∀ e ∈ xs, 0 ≤ coefficient e.2 k := by
  intro e he
  apply coefficient_nonneg
  intro l hl
  have hlen := hfit e he l hl
  have hkl := mul_le_mul_of_nonneg_left hlen.2 hk.1.le
  have hkD := (lt_div_iff₀ hD).1 hk.2
  exact ⟨mul_nonneg hk.1.le hlen.1.le, by linarith⟩

theorem cos_pos_of_fits {D k l : ℝ} (hD : 0 < D)
    (hk : k ∈ Ioo 0 (Real.pi / D)) (hl : l ∈ Ioc 0 (D / 2)) :
    0 < Real.cos (k * l) := by
  have hkl := mul_le_mul_of_nonneg_left hl.2 hk.1.le
  have hkD := (lt_div_iff₀ hD).1 hk.2
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hk.1 hl.1, Real.pi_pos], by linarith⟩

theorem run_first_negative (L : Layout) {k M : ℝ} (hD : 0 < L.length)
    (hfit : Fits L.length L.2) (hroot : IsLeast (neumannRoots L.1 L.2) k)
    (hM : 0 < M) : (L.run k (M, 0)).1 < 0 := by
  obtain ⟨r, hr, heq⟩ := transfer_has_phase L.1 k L.2 (r := M) (θ := 0) hM
  rw [show polar M 0 = (M, 0) by simp [polar]] at heq
  change L.run k (M, 0) = polar r (terminalPhase L.1 L.2 k) at heq
  rw [heq, first_root_phase_pi hD hfit hroot]
  simpa [polar] using hr

theorem run_first_second_zero (L : Layout) {k M : ℝ}
    (hroot : IsLeast (neumannRoots L.1 L.2) k) : (L.run k (M, 0)).2 = 0 := by
  have h := congrArg Prod.snd (transfer_scale L.1 k L.2 (1, 0) M)
  have hn := hroot.1.2.2
  change (transfer L.1 k L.2 (1, 0)).2 = 0 at hn
  simpa [run, hn] using h

theorem reflected_cut_value (L R : Layout) (k M : ℝ)
    (hN : ((L.join R).run k (M, 0)).2 = 0) :
    (R.rev.run k (-((L.join R).run k (M, 0)).1, 0)).1 = -(L.run k (M, 0)).1 := by
  let z := L.run k (M, 0)
  let w := (L.join R).run k (M, 0)
  have hrew : R.run k z = w := (join_run L R k (M, 0)).symm
  have hrev := transfer_reverseLayout R.1 k R.2 z
  change R.rev.run k (reflectState (R.run k z)) = reflectState z at hrev
  rw [hrew] at hrev
  have hs := congrArg Prod.fst (transfer_scale R.rev.1 k R.rev.2 (reflectState w) (-1))
  change (R.rev.run k ((-1 : ℝ) * (reflectState w).1, (-1 : ℝ) * (reflectState w).2)).1 =
    (-1 : ℝ) * (R.rev.run k (reflectState w)).1 at hs
  rw [hrev] at hs
  simpa [reflectState, show w.2 = 0 from hN, w, z] using hs

theorem positive_cut_bound (L R : Layout) {k M : ℝ}
    (hgL : NonnegativeGaps L.1 L.2) (hgR : NonnegativeGaps R.1 R.2)
    (hD : 0 < (L.join R).length) (hfit : Fits (L.join R).length (L.join R).2)
    (hroot : IsLeast (neumannRoots (L.join R).1 (L.join R).2) k)
    (hM : 0 < M) (hu : 0 < (L.run k (M, 0)).1) :
    (L.run k (M, 0)).1 ≤ M * Real.cos (k * L.length) ∧
      k * L.length < Real.pi / 2 ∧
      (0 < L.length → (L.run k (M, 0)).1 < M) := by
  have hk : k ∈ Ioo 0 (Real.pi / (L.join R).length) := ⟨hroot.1.1, hroot.1.2.1⟩
  obtain ⟨hfL, hfR⟩ := join_fits hfit
  have haL := coefficient_nonneg_of_fits hD hk hfL
  have haR := coefficient_nonneg_of_fits hD hk hfR
  have hangle := angle_nonneg_shift R hk.1.le hgR haR (θ := L.angle k 0)
  rw [← join_angle] at hangle
  have hπ := first_root_phase_pi hD hfit hroot
  change (L.join R).angle k 0 = Real.pi at hπ
  rw [hπ] at hangle
  obtain ⟨hbound, hfreq⟩ := positive_transfer_spine_bound L.1 k M L.2 hM hk.1.le hgL haL hangle hu
  change k * L.length < Real.pi / 2 at hfreq
  change (L.run k (M, 0)).1 ≤ M * Real.cos (k * L.length) at hbound
  refine ⟨hbound, hfreq, fun hd => ?_⟩
  have hpos := mul_pos hk.1 hd
  have hcos : Real.cos (k * L.length) < 1 := by
    simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
      ⟨hpos.le, by linarith [Real.pi_pos]⟩ hpos
  exact hbound.trans_lt (by simpa using mul_lt_mul_of_pos_left hcos hM)

end Layout
end Pineda42339
