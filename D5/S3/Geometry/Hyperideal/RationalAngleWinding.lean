/- GID: D5/S3/Geometry/Hyperideal/RationalAngleWinding
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/RationalAngleWinding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Hyperideal/CFMPRationalAngleWinding.literal_mixed_surrogate_prefix_angles; instance=D5/S3/Geometry/Hyperideal/CFMPRationalAngleWinding.literalMixedPasses
   digest: Exact half-plane winding and signed-square comparisons for rational directions. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational increment winding

Accumulate rational directions as Gaussian integers. Locally bounded increments
let a half-plane bit retain the full-turn count without approximating π.
-/
namespace CFMPAngleWind
noncomputable section
open Real
local instance (priority := 10) (p : Prop) : Decidable p := Classical.propDecidable p

def index (t : ℝ) : ℤ := ⌊t / π⌋

def lower (t : ℝ) : Prop := sin t < 0 ∨ (sin t = 0 ∧ cos t < 0)

theorem lower_iff_odd (t : ℝ) : lower t ↔ Odd (index t) := by
  let n := index t
  let u := t - (n : ℝ) * π
  have hu₀ : 0 ≤ u := Int.sub_floor_div_mul_nonneg _ Real.pi_pos
  have huπ : u < π := Int.sub_floor_div_mul_lt _ Real.pi_pos
  have htu : u + (n : ℝ) * π = t := by dsimp [u]; ring
  change (sin t < 0 ∨ (sin t = 0 ∧ cos t < 0)) ↔ Odd n
  rw [← htu, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
  rcases Int.even_or_odd n with he | ho
  · have hs : 0 ≤ sin u := le_iff_eq_or_lt.mp hu₀ |>.elim
      (fun h => by rw [← h, Real.sin_zero]) (fun h => (Real.sin_pos_of_pos_of_lt_pi h huπ).le)
    have hn : ¬ Odd n := (Int.not_odd_iff_even.mpr he)
    rw [he.neg_one_zpow, one_mul, one_mul, iff_false_intro hn]
    refine ⟨fun hx => ?_, False.elim⟩
    rcases hx with hx | ⟨hz,hc⟩
    · exact (not_lt_of_ge hs) hx
    · have hu : u = 0 := by
        by_contra hne
        exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hu₀ (Ne.symm hne)) huπ).ne' hz
      rw [hu, Real.cos_zero] at hc
      norm_num at hc
  · rw [ho.neg_one_zpow, iff_true_intro ho]
    rcases eq_or_lt_of_le hu₀ with hz | hp
    · simp [← hz]
    · refine ⟨fun _ => trivial, fun _ => Or.inl ?_⟩
      linarith [Real.sin_pos_of_pos_of_lt_pi hp huπ]

theorem index_step (t a : ℝ) (ha₀ : 0 < a) (haπ : a < π) :
    index (t + a) = index t ∨ index (t + a) = index t + 1 := by
  have hp := Real.pi_pos
  have hm : t / π ≤ (t + a) / π := div_le_div_of_nonneg_right (by linarith) hp.le
  have hM : (t + a) / π ≤ t / π + 1 := by
    rw [add_div]
    have : a / π < 1 := (div_lt_iff₀ hp).2 (by simpa using haπ)
    linarith
  have hlo := Int.floor_mono hm
  have hhi := Int.floor_mono hM
  rw [Int.floor_add_one] at hhi
  unfold index
  omega

noncomputable def jumps (t : ℝ) : List ℝ → ℤ
  | [] => 0
  | a :: xs => (if (lower t ↔ lower (t+a)) then 0 else 1) + jumps (t+a) xs

theorem jumps_index (xs : List ℝ) (t : ℝ)
    (h : ∀ a ∈ xs, 0 < a ∧ a < π) : jumps t xs = index (t + xs.sum) - index t := by
  classical
  induction xs generalizing t with
  | nil => simp [jumps]
  | cons a xs ih =>
    have ha := h a (by simp)
    have hxs : ∀ b ∈ xs, 0 < b ∧ b < π := fun b hb => h b (by simp [hb])
    rw [jumps, ih (t + a) hxs, List.sum_cons, ← add_assoc]
    have hj := index_step t a ha.1 ha.2
    simp only [lower_iff_odd]
    rcases hj with he | ho
    · simp [he]
    · have hn : ¬ (Odd (index t) ↔ Odd (index t + 1)) := by
        rcases Int.even_or_odd (index t) with h₀ | h₁
        · have hh : Odd (index t + 1) := by
            obtain ⟨k,hk⟩ := h₀
            exact ⟨k, by omega⟩
          simp [Int.not_odd_iff_even.mpr h₀, hh]
        · have hh : Even (index t + 1) := by
            obtain ⟨k,hk⟩ := h₁
            exact ⟨k+1, by omega⟩
          simp [h₁, Int.not_odd_iff_even.mpr hh]
      rw [ho, ite_eq_right hn]
      omega

theorem below_two_pi_iff (xs : List ℝ) (h : ∀ a ∈ xs, 0 < a ∧ a < π) :
    xs.sum < 2 * π ↔ jumps 0 xs < 2 := by
  rw [jumps_index xs 0 h]
  simp only [zero_add, index, zero_div, Int.floor_zero, sub_zero]
  rw [Int.floor_lt]
  norm_num
  exact (div_lt_iff₀ Real.pi_pos).symm

abbrev Gaussian := ℤ × ℤ

def mulG (a b : Gaussian) : Gaussian :=
  (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)

def lowerG (a : Gaussian) : Bool :=
  decide (a.2 < 0 ∨ (a.2 = 0 ∧ a.1 < 0))

def countG (a : Gaussian) : List Gaussian → ℤ
  | [] => 0
  | b :: bs => (if lowerG a == lowerG (mulG a b) then 0 else 1) + countG (mulG a b) bs

def angle (D p : ℤ) : ℝ := 2 * arctan ((p : ℝ) / D)

def direction (D p : ℤ) : Gaussian := (D^2 - p^2, 2*D*p)

def Along (z : Gaussian) (t : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (z.1 : ℝ) = r * cos t ∧ (z.2 : ℝ) = r * sin t

theorem along_mul {a b : Gaussian} {t u : ℝ} (ha : Along a t) (hb : Along b u) :
    Along (mulG a b) (t+u) := by
  obtain ⟨r,hr,hra,hia⟩ := ha
  obtain ⟨s,hs,hrb,hib⟩ := hb
  refine ⟨r*s, mul_pos hr hs, ?_, ?_⟩
  · simp only [mulG, Int.cast_sub, Int.cast_mul, hra, hrb, hia, hib, Real.cos_add]
    ring
  · simp only [mulG, Int.cast_add, Int.cast_mul, hra, hrb, hia, hib, Real.sin_add]
    ring

theorem along_lower {a : Gaussian} {t : ℝ} (h : Along a t) :
    lowerG a = true ↔ lower t := by
  obtain ⟨r,hr,hx,hy⟩ := h
  simp only [lowerG, decide_eq_true_eq, lower]
  have h₁ : a.2 < 0 ↔ sin t < 0 := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_zero, hy]
    constructor
    · intro hh
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg hr.le hn)) hh
    · exact mul_neg_of_pos_of_neg hr
  have h₂ : a.2 = 0 ↔ sin t = 0 := by
    rw [← Int.cast_inj (α := ℝ), Int.cast_zero, hy, mul_eq_zero]
    simp [hr.ne']
  have h₃ : a.1 < 0 ↔ cos t < 0 := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_zero, hx]
    constructor
    · intro hh
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg hr.le hn)) hh
    · exact mul_neg_of_pos_of_neg hr
  rw [h₁,h₂,h₃]

theorem angle_range {D p : ℤ} (hD : 0 < D) (hp : 0 < p) :
    0 < angle D p ∧ angle D p < π := by
  unfold angle
  have harg : 0 < (p : ℝ) / D := div_pos (by exact_mod_cast hp) (by exact_mod_cast hD)
  exact ⟨by linarith [Real.arctan_pos.mpr harg],
    by linarith [Real.arctan_lt_pi_div_two ((p : ℝ) / D)]⟩

theorem along_direction {D p : ℤ} (hD : 0 < D) : Along (direction D p) (angle D p) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  let x : ℝ := (p : ℝ) / D
  have hq : 0 < 1 + x ^ 2 := by positivity
  have hs := Real.sq_sqrt hq.le
  have hn : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hr : ((D : ℝ)^2 + (p : ℝ)^2) = (D : ℝ)^2 * (1 + x ^ 2) := by
    dsimp [x]
    field_simp
  refine ⟨(D : ℝ)^2 + (p : ℝ)^2, by positivity, ?_, ?_⟩
  · change ((D^2-p^2 : ℤ) : ℝ) = ((D : ℝ)^2+(p : ℝ)^2) * cos (2 * arctan x)
    push_cast
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, hs, hr]
    field_simp
    dsimp [x]
    field_simp
    ring
  · change ((2*D*p : ℤ) : ℝ) = ((D : ℝ)^2+(p : ℝ)^2) * sin (2 * arctan x)
    push_cast
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, hr]
    field_simp
    rw [hs]
    dsimp [x]
    field_simp


theorem cos_angle_exact {D p : ℤ} (hD : 0 < D) :
    cos (angle D p) = ((D : ℝ)^2 - (p : ℝ)^2) / ((D : ℝ)^2 + (p : ℝ)^2) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  let x : ℝ := (p : ℝ) / D
  have hq : 0 < 1 + x ^ 2 := by positivity
  have hs := Real.sq_sqrt hq.le
  change cos (2 * arctan x) = _
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, hs]
  dsimp [x]
  field_simp
  ring

theorem cosine_lower_test {n g v r : ℝ} (hg : 0 < g) (hv : 0 < v) (hr : 0 < r)
    (h : n ≤ 0 ∨ n^2*r^2 < g*v^2) : n / √g < v / r := by
  have hs : 0 < √g := Real.sqrt_pos.2 hg
  rcases h with hn | hh
  · exact (div_nonpos_of_nonpos_of_nonneg hn hs.le).trans_lt (div_pos hv hr)
  · by_cases hn : n ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hn hs.le).trans_lt (div_pos hv hr)
    · apply (div_lt_div_iff₀ hs hr).2
      apply (sq_lt_sq₀ (mul_nonneg (le_of_not_ge hn) hr.le) (mul_nonneg hv.le hs.le)).1
      rw [mul_pow, mul_pow, Real.sq_sqrt hg.le, mul_comm (v^2) g]
      exact hh

theorem cosine_upper_test {n g m r : ℝ} (hn : 0 < n) (hg : 0 < g) (hm : 0 < m) (hr : 0 < r)
    (h : g*m^2 < n^2*r^2) : m / r < n / √g := by
  have hs : 0 < √g := Real.sqrt_pos.2 hg
  apply (div_lt_div_iff₀ hr hs).2
  apply (sq_lt_sq₀ (mul_nonneg hm.le hs.le) (mul_nonneg hn.le hr.le)).1
  rw [mul_pow, mul_pow, Real.sq_sqrt hg.le, mul_comm (m^2) g]
  exact h

theorem of_cos_corners_lower {θ hi : ℝ} {D p : ℤ} (hD : 0 < D) (hp : 0 < p)
    (ht : 0 ≤ θ) (hh : cos θ ≤ hi)
    (hv : hi < ((D : ℝ)^2 - (p : ℝ)^2) / ((D : ℝ)^2 + (p : ℝ)^2)) :
    angle D p < θ := by
  rw [← cos_angle_exact hD] at hv
  by_contra! hn
  exact (not_le_of_gt (hh.trans_lt hv))
    (Real.cos_le_cos_of_nonneg_of_le_pi ht (angle_range hD hp).2.le hn)

theorem of_cos_corners_upper {θ lo : ℝ} {D p : ℤ} (hD : 0 < D) (hp : 0 < p)
    (ht : θ ≤ π) (hh : lo ≤ cos θ)
    (hv : ((D : ℝ)^2 - (p : ℝ)^2) / ((D : ℝ)^2 + (p : ℝ)^2) < lo) :
    θ < angle D p := by
  rw [← cos_angle_exact hD] at hv
  by_contra! hn
  exact (not_le_of_gt (hv.trans_le hh))
    (Real.cos_le_cos_of_nonneg_of_le_pi (angle_range hD hp).1.le ht hn)

theorem countG_jumps {D : ℤ} (hD : 0 < D) (ps : List ℤ) (z : Gaussian) (t : ℝ)
    (h : Along z t) : countG z (ps.map (direction D)) = jumps t (ps.map (angle D)) := by
  induction ps generalizing z t with
  | nil => rfl
  | cons p ps ih =>
    let z' := mulG z (direction D p)
    have h' : Along z' (t + angle D p) := along_mul h (along_direction hD)
    have h₀ := along_lower h
    have h₁ := along_lower h'
    simp only [List.map_cons, countG, jumps]
    rw [ih z' (t + angle D p) h']
    change (if lowerG z == lowerG z' then 0 else 1) + _ = _
    rw [← h₀, ← h₁]
    cases lowerG z <;> cases lowerG z' <;> simp

theorem exact_cutoff {D : ℤ} (hD : 0 < D) {ps : List ℤ} (hp : ∀ p ∈ ps, 0 < p) :
    (ps.map (angle D)).sum < 2 * π ↔ countG (1,0) (ps.map (direction D)) < 2 := by
  rw [countG_jumps hD _ _ 0 ⟨1, by norm_num, by simp, by simp⟩]
  apply below_two_pi_iff
  intro a ha
  obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ha
  exact angle_range hD (hp p hm)

def finishG (z : Gaussian) : List Gaussian → Gaussian
  | [] => z
  | b :: bs => finishG (mulG z b) bs

theorem along_finish {D : ℤ} (hD : 0 < D) (ps : List ℤ) (z : Gaussian) (t : ℝ)
    (hz : Along z t) : Along (finishG z (ps.map (direction D))) (t + (ps.map (angle D)).sum) := by
  induction ps generalizing z t with
  | nil => simpa [finishG] using hz
  | cons p ps ih =>
    simpa only [List.map_cons, finishG, List.sum_cons, add_assoc] using
      ih (mulG z (direction D p)) (t + angle D p) (along_mul hz (along_direction hD))

theorem countG_from_one {D : ℤ} (hD : 0 < D) {ps : List ℤ} (hp : ∀ p ∈ ps, 0 < p) :
    countG (1,0) (ps.map (direction D)) = index ((ps.map (angle D)).sum) := by
  rw [countG_jumps hD _ _ 0 ⟨1, by norm_num, by simp, by simp⟩]
  have hr : ∀ a ∈ ps.map (angle D), 0 < a ∧ a < π := by
    intro a ha
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ha
    exact angle_range hD (hp p hm)
  rw [jumps_index _ _ hr]
  simp [index]

theorem above_two_of_count {D : ℤ} (hD : 0 < D) {ps : List ℤ} (hp : ∀ p ∈ ps, 0 < p)
    (hc : 2 ≤ countG (1,0) (ps.map (direction D)))
    (hs : 2 < countG (1,0) (ps.map (direction D)) ∨
      0 < (finishG (1,0) (ps.map (direction D))).2) : 2 * π < (ps.map (angle D)).sum := by
  let t := (ps.map (angle D)).sum
  have hh := countG_from_one hD hp
  change _ = index t at hh
  rw [hh] at hc hs
  have h0 : 2 * π ≤ t := by
    have hh' := Int.le_floor.mp hc
    norm_num at hh'
    exact (le_div_iff₀ Real.pi_pos).mp hh'
  apply lt_of_le_of_ne h0
  intro he
  have he2 : index t = 2 := by
    rw [← he, index, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    norm_num
  rcases hs with hl | hi
  · omega
  · obtain ⟨r,_,_,hy⟩ := along_finish hD ps (1,0) 0 ⟨1, by norm_num, by simp, by simp⟩
    have hz : sin (0 + t) = 0 := by rw [zero_add, ← he, Real.sin_two_pi]
    rw [hz, mul_zero] at hy
    have hir : 0 < ((finishG (1,0) (ps.map (direction D))).2 : ℝ) := by exact_mod_cast hi
    linarith

end
end CFMPAngleWind
