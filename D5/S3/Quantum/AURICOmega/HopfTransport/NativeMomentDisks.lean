/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/NativeMomentDisks
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/NativeMomentDisks
   mirror-E: none(waiver:kernel-checked-exact-moment-region)
   anchors: []
   utility: none
   digest: Sharp centered disks characterize balanced native phase laws. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.HopfTransport.NativeMomentDisks

private theorem linear_disk (a b r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (∀ y z : ℝ, y^2 + z^2 ≤ r^2 → |a*y + b*z| ≤ t) ↔
      (a^2 + b^2) * r^2 ≤ t^2 := by
  constructor
  · intro h
    let n : ℝ := a^2 + b^2
    have hn : 0 ≤ n := by dsimp [n]; positivity
    by_cases hn0 : n = 0
    · change n * r^2 ≤ t^2
      simpa only [hn0, zero_mul] using (sq_nonneg t)
    · let s : ℝ := Real.sqrt n
      have hs : 0 < s := Real.sqrt_pos.2 (lt_of_le_of_ne hn (Ne.symm hn0))
      have hs2 : s^2 = n := Real.sq_sqrt hn
      let k : ℝ := r / s
      have hk : s*k = r := by dsimp [k]; field_simp
      have hk2 : (s*k)^2 = r^2 := congrArg (fun x : ℝ => x^2) hk
      have hpoint : (a*k)^2 + (b*k)^2 ≤ r^2 := by
        calc
          (a*k)^2 + (b*k)^2 = n*k^2 := by dsimp [n]; ring
          _ = r^2 := by rw [← hs2, ← hk2]; ring
          _ ≤ r^2 := le_rfl
      have hlinear : a*(a*k) + b*(b*k) = s*r := by
        calc
          a*(a*k) + b*(b*k) = n*k := by dsimp [n]; ring
          _ = s*r := by rw [← hs2, ← hk]; ring
      have hbound := h (a*k) (b*k) hpoint
      rw [hlinear, abs_of_nonneg (mul_nonneg hs.le hr)] at hbound
      have hsqr := (sq_le_sq₀ (mul_nonneg hs.le hr) ht).2 hbound
      change n * r^2 ≤ t^2
      simpa only [mul_pow, hs2] using hsqr
  · intro h y z hpoint
    apply abs_le_of_sq_le_sq _ ht
    calc
      (a*y+b*z)^2 ≤ (a^2+b^2)*(y^2+z^2) := by
        nlinarith only [sq_nonneg (b*y-a*z)]
      _ ≤ (a^2+b^2)*r^2 := by gcongr
      _ ≤ t^2 := h

private theorem abs_sum_bound (x y t : ℝ) :
    |x| + |y| ≤ t ↔ |x+y| ≤ t ∧ |x-y| ≤ t := by
  constructor
  · intro h
    refine ⟨(abs_add_le x y).trans h, ?_⟩
    have h' : |x| + |-y| ≤ t := by simpa only [abs_neg] using h
    simpa only [sub_eq_add_neg] using (abs_add_le x (-y)).trans h'
  · rintro ⟨hadd, hsub⟩
    have ha := abs_le.mp hadd
    have hb := abs_le.mp hsub
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]
      exact ha.2
    · rw [abs_of_nonneg hx, abs_of_neg (lt_of_not_ge hy)]
      linarith only [hb.2]
    · rw [abs_of_neg (lt_of_not_ge hx), abs_of_nonneg hy]
      linarith only [hb.1]
    · rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy)]
      linarith only [ha.1]

private theorem sharp_disks (c d r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hunit : c^2 + d^2 = 1) :
    ((∀ y z : ℝ, y^2 + z^2 ≤ r^2 → |d*y-c*z| ≤ d^2/2 ∧ |z| ≤ d^2/2) ↔
      4*r^2 ≤ d^4) ∧
    ((∀ y z : ℝ, y^2 + z^2 ≤ r^2 → |d*y-c*z| + |z| ≤ d^2) ↔
      2*(1+c)*r^2 ≤ d^4) := by
  have hfixed : 0 ≤ d^2/2 := by positivity
  have hadapt : 0 ≤ d^2 := sq_nonneg _
  constructor
  · constructor
    · intro h
      have hb := (h 0 r (by simp)).2
      rw [abs_of_nonneg hr] at hb
      have hsq := (sq_le_sq₀ hr hfixed).2 hb
      nlinarith only [hsq]
    · intro h y z hyz
      constructor
      · have hb : (d^2+(-c)^2)*r^2 ≤ (d^2/2)^2 := by
          have he : d^2+(-c)^2 = 1 := by nlinarith only [hunit]
          rw [he, one_mul]
          nlinarith only [h]
        simpa only [sub_eq_add_neg, neg_mul] using
          (linear_disk d (-c) r (d^2/2) hr hfixed).2 hb y z hyz
      · apply abs_le_of_sq_le_sq _ hfixed
        nlinarith only [h, hyz, sq_nonneg y]
  · have hminus : d^2 + (-(1+c))^2 = 2*(1+c) := by nlinarith only [hunit]
    have hplus : d^2 + (1-c)^2 = 2*(1-c) := by nlinarith only [hunit]
    constructor
    · intro h
      have hb : (d^2+(-(1+c))^2)*r^2 ≤ (d^2)^2 := by
        apply (linear_disk d (-(1+c)) r (d^2) hr hadapt).1
        intro y z hyz
        have hh := (abs_sum_bound (d*y-c*z) z (d^2)).1 (h y z hyz)
        convert hh.2 using 2
        ring
      rw [hminus] at hb
      rw [show (d^2)^2 = d^4 by ring] at hb
      exact hb
    · intro h y z hyz
      apply (abs_sum_bound (d*y-c*z) z (d^2)).2
      have hbminus : (d^2+(-(1+c))^2)*r^2 ≤ (d^2)^2 := by
        rw [hminus]
        nlinarith only [h]
      have hbplus : (d^2+(1-c)^2)*r^2 ≤ (d^2)^2 := by
        rw [hplus]
        nlinarith only [h, mul_nonneg hc (sq_nonneg r)]
      constructor
      · convert (linear_disk d (1-c) r (d^2) hr hadapt).2 hbplus y z hyz using 2
        ring
      · convert (linear_disk d (-(1+c)) r (d^2) hr hadapt).2 hbminus y z hyz using 2
        ring

private theorem block_nonnegative (w m : ℝ) :
    (0 ≤ (w+m)/4 ∧ 0 ≤ (w-m)/4) ↔ |m| ≤ w := by
  rw [abs_le]
  constructor
  · rintro ⟨ha, hb⟩
    constructor <;> linarith only [ha, hb]
  · rintro ⟨ha, hb⟩
    constructor <;> linarith only [ha, hb]

private theorem block_split (m₀ m₁ : ℝ) :
    (∃ w : ℝ, |m₀| ≤ w ∧ |m₁| ≤ 1-w) ↔ |m₀| + |m₁| ≤ 1 := by
  constructor
  · rintro ⟨w, ha, hb⟩
    linarith only [ha, hb]
  · intro h
    refine ⟨|m₀| + (1-|m₀|-|m₁|)/2, ?_, ?_⟩ <;> linarith only [h]

/-- Both tight disk criteria for nonnegative balanced phase couplings. The
moment arguments are scaled by the same positive factor to avoid divisions
in the geometric radius test. -/
theorem balanced_law_disks (c d r : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hr : 0 ≤ r)
    (hunit : c^2 + d^2 = 1) :
    let valid := fun w m : ℝ => 0 ≤ (w+m)/4 ∧ 0 ≤ (w-m)/4
    let m₀ := fun y z : ℝ => (d*y-c*z)/d^2
    let m₁ := fun z : ℝ => z/d^2
    ((∀ y z : ℝ, y^2 + z^2 ≤ r^2 → valid (1/2) (m₀ y z) ∧ valid (1/2) (m₁ z)) ↔
      4*r^2 ≤ d^4) ∧
    ((∀ y z : ℝ, y^2 + z^2 ≤ r^2 → ∃ w : ℝ, valid w (m₀ y z) ∧ valid (1-w) (m₁ z)) ↔
      2*(1+c)*r^2 ≤ d^4) := by
  dsimp only
  have hp : 0 < d^2 := pow_pos hd _
  have hb (m : ℝ) : |m/d^2| ≤ 1/2 ↔ |m| ≤ d^2/2 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, show (1/2 : ℝ) * d^2 = d^2/2 by ring]
  have hadd (m n : ℝ) : |m/d^2| + |n/d^2| ≤ 1 ↔ |m| + |n| ≤ d^2 := by
    rw [abs_div, abs_div, abs_of_pos hp, ← add_div, div_le_iff₀ hp, one_mul]
  simpa only [block_nonnegative, block_split, hb, hadd] using sharp_disks c d r hc hr hunit

end D5.S3.Quantum.AURICOmega.HopfTransport.NativeMomentDisks
