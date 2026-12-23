/- GID: D5/S3/Geometry/Lorentz/NestedShell/MassCurvature
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/NestedShell/MassCurvature
   mirror-E: none(waiver:arbitrary-finite-shell-stack)
   anchors: []
   utility: none
   digest: Strict directional curvature of the exterior mass of ordered ordinary shells. -/
import Mathlib

noncomputable section
namespace D5.S3.Geometry.Lorentz.NestedShell.MassCurvature

/-- The affine variation of one proper mass at a fixed areal radius. -/
structure Layer where
  radius : ℝ
  mass : ℝ
  rate : ℝ

inductive Stack where
  | first (s : Layer)
  | outer (inside : Stack) (s : Layer)

def radius : Stack → ℝ
  | .first s | .outer _ s => s.radius

private def load (s : Layer) (t : ℝ) := s.mass + t * s.rate

/-- Ordinary Israel jump at rest, in geometric units. -/
def junction (R x m : ℝ) := x + m * Real.sqrt (1 - 2*x/R) - m^2/(2*R)

/-- Exterior mass obtained by iterating the actual energy jumps. -/
def exterior (center : ℝ) : Stack → ℝ → ℝ
  | .first s, t => junction s.radius center (load s t)
  | .outer i s, t => junction s.radius (exterior center i t) (load s t)

/-- Signed outgoing square root, scaled by the square root of areal radius. -/
def gap (center : ℝ) : Stack → ℝ → ℝ
  | .first s, t => Real.sqrt (s.radius-2*center) - load s t / Real.sqrt s.radius
  | .outer i s, t => Real.sqrt (s.radius-radius i + (gap center i t)^2) -
      load s t / Real.sqrt s.radius

def Ordered (center : ℝ) : Stack → Prop
  | .first s => 0 < s.radius ∧ 2*center ≤ s.radius
  | .outer i s => Ordered center i ∧ radius i < s.radius

/-- Only the outgoing roots from layer two on enter the curvature coefficients. -/
def PositiveOuterRoots (center : ℝ) : Stack → Prop
  | .first _ => True
  | .outer i s => PositiveOuterRoots center i ∧ 0 < gap center (.outer i s) 0

def Active : Stack → Prop
  | .first s => s.rate ≠ 0
  | .outer i s => Active i ∨ s.rate ≠ 0

private theorem radius_pos {c : ℝ} {i : Stack} (h : Ordered c i) : 0 < radius i := by
  induction i with
  | first s => exact h.1
  | outer i s ih => exact (ih h.1).trans h.2

private theorem one_jump {R x : ℝ} (m : ℝ) (hR : 0 < R) (hx : 0 ≤ R-2*x) :
    junction R x m = (R - (Real.sqrt (R-2*x)-m/Real.sqrt R)^2)/2 := by
  have he : 1-2*x/R = (R-2*x)/R := by field_simp
  rw [junction, he, Real.sqrt_div hx]
  generalize ha : Real.sqrt (R-2*x) = a
  generalize hb : Real.sqrt R = b
  have ha2 : a^2=R-2*x := ha ▸ Real.sq_sqrt hx
  have hb2 : b^2=R := hb ▸ Real.sq_sqrt hR.le
  have hz : b ≠ 0 := hb ▸ (Real.sqrt_pos.mpr hR).ne'
  rw [show x=(R-a^2)/2 by linarith, ← hb2]
  field_simp
  ring

private theorem exterior_eq {c : ℝ} (i : Stack) (h : Ordered c i) (t : ℝ) :
    exterior c i t = (radius i - (gap c i t)^2)/2 := by
  induction i with
  | first s => exact one_jump _ h.1 (sub_nonneg.mpr h.2)
  | outer i s ih =>
    have hp : 0 < s.radius-radius i+(gap c i t)^2 := by linarith [h.2, sq_nonneg (gap c i t)]
    have hid : s.radius - 2*exterior c i t = s.radius-radius i+(gap c i t)^2 := by
      rw [ih h.1]; ring
    change junction _ _ _ = _
    rw [one_jump (x := exterior c i t) (R := s.radius) _ (radius_pos h) (by rw [hid]; exact hp.le), hid]
    rfl

private def speed (c : ℝ) : Stack → ℝ → ℝ
  | .first s, _ => -s.rate / Real.sqrt s.radius
  | .outer i s, t => (gap c i t / Real.sqrt (s.radius-radius i+(gap c i t)^2)) *
      speed c i t - s.rate / Real.sqrt s.radius

private def accel (c : ℝ) : Stack → ℝ → ℝ
  | .first _, _ => 0
  | .outer i s, t =>
    let q := gap c i t
    let d := s.radius-radius i
    let h := Real.sqrt (d+q^2)
    d / h^3 * (speed c i t)^2 + (q/h)*accel c i t

private theorem gap_root {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ} {v t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun x => Real.sqrt (d+(f x)^2)) (f t / Real.sqrt (d+(f t)^2) * v) t := by
  have hpos : 0 < d+(f t)^2 := by positivity
  convert ((hf.pow 2).const_add d).sqrt hpos.ne' using 1
  simp only [Pi.pow_apply]
  ring_nf

private theorem gap_ratio {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ} {v t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun x => f x/Real.sqrt (d+(f x)^2))
      (d / (Real.sqrt (d+(f t)^2))^3 * v) t := by
  have hp : 0 < d+(f t)^2 := by positivity
  have hq := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.mpr hp).ne'
  convert hf.div (gap_root hd hf) hn using 1
  field_simp
  nlinarith [congrArg (fun z : ℝ => z*v) hq]

private theorem derivatives {c : ℝ} (i : Stack) (ho : Ordered c i) (t : ℝ) :
    HasDerivAt (gap c i) (speed c i t) t ∧ HasDerivAt (speed c i) (accel c i t) t := by
  induction i with
  | first s =>
    have h := (((hasDerivAt_id t).mul_const s.rate).const_add s.mass).div_const (Real.sqrt s.radius)
    constructor
    · simpa [gap, speed, load, div_eq_mul_inv] using h.const_sub (Real.sqrt (s.radius-2*c))
    · exact hasDerivAt_const _ _
  | outer i s ih =>
    obtain ⟨hv,ha⟩ := ih ho.1
    have hd := sub_pos.mpr ho.2
    have h := (((hasDerivAt_id t).mul_const s.rate).const_add s.mass).div_const (Real.sqrt s.radius)
    constructor
    · simpa [gap, speed, load, Pi.sub_def] using (gap_root hd hv).sub h
    · convert (((gap_ratio hd hv).mul ha).sub_const (s.rate/Real.sqrt s.radius)) using 1
      · simp [speed]
      · simp only [accel]
        ring

private theorem root_times_accel {c : ℝ} (i : Stack) (hp : PositiveOuterRoots c i)
    (hn : 0 ≤ accel c i 0) :
    0 ≤ gap c i 0 * accel c i 0 ∧
      (0 < accel c i 0 → 0 < gap c i 0 * accel c i 0) := by
  cases i with
  | first s => simp [accel]
  | outer i s => exact ⟨mul_nonneg hp.2.le hn, mul_pos hp.2⟩

private theorem rigidity {c : ℝ} (i : Stack) (ho : Ordered c i) (hp : PositiveOuterRoots c i) :
    0 ≤ accel c i 0 ∧ (Active i → speed c i 0 ≠ 0 ∨ 0 < accel c i 0) := by
  induction i with
  | first s =>
    refine ⟨le_rfl, fun ha => Or.inl ?_⟩
    exact div_ne_zero (neg_ne_zero.mpr ha) (Real.sqrt_pos.mpr ho.1).ne'
  | outer i s ih =>
    obtain ⟨hn, hk⟩ := ih ho.1 hp.1
    let q := gap c i 0
    let d := s.radius-radius i
    let u := Real.sqrt (d+q^2)
    obtain ⟨hqa, hstrict⟩ := root_times_accel i hp.1 hn
    have hd : 0 < d := sub_pos.mpr ho.2
    have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
    have ha : accel c (.outer i s) 0 = d/u^3*(speed c i 0)^2+q/u*accel c i 0 := rfl
    have hpos := div_pos hd (pow_pos hu 3)
    have hbound : 0 ≤ q/u * accel c i 0 := by
      rw [div_mul_eq_mul_div]; exact div_nonneg hqa hu.le
    rw [ha]
    constructor
    · positivity
    · intro hactive
      by_cases h : speed c i 0 = 0
      · by_cases hi : Active i
        · have hprev := (hk hi).resolve_left (not_not.mpr h)
          right
          apply add_pos_of_nonneg_of_pos (mul_nonneg hpos.le (sq_nonneg _))
          rw [div_mul_eq_mul_div]; exact div_pos (hstrict hprev) hu
        · have hs := hactive.resolve_left hi
          left
          simp only [speed, h, mul_zero, zero_sub, neg_ne_zero]
          exact div_ne_zero hs (Real.sqrt_pos.mpr (radius_pos ho)).ne'
      · right
        exact add_pos_of_pos_of_nonneg (mul_pos hpos (sq_pos_of_ne_zero h))
          hbound

private theorem active_curvature (c : ℝ) (i : Stack) (ho : Ordered c i) (hp : PositiveOuterRoots c i)
    (ha : Active i) : deriv (deriv (exterior c i)) 0 < 0 := by
  have first (t : ℝ) : HasDerivAt (exterior c i) (-(gap c i t * speed c i t)) t := by
    rw [show exterior c i = _ from funext (exterior_eq i ho)]
    convert ((((derivatives i ho t).1.pow 2).const_sub (radius i)).div_const 2) using 1
    ring
  have hfun : deriv (exterior c i) = fun t => -(gap c i t * speed c i t) :=
    funext fun t => (first t).deriv
  obtain ⟨h1,h2⟩ := derivatives i ho 0
  have hh := (h1.mul h2).neg.deriv
  simp only [Pi.neg_def, Pi.mul_def] at hh
  rw [hfun, hh]
  obtain ⟨hn, hs⟩ := rigidity i ho hp
  obtain ⟨hqa, hstrict⟩ := root_times_accel i hp hn
  rcases hs ha with h | h
  · nlinarith [sq_pos_of_ne_zero h, hqa]
  · nlinarith [sq_nonneg (speed c i 0), hstrict h]
private theorem inactive_constant (c : ℝ) (i : Stack) (h : ¬Active i) (t : ℝ) :
    exterior c i t = exterior c i 0 := by
  induction i with
  | first s =>
    have hz : s.rate = 0 := not_ne_iff.mp h
    simp [exterior, load, hz]
  | outer i s ih =>
    obtain ⟨hi, hs⟩ := not_or.mp h
    have hz : s.rate = 0 := not_ne_iff.mp hs
    simp [exterior, load, hz, ih hi]

/-- The exterior mass has nonpositive second variation in every proper-mass direction.
Its null directions are exactly the zero direction of the full shell stack. -/
theorem exterior_curvature (c : ℝ) (i : Stack) (ho : Ordered c i) (hp : PositiveOuterRoots c i) :
    deriv (deriv (exterior c i)) 0 ≤ 0 ∧
      (deriv (deriv (exterior c i)) 0 = 0 ↔ ¬Active i) := by
  by_cases ha : Active i
  · have hneg := active_curvature c i ho hp ha
    exact ⟨hneg.le, iff_of_false hneg.ne (not_not.mpr ha)⟩
  · have hc : exterior c i = fun _ => exterior c i 0 := funext (inactive_constant c i ha)
    have hz : deriv (deriv (exterior c i)) 0 = 0 := by rw [hc]; simp
    exact ⟨hz.le, iff_of_true hz ha⟩
end D5.S3.Geometry.Lorentz.NestedShell.MassCurvature
