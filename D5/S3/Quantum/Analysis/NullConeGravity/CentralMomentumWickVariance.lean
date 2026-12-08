/- GID: D5/S3/Quantum/Analysis/NullConeGravity/CentralMomentumWickVariance
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/CentralMomentumWickVariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive quadratic Wick readout bounds the squared central covariance contribution. -/

module

public import D5.S3.Quantum.Analysis.NullConeGravity.TwoClockWickCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.CentralMomentumWickVariance

/-- A real symmetric matrix in the coordinates of a central momentum and one radiation pair. -/
structure Block where
  pp : ℝ
  px : ℝ
  py : ℝ
  xx : ℝ
  xy : ℝ
  yy : ℝ

/-- The quadratic form of a symmetric block. -/
def Block.quadratic (g : Block) (p x y : ℝ) : ℝ :=
  g.pp * p^2 + 2 * g.px * p * x + 2 * g.py * p * y +
    g.xx * x^2 + 2 * g.xy * x * y + g.yy * y^2

/-- Subtract the rank-one covariance carried by the central conditional mean. -/
noncomputable def conditional (s : Block) : Block :=
  ⟨0, 0, 0, s.xx - s.px^2 / s.pp, s.xy - s.px * s.py / s.pp, s.yy - s.py^2 / s.pp⟩

/-- Add the rank-one covariance of (v) times the outer product of ((1,a,b)). -/
def restoreCentral (r : Block) (v a b : ℝ) : Block :=
  ⟨v, v*a, v*b, r.xx + v*a^2, r.xy + v*a*b, r.yy + v*b^2⟩

/-- For positive central variance, the radiation uncertainty test on the Schur complement. -/
def compatible (c : ℝ) (s : Block) : Prop :=
  let r := conditional s
  TwoClockWickCost.compatible c r.xx r.yy r.xy

/-- The centered Wick variance, (2\operatorname{tr}((G\Sigma)^2)+
\tfrac12\operatorname{tr}((GJ)^2)), for commutator (J_{xy}=c). -/
def wickVariance (c : ℝ) (g s : Block) : ℝ :=
  let pp := g.pp*s.pp + g.px*s.px + g.py*s.py
  let px := g.pp*s.px + g.px*s.xx + g.py*s.xy
  let py := g.pp*s.py + g.px*s.xy + g.py*s.yy
  let xp := g.px*s.pp + g.xx*s.px + g.xy*s.py
  let xx := g.px*s.px + g.xx*s.xx + g.xy*s.xy
  let xy := g.px*s.py + g.xx*s.xy + g.xy*s.yy
  let yp := g.py*s.pp + g.xy*s.px + g.yy*s.py
  let yx := g.py*s.px + g.xy*s.xx + g.yy*s.xy
  let yy := g.py*s.py + g.xy*s.xy + g.yy*s.yy
  2 * (pp^2 + xx^2 + yy^2 + 2 * (px*xp + py*yp + xy*yx)) -
    c^2 * (g.xx*g.yy - g.xy^2)

private theorem radiation_det_nonneg {g : Block} (hg : ∀ p x y, 0 ≤ g.quadratic p x y) :
    0 ≤ g.xx * g.yy - g.xy^2 := by
  have ha : 0 ≤ g.xx := by simpa [Block.quadratic] using hg 0 1 0
  rcases ha.eq_or_lt with ha | ha
  · have hb : g.xy = 0 := by
      by_contra hb
      have h : 0 ≤ 2 * g.xy * (-(g.yy + 1) / (2 * g.xy)) + g.yy := by
        simpa [Block.quadratic, ← ha] using hg 0 (-(g.yy + 1) / (2 * g.xy)) 1
      have hz : 2 * g.xy ≠ 0 := mul_ne_zero (by norm_num) hb
      have hcalc : 2 * g.xy * (-(g.yy + 1) / (2 * g.xy)) + g.yy = -1 := by
        field_simp [hz]
        ring
      rw [hcalc] at h
      linarith
    simp [← ha, hb]
  · have h : 0 ≤ g.xx * (g.xx * g.yy - g.xy^2) := by
      have hs := hg 0 g.xy (-g.xx)
      simp only [Block.quadratic, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add] at hs
      nlinarith only [hs]
    exact nonneg_of_mul_nonneg_right h ha

private theorem radiation_quadratic_nonneg {c x y z : ℝ}
    (h : TwoClockWickCost.compatible c x y z) (a b : ℝ) :
    0 ≤ x*a^2 + 2*z*a*b + y*b^2 := by
  rcases h with ⟨hx, hy, hdet⟩
  rcases hx.eq_or_lt with hx | hx
  · have hz : z = 0 := by
      have hc := sq_nonneg c
      have hzz := sq_nonneg z
      rw [← hx] at hdet
      nlinarith only [hdet, hc, hzz]
    rw [← hx, hz]
    simpa using mul_nonneg hy (sq_nonneg b)
  · have hd : 0 ≤ x * y - z^2 := le_trans (by positivity) hdet
    have heq : x * (x*a^2 + 2*z*a*b + y*b^2) =
        (x*a + z*b)^2 + (x*y - z^2)*b^2 := by ring
    have hp : 0 ≤ x * (x*a^2 + 2*z*a*b + y*b^2) :=
      heq ▸ add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hp hx

private theorem conditional_variance_nonneg {c : ℝ} {g : Block}
    (hg : ∀ p x y, 0 ≤ g.quadratic p x y) {s : Block} (hs : compatible c s) :
    0 ≤ wickVariance c g (conditional s) := by
  let r := conditional s
  let d := g.xx * g.yy - g.xy^2
  have hd : 0 ≤ d := radiation_det_nonneg hg
  change TwoClockWickCost.compatible c r.xx r.yy r.xy at hs
  have ha : 0 ≤ g.xx := by simpa [Block.quadratic] using hg 0 1 0
  rcases ha.eq_or_lt with ha | ha
  · have hb : g.xy = 0 := by
      dsimp [d] at hd
      rw [← ha] at hd
      nlinarith only [hd, sq_nonneg g.xy]
    have heq : wickVariance c g r = 2 * (g.yy * r.yy)^2 := by
      simp [wickVariance, r, conditional, ← ha, hb]
    exact heq.symm ▸ (by positivity : 0 ≤ 2 * (g.yy * r.yy)^2)
  · have hunc : 0 ≤ r.xx * r.yy - r.xy^2 - c^2/4 := sub_nonneg.mpr hs.2.2
    have hgap : g.xx^2 * wickVariance c g r =
        2*(g.xx^2*r.xx + 2*g.xx*g.xy*r.xy + g.xy^2*r.yy - d*r.yy)^2 +
          8*d*(g.xx*r.xy + g.xy*r.yy)^2 + 4*g.xx^2*d*(r.xx*r.yy - r.xy^2 - c^2/4) := by
      simp only [wickVariance, d, r, conditional]
      ring
    have hnon : 0 ≤ g.xx^2 * wickVariance c g r := by rw [hgap]; positivity
    exact nonneg_of_mul_nonneg_right hnon (sq_pos_of_pos ha)

private theorem schur_completion (c : ℝ) (g s : Block) (hv : 0 < s.pp) :
    let r := conditional s
    let a := s.px / s.pp
    let b := s.py / s.pp
    let x := g.px + g.xx*a + g.xy*b
    let y := g.py + g.xy*a + g.yy*b
    wickVariance c g s = wickVariance c g r +
      4*s.pp*r.quadratic 0 x y + 2*s.pp^2*(g.quadratic 1 a b)^2 := by
  simp only [wickVariance, conditional, Block.quadratic]
  field_simp [ne_of_gt hv]
  ring

/-- The Schur expansion of a positive quadratic Wick readout and its
unavoidable central contribution, for any allowed cross-covariance. -/
theorem central_momentum_wick_variance :
    let readout := wickVariance
    ∀ (c : ℝ) (g s : Block), 0 < s.pp →
      (∀ p x y, 0 ≤ g.quadratic p x y) →
      compatible c s →
      let r := conditional s
      let a := s.px / s.pp
      let b := s.py / s.pp
      let x := g.px + g.xx*a + g.xy*b
      let y := g.py + g.xy*a + g.yy*b
      restoreCentral r s.pp a b = s ∧
      0 ≤ readout c g r ∧
      0 ≤ r.quadratic 0 x y ∧
      readout c g s = readout c g r + 4*s.pp*r.quadratic 0 x y + 2*s.pp^2*(g.quadratic 1 a b)^2 ∧
      2*s.pp^2*(g.quadratic 1 a b)^2 ≤ readout c g s := by
  dsimp only
  intro c g s hv hg hs
  let r := conditional s
  let a := s.px / s.pp
  let b := s.py / s.pp
  let x := g.px + g.xx*a + g.xy*b
  let y := g.py + g.xy*a + g.yy*b
  have hrestore : restoreCentral r s.pp a b = s := by
    rcases s with ⟨v, sx, sy, vx, vxy, vy⟩
    simp only at hv
    simp only [restoreCentral, conditional, r, a, b, Block.mk.injEq]
    field_simp [ne_of_gt hv]
    and_intros <;> first | exact True.intro | ring
  have hr : 0 ≤ wickVariance c g r := conditional_variance_nonneg hg hs
  have hcross : 0 ≤ r.quadratic 0 x y := by
    have hn := radiation_quadratic_nonneg hs x y
    simpa [Block.quadratic] using hn
  have heq := schur_completion c g s hv
  refine ⟨hrestore, hr, hcross, heq, ?_⟩
  have hp : 0 ≤ 4*s.pp*r.quadratic 0 x y := by positivity
  linarith only [heq, hr, hp]

end D5.S3.Quantum.Analysis.NullConeGravity.CentralMomentumWickVariance
