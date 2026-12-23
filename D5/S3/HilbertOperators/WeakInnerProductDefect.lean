/- GID: D5/S3/HilbertOperators/WeakInnerProductDefect
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/WeakInnerProductDefect
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weak pairing limits bound the squared inner-product defect by residual norm losses. -/

module

public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology

namespace D5.S3.HilbertOperators.WeakInnerProductDefect

universe u

/-- Two vector families with target vectors and squared norm limits. -/
public structure Problem where
  K : Type
  E : Type u
  I : Type u
  [scalar : RCLike K]
  [normed : NormedAddCommGroup E]
  [space : InnerProductSpace K E]
  l : Filter I
  x : I → E
  y : I → E
  a : E
  b : E
  A : ℝ
  B : ℝ

/-- The squared inner-product defect at a proposed pairing limit. -/
@[expose] public def readout (p : Problem.{u}) (c : p.K) : ℝ :=
  letI := p.scalar
  letI := p.normed
  letI := p.space
  ‖c - inner p.K p.a p.b‖ ^ 2

private theorem residual_norm_sq {K E I : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] {l : Filter I} {x : I → E} {a : E} {A : ℝ}
    (hn : Tendsto (fun i => ‖x i‖ ^ 2) l (𝓝 A))
    (hp : Tendsto (fun i => RCLike.re (inner K (x i) a)) l (𝓝 (‖a‖ ^ 2))) :
    Tendsto (fun i => ‖x i - a‖ ^ 2) l (𝓝 (A - ‖a‖ ^ 2)) := by
  have h := (hn.sub (hp.const_mul 2)).add_const (‖a‖ ^ 2)
  have he : (fun i => ‖x i - a‖ ^ 2) =
      (fun i => ‖x i‖ ^ 2 - 2 * RCLike.re (inner K (x i) a) + ‖a‖ ^ 2) :=
    funext fun i => norm_sub_sq (𝕜 := K) (x i) a
  have htarget : A - 2 * ‖a‖ ^ 2 + ‖a‖ ^ 2 = A - ‖a‖ ^ 2 := by ring
  rw [he, ← htarget]
  exact h

/-- The loss of squared norms under weak convergence controls the pairing defect. -/
public theorem weak_inner_product_defect :
    let observe : (p : Problem.{u}) → p.K → ℝ := readout
    ∀ (p : Problem.{u}) (c : p.K),
      letI := p.scalar
      letI := p.normed
      letI := p.space
      p.l.NeBot →
      (∀ z, Tendsto (fun i => inner p.K (p.x i) z) p.l (𝓝 (inner p.K p.a z))) →
      (∀ z, Tendsto (fun i => inner p.K z (p.y i)) p.l (𝓝 (inner p.K z p.b))) →
      Tendsto (fun i => ‖p.x i‖ ^ 2) p.l (𝓝 p.A) →
      Tendsto (fun i => ‖p.y i‖ ^ 2) p.l (𝓝 p.B) →
      Tendsto (fun i => inner p.K (p.x i) (p.y i)) p.l (𝓝 c) →
      observe p c ≤ (p.A - ‖p.a‖ ^ 2) * (p.B - ‖p.b‖ ^ 2) := by
  intro observe p c
  let _ := p.scalar
  let _ := p.normed
  let _ := p.space
  intro hfilter hx hy hA hB hc
  let _ : p.l.NeBot := hfilter
  change ‖c - inner p.K p.a p.b‖ ^ 2 ≤ _
  have hxa : Tendsto (fun i => RCLike.re (inner p.K (p.x i) p.a)) p.l (𝓝 (‖p.a‖ ^ 2)) := by
    simpa only [Function.comp_def, inner_self_eq_norm_sq] using
      (RCLike.continuous_re (K := p.K)).continuousAt.tendsto.comp (hx p.a)
  have hyb : Tendsto (fun i => RCLike.re (inner p.K (p.y i) p.b)) p.l (𝓝 (‖p.b‖ ^ 2)) := by
    have h := (RCLike.continuous_re (K := p.K)).continuousAt.tendsto.comp (hy p.b)
    simpa only [Function.comp_def, inner_re_symm (𝕜 := p.K) p.b, inner_self_eq_norm_sq] using h
  have hleft := residual_norm_sq (K := p.K) hA hxa
  have hright := residual_norm_sq (K := p.K) hB hyb
  have hres : Tendsto (fun i => inner p.K (p.x i - p.a) (p.y i - p.b))
      p.l (𝓝 (c - inner p.K p.a p.b)) := by
    have h := ((hc.sub (hx p.b)).sub (hy p.a)).add_const (inner p.K p.a p.b)
    have he : (fun i => inner p.K (p.x i - p.a) (p.y i - p.b)) =
        (fun i => inner p.K (p.x i) (p.y i) - inner p.K (p.x i) p.b -
          inner p.K p.a (p.y i) + inner p.K p.a p.b) := by
      funext i
      simp only [inner_sub_left, inner_sub_right]
      ring
    have htarget : c - inner p.K p.a p.b - inner p.K p.a p.b +
        inner p.K p.a p.b = c - inner p.K p.a p.b := by ring
    rw [he, ← htarget]
    exact h
  apply le_of_tendsto_of_tendsto' (hres.norm.pow 2) (hleft.mul hright)
  intro i
  have hi := inner_mul_inner_self_le (𝕜 := p.K) (p.x i - p.a) (p.y i - p.b)
  rw [norm_inner_symm (𝕜 := p.K) (p.y i - p.b) (p.x i - p.a),
    ← pow_two, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hi
  exact hi

end D5.S3.HilbertOperators.WeakInnerProductDefect
