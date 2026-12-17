/- GID: D5/S3/Quantum/Analysis/NullConeGravity/AffineTraceRoot
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/AffineTraceRoot
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unique affine trace root with quantitative strict secant and perturbation bounds. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

The material areal trace row is an affine linear term plus a Lipschitz energy
of an affine momentum. A strictly positive margin gives a global scalar
root, a quantitative perturbation estimate, and the multiplication lapse
margin at differentiable states.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

namespace D5.S3.Quantum.Analysis.NullConeGravity.AffineTraceRoot

/-- The four affine coefficients of the scalar trace row. -/
structure TraceCoefficients where
  b : ℝ
  k : ℝ
  c : ℝ
  d : ℝ

/-- A scalar trace model with affine coefficients and a material energy law. -/
structure TraceModel where
  coefficients : TraceCoefficients
  energy : ℝ → ℝ

/-- The scalar trace constraint for a material energy law. -/
def traceFunction (model : TraceModel) (T : ℝ) : ℝ :=
  let p := model.coefficients
  p.b*T + p.k + model.energy (p.d + p.c*T)

private theorem energy_difference (p : TraceCoefficients) (E : ℝ → ℝ)
    (L : ℝ≥0) (hE : LipschitzWith L E) (s t : ℝ) :
    |E (p.d+p.c*t) - E (p.d+p.c*s)| ≤ |p.c| *(L : ℝ)* |t-s| := by
  have h := hE.dist_le_mul (p.d+p.c*t) (p.d+p.c*s)
  rw [Real.dist_eq, Real.dist_eq, show p.d+p.c*t-(p.d+p.c*s) = p.c*(t-s) by ring,
    abs_mul] at h
  convert h using 1
  ring

/-- Global trace root, exact margins, and quantitative stability under changing data. -/
theorem affine_trace_root (model : TraceModel) :
    let observe := traceFunction model
    let p := model.coefficients
    let E := model.energy
    ∀ L : ℝ≥0, LipschitzWith L E → |p.c| *(L : ℝ) < p.b →
      let gap := p.b-|p.c| *(L : ℝ)
      (∀ s t : ℝ, s ≤ t →
        gap*(t-s) ≤ observe t-observe s ∧
        observe t-observe s ≤ (p.b+|p.c| *(L : ℝ))*(t-s)) ∧
      (∀ t v : ℝ, HasDerivAt E v (p.d+p.c*t) →
        HasDerivAt observe (p.b+p.c*v) t ∧
        gap ≤ p.b+p.c*v ∧ p.b+p.c*v ≤ p.b+|p.c| *(L : ℝ)) ∧
      ∃ r : ℝ, observe r = 0 ∧ (∀ t, observe t = 0 → t = r) ∧
        (∀ t, gap* |t-r| ≤ |observe t|) ∧
        (∀ (p' : TraceCoefficients) (E' : ℝ → ℝ) (r' : ℝ),
          traceFunction ⟨p',E'⟩ r' = 0 →
          gap* |r-r'| ≤
            |p.b-p'.b| * |r'| + |p.k-p'.k| +
            (L : ℝ)*(|p.d-p'.d|+|p.c-p'.c| * |r'|) +
            |E (p'.d+p'.c*r') - E' (p'.d+p'.c*r')|) := by
  rcases model with ⟨p,E⟩
  dsimp only
  intro L hE hmargin
  let gap := p.b-|p.c| *(L : ℝ)
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hcp : 0 ≤ |p.c| *(L : ℝ) := mul_nonneg (abs_nonneg _) hL
  have hb : 0 < p.b := hcp.trans_lt hmargin
  have hgap : 0 < gap := sub_pos.mpr hmargin
  have hsec : ∀ s t : ℝ, s ≤ t →
      gap*(t-s) ≤ traceFunction ⟨p,E⟩ t-traceFunction ⟨p,E⟩ s ∧
      traceFunction ⟨p,E⟩ t-traceFunction ⟨p,E⟩ s ≤ (p.b+|p.c| *(L : ℝ))*(t-s) := by
    intro s t hst
    have hd := energy_difference p E L hE s t
    rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hd
    obtain ⟨hlow,hhigh⟩ := abs_le.mp hd
    unfold traceFunction gap
    dsimp only
    constructor <;> linarith
  refine ⟨hsec, ?_, ?_⟩
  · intro t v hderiv
    have hv : |v| ≤ (L : ℝ) := by
      simpa [hderiv.deriv, Real.norm_eq_abs] using
        (norm_deriv_le_of_lipschitz (x₀ := p.d+p.c*t) hE)
    have hinner : HasDerivAt (fun x : ℝ => p.d+p.c*x) p.c t := by
      simpa using ((hasDerivAt_id t).const_mul p.c).const_add p.d
    have htrace : HasDerivAt (traceFunction ⟨p,E⟩) (p.b+p.c*v) t := by
      unfold traceFunction
      dsimp only
      convert (((hasDerivAt_id t).const_mul p.b).add_const p.k).add
        (hderiv.comp t hinner) using 1
      · rfl
      · ring
    have hprod : |p.c*v| ≤ |p.c| *(L : ℝ) := by
      rw [abs_mul]
      gcongr
    obtain ⟨hlow,hhigh⟩ := abs_le.mp hprod
    refine ⟨htrace, ?_, ?_⟩ <;> linarith
  let K : ℝ≥0 := ⟨|p.c| *(L : ℝ)/p.b, div_nonneg hcp hb.le⟩
  let f := fun t : ℝ => -(p.k+E (p.d+p.c*t))/p.b
  have hf : ContractingWith K f := by
    constructor
    · change |p.c| *(L : ℝ)/p.b < 1
      exact (div_lt_one hb).mpr hmargin
    · apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.dist_eq, Real.dist_eq]
      have hid : f s-f t = -(E (p.d+p.c*s)-E (p.d+p.c*t))/p.b := by
        dsimp [f]
        ring
      rw [hid, abs_div, abs_neg, abs_of_pos hb]
      change |E (p.d+p.c*s)-E (p.d+p.c*t)|/p.b ≤
        (|p.c| *(L : ℝ)/p.b)* |s-t|
      calc
        _ ≤ (|p.c| *(L : ℝ)* |s-t|)/p.b :=
          div_le_div_of_nonneg_right (energy_difference p E L hE t s) hb.le
        _ = _ := by ring
  let r := hf.fixedPoint f
  have hfix : f r = r := hf.fixedPoint_isFixedPt
  have hr : traceFunction ⟨p,E⟩ r = 0 := by
    unfold traceFunction
    dsimp only
    dsimp [f] at hfix
    rw [div_eq_iff hb.ne'] at hfix
    linarith
  have hres : ∀ t : ℝ, gap* |t-r| ≤ |traceFunction ⟨p,E⟩ t| := by
    intro t
    rcases le_total r t with h | h
    · have hh := (hsec r t h).1
      rw [hr, sub_zero] at hh
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hh.trans (le_abs_self _)
    · have hh := (hsec t r h).1
      rw [hr, zero_sub] at hh
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      convert hh.trans (neg_le_abs (traceFunction ⟨p,E⟩ t)) using 1
      ring
  refine ⟨r, hr, ?_, hres, ?_⟩
  · intro t ht
    have hh := hres t
    rw [ht, abs_zero] at hh
    have hd : |t-r| = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right hh hgap) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hd)
  · intro p' E' r' hr'
    have hd := hres r'
    rw [abs_sub_comm r' r] at hd
    refine hd.trans ?_
    have hid : traceFunction ⟨p,E⟩ r' =
        (p.b-p'.b)*r'+(p.k-p'.k)+
          (E (p.d+p.c*r')-E (p'.d+p'.c*r'))+
          (E (p'.d+p'.c*r')-E' (p'.d+p'.c*r')) := by
      unfold traceFunction at hr' ⊢
      dsimp only at hr' ⊢
      linarith
    have henergy := hE.dist_le_mul (p.d+p.c*r') (p'.d+p'.c*r')
    rw [Real.dist_eq, Real.dist_eq,
      show p.d+p.c*r'-(p'.d+p'.c*r') = (p.d-p'.d)+(p.c-p'.c)*r' by ring] at henergy
    have he : |E (p.d+p.c*r')-E (p'.d+p'.c*r')| ≤
        (L : ℝ)*(|p.d-p'.d| + |p.c-p'.c| * |r'|) :=
      henergy.trans (mul_le_mul_of_nonneg_left
        (by rw [← abs_mul]; exact abs_add_le _ _) hL)
    rw [hid]
    calc
      _ ≤ |(p.b-p'.b)*r'| + |p.k-p'.k| +
          |E (p.d+p.c*r')-E (p'.d+p'.c*r')| +
          |E (p'.d+p'.c*r')-E' (p'.d+p'.c*r')| := by
        grw [abs_add_le, abs_add_le, abs_add_le]
      _ ≤ _ := by
        rw [abs_mul]
        gcongr

end D5.S3.Quantum.Analysis.NullConeGravity.AffineTraceRoot
