/- GID: D5/S3/HilbertOperators/DissipativeObservable
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/DissipativeObservable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bounded time-dependent observable has an exact dissipative Schrödinger derivative. -/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.HilbertOperators.DissipativeObservable

universe u

/-- A bounded dissipative Schrödinger problem and a differentiable observable. -/
public structure Problem where
  E : Type u
  [normed : NormedAddCommGroup E]
  [innerSpace : InnerProductSpace ℂ E]
  H : E →L[ℂ] E
  D : E →L[ℂ] E
  M : ℝ → E →L[ℂ] E
  Mdot : ℝ → E →L[ℂ] E
  state : ℝ → E

/-- The commutator, dissipative terms and explicit observable derivative. -/
@[expose] public def readout (p : Problem.{u}) (t : ℝ) : ℂ :=
  letI := p.normed
  letI := p.innerSpace
  let v := p.state t
  inner ℂ v (p.Mdot t v) +
    Complex.I * (inner ℂ v (p.H (p.M t v)) - inner ℂ v (p.M t (p.H v))) +
    inner ℂ v (p.D (p.M t v)) + inner ℂ v (p.M t (p.D v))

/-- Exact derivative of a bounded complex-linear observable for a real-time
Schrödinger trajectory with a symmetric dissipative term. -/
public theorem observable_derivative :
    let observe : Problem.{u} → ℝ → ℂ := readout
    ∀ (p : Problem.{u}) (t : ℝ),
      letI := p.normed
      letI := p.innerSpace
      p.H.toLinearMap.IsSymmetric →
      p.D.toLinearMap.IsSymmetric →
      HasDerivAt p.state ((-Complex.I) • p.H (p.state t) + p.D (p.state t)) t →
      HasDerivAt (fun r => (p.M r).restrictScalars ℝ)
        ((p.Mdot t).restrictScalars ℝ) t →
      HasDerivAt (fun r => inner ℂ (p.state r) (p.M r (p.state r)))
        (observe p t) t := by
  intro observe p t
  let _ := p.normed
  let _ := p.innerSpace
  intro hH hD hu hM
  have hMu := hM.clm_apply hu
  have hMu' : HasDerivAt (fun r => p.M r (p.state r))
      (p.Mdot t (p.state t) + p.M t ((-Complex.I) • p.H (p.state t) + p.D (p.state t))) t := by
    simpa only [ContinuousLinearMap.coe_restrictScalars'] using hMu
  have h := hu.inner ℂ hMu'
  convert h using 1
  change readout p t = _
  simp only [readout,
    map_add, map_smul, inner_add_right, inner_add_left,
    inner_smul_right, inner_smul_left, map_neg, Complex.conj_I]
  rw [hH.apply_clm, hD.apply_clm]
  ring

end D5.S3.HilbertOperators.DissipativeObservable
