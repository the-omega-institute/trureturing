/- GID: D5/S3/HilbertOperators/DenseMovingInputConvergence
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/DenseMovingInputConvergence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniformly bounded operators converge strongly from moving graph inputs on a dense set. -/

module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Group.Continuity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology

namespace D5.S3.HilbertOperators.DenseMovingInputConvergence

universe u

/-- A bounded-operator convergence problem on normed spaces. -/
public structure Problem where
  K : Type u
  E : Type u
  F : Type u
  I : Type u
  [field : NontriviallyNormedField K]
  [domain : NormedAddCommGroup E]
  [codomain : NormedAddCommGroup F]
  [domainSpace : NormedSpace K E]
  [codomainSpace : NormedSpace K F]
  l : Filter I
  R : I → E →L[K] F
  T : E →L[K] F
  S : Set E

/-- Pointwise convergence of the operator family at a given input. -/
@[expose] public def readout (p : Problem.{u}) (g : p.E) : Prop :=
  letI := p.field
  letI := p.domain
  letI := p.codomain
  letI := p.domainSpace
  letI := p.codomainSpace
  Tendsto (fun i => p.R i g) p.l (𝓝 (p.T g))

/-- A uniformly bounded family converges strongly once it approximates the target graph
on a dense set of inputs, allowing the approximating input to move along the filter. -/
public theorem tendsto_of_dense_moving_inputs :
    let observe : (p : Problem.{u}) → p.E → Prop := readout
    ∀ p : Problem.{u},
      letI := p.field
      letI := p.domain
      letI := p.codomain
      letI := p.domainSpace
      letI := p.codomainSpace
      (∃ C : ℝ, ∀ i, ‖p.R i‖ ≤ C) → Dense p.S →
      (∀ g ∈ p.S, ∃ v : p.I → p.E,
        Tendsto v p.l (𝓝 g) ∧ Tendsto (fun i => p.R i (v i)) p.l (𝓝 (p.T g))) →
      ∀ g, observe p g := by
  intro observe p
  let _ := p.field
  let _ := p.domain
  let _ := p.codomain
  let _ := p.domainSpace
  let _ := p.codomainSpace
  intro hbound hd hgraph
  change ∀ g, Tendsto (fun i => p.R i g) p.l (𝓝 (p.T g))
  have hequi : Equicontinuous (fun i x => p.R i x) :=
    ((NormedSpace.equicontinuous_TFAE p.R).out 6 2).mp hbound
  have hclosed : IsClosed {g : p.E | Tendsto (fun i => p.R i g) p.l (𝓝 (p.T g))} :=
    hequi.isClosed_setOfPred_tendsto p.T.continuous
  have hon : ∀ g ∈ p.S, Tendsto (fun i => p.R i g) p.l (𝓝 (p.T g)) := by
    intro g hg
    obtain ⟨v, hv, hvR⟩ := hgraph g hg
    obtain ⟨C, hC⟩ := hbound
    have hz : Tendsto (fun i => p.R i (g - v i)) p.l (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      have hsmall : Tendsto (fun i => ‖g - v i‖) p.l (𝓝 0) := by
        have hconst : Tendsto (fun _ : p.I => g) p.l (𝓝 g) := tendsto_const_nhds
        simpa using (hconst.sub hv).norm
      apply squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
        (by simpa using hsmall.const_mul C)
      exact (p.R i).le_of_opNorm_le (hC i) _
    have hlim := hz.add hvR
    simpa only [map_sub, sub_add_cancel, zero_add] using hlim
  exact fun g => hclosed.closure_subset_iff.mpr hon (hd g)

end D5.S3.HilbertOperators.DenseMovingInputConvergence
