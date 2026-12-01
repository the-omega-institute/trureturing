/- GID: D5/S3/Topology/QuantitativeFillings/ThreeShortLoops
   generality: G
   mirror-B: D5/B/S3/Topology/QuantitativeFillings/ThreeShortLoops
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic]
   utility: none
   digest: Three member short loops simulate a lifted nerve triangle at cost at most three R. -/

module

public import D5.S3.Topology.QuantitativeFillings.CountedDeformation
import Lean.Elab.Tactic.Omega

/-! Three intrinsic short-loop contractions simulate a lifted nerve triangle.
The paths are supported in actual covering members and their intersections;
the resulting deformation uses at most three times the local triangle bound. -/

@[expose] public section

namespace D5.S3.Topology.QuantitativeFillings
open BarycentricGraphDistance (Vertex)
open Quiver
set_option autoImplicit false
noncomputable section
local instance threeShortLoopsDecidableEq (V : Type*) : DecidableEq V := Classical.decEq V

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

/-- A bounded contraction of an ambient actual-face loop. -/
def Fills {x : Vertex K} (p : FacePath K x x) (R : ℕ) : Prop :=
  ∃ n, n ≤ R ∧ Deformation p .nil n

/-- Only the loop's actual member edges are tested. Local member contractions
imply this ambient consequence; no intermediate length is constrained. -/
def ShortFillings (Y : PreAbstractSimplicialComplex V) (L R : ℕ) : Prop :=
  ∀ {x : Vertex K} (p : FacePath K x x), Supported Y p → p.length ≤ L → Fills p R

/-- The geometric three-short-loop construction. The six center paths can
span different members; the local hypothesis is applied to three different
loops, each of length at most 2 D1 + 2 D2. -/
theorem three_short_loops
    (Y0 Y1 Y2 : PreAbstractSimplicialComplex V) (D1 D2 R : ℕ)
    (fill0 : ShortFillings (K := K) Y0 (2 * D1 + 2 * D2 + 1) R)
    (fill1 : ShortFillings (K := K) Y1 (2 * D1 + 2 * D2 + 1) R)
    (fill2 : ShortFillings (K := K) Y2 (2 * D1 + 2 * D2 + 1) R)
    {a b c u01 u12 u02 u : Vertex K}
    (a01 : FacePath K a u01) (b01 : FacePath K b u01)
    (b12 : FacePath K b u12) (c12 : FacePath K c u12)
    (a02 : FacePath K a u02) (c02 : FacePath K c u02)
    (q01 : FacePath K u01 u) (q12 : FacePath K u12 u) (q02 : FacePath K u02 u)
    (ha01 : Supported Y0 a01) (hb01 : Supported Y1 b01)
    (hb12 : Supported Y1 b12) (hc12 : Supported Y2 c12)
    (ha02 : Supported Y0 a02) (hc02 : Supported Y2 c02)
    (hq01₀ : Supported Y0 q01) (hq01₁ : Supported Y1 q01)
    (hq12₁ : Supported Y1 q12) (hq12₂ : Supported Y2 q12)
    (hq02₀ : Supported Y0 q02) (hq02₂ : Supported Y2 q02)
    (la01 : a01.length ≤ D1) (lb01 : b01.length ≤ D1)
    (lb12 : b12.length ≤ D1) (lc12 : c12.length ≤ D1)
    (la02 : a02.length ≤ D1) (lc02 : c02.length ≤ D1)
    (lq01 : q01.length ≤ D2) (lq12 : q12.length ≤ D2) (lq02 : q02.length ≤ D2) :
    ∃ n, n ≤ 3 * R ∧ Deformation
      ((a01.comp b01.reverse).comp (b12.comp c12.reverse))
      (a02.comp c02.reverse) n := by
  obtain ⟨n1, hn1, h1⟩ := fill1
    ((b01.reverse.comp b12).comp (q01.comp q12.reverse).reverse)
    ((hb01.reverse.comp hb12).comp (hq01₁.comp hq12₁.reverse).reverse)
    (by simp only [Path.length_comp, length_reverse]; omega)
  obtain ⟨n2, hn2, h2⟩ := fill2
    ((c12.reverse.comp c02).comp (q12.comp q02.reverse).reverse)
    ((hc12.reverse.comp hc02).comp (hq12₂.comp hq02₂.reverse).reverse)
    (by simp only [Path.length_comp, length_reverse]; omega)
  obtain ⟨n0, hn0, h0⟩ := fill0
    (((a01.comp q01).comp q02.reverse).comp a02.reverse)
    (((ha01.comp hq01₀).comp hq02₀.reverse).comp ha02.reverse)
    (by simp only [Path.length_comp, length_reverse]; omega)
  have h1' := h1.replace.context a01 ((c12.reverse.comp c02).comp a02.reverse)
  have h2' := h2.replace.context (a01.comp (q01.comp q12.reverse)) a02.reverse
  have h1'' : Deformation
      ((((a01.comp b01.reverse).comp (b12.comp c12.reverse)).comp
        (a02.comp c02.reverse).reverse))
      (((a01.comp (q01.comp q12.reverse)).comp (c12.reverse.comp c02)).comp
        a02.reverse) n1 := by
    simpa only [Path.reverse_comp, Path.reverse_reverse, Path.comp_assoc] using h1'
  have h2'' : Deformation
      (((a01.comp (q01.comp q12.reverse)).comp (c12.reverse.comp c02)).comp
        a02.reverse)
      (((a01.comp q01).comp (q12.reverse.comp q12)).comp
        (q02.reverse.comp a02.reverse)) n2 := by
    simpa only [Path.comp_assoc] using h2'
  have hfree := (Deformation.cancel_reverse q12).context (a01.comp q01)
    (q02.reverse.comp a02.reverse)
  have hfree' : Deformation
      (((a01.comp q01).comp (q12.reverse.comp q12)).comp
        (q02.reverse.comp a02.reverse))
      (((a01.comp q01).comp q02.reverse).comp a02.reverse) 0 := by
    simpa only [Path.comp_nil, Path.comp_assoc] using hfree
  have h := ((h1''.trans h2'').trans hfree').trans h0
  refine ⟨n1 + n2 + 0 + n0, by omega, ?_⟩
  exact h.replace

#print axioms three_short_loops
end
end D5.S3.Topology.QuantitativeFillings
