/- GID: D5/S3/Quantum/Analysis/NullConeGravity/RealJacobiReduction
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/RealJacobiReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Real Jacobi reduction of order, normalized Wronskian and complete coefficient representation. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

A positive known Jacobi solution and an antiderivative of its inverse
square produce a normalized second solution. The Wronskian proves the
unique constant-coefficient representation on any connected positive
interval, and gives an endpoint readout when both basis limits exist.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Quantum.Analysis.NullConeGravity.RealJacobiReduction

/-- Known positive solution, derivative, curvature coefficient and antiderivative. -/
structure JacobiData where
  radius : ℝ → ℝ
  radiusDerivative : ℝ → ℝ
  curvature : ℝ → ℝ
  primitive : ℝ → ℝ

/-- The second Jacobi solution produced by reduction of order. -/
def secondSolution (d : JacobiData) (t : ℝ) : ℝ :=
  d.radius t*d.primitive t

/-- The derivative of the second Jacobi solution on the positive-radius interval. -/
noncomputable def secondDerivative (d : JacobiData) (t : ℝ) : ℝ :=
  d.radiusDerivative t*d.primitive t+(d.radius t)⁻¹

/-- Normalized basis, unique constant coordinates and endpoint readouts. -/
theorem real_jacobi_reduction (d : JacobiData) :
    let observe := secondSolution d
    ∀ (I : Set ℝ) (t₀ : ℝ),
      IsOpen I → IsPreconnected I → t₀∈I →
      (∀ t∈I, 0<d.radius t) →
      (∀ t∈I, HasDerivAt d.radius (d.radiusDerivative t) t ∧
        HasDerivAt d.radiusDerivative (d.curvature t*d.radius t) t ∧
        HasDerivAt d.primitive (((d.radius t)⁻¹)^2) t) →
      (∀ t∈I, HasDerivAt observe (secondDerivative d t) t ∧
        HasDerivAt (secondDerivative d) (d.curvature t*observe t) t ∧
        d.radius t*secondDerivative d t-d.radiusDerivative t*observe t=1) ∧
      (∀ j j' : ℝ → ℝ,
        (∀ t∈I, HasDerivAt j (j' t) t ∧
          HasDerivAt j' (d.curvature t*j t) t) →
        let β := d.radius t₀*j' t₀-d.radiusDerivative t₀*j t₀
        let α := j t₀/d.radius t₀-β*d.primitive t₀
        Set.EqOn j (fun t => α*d.radius t+β*observe t) I ∧
        (∀ a b : ℝ, Set.EqOn j (fun t => a*d.radius t+b*observe t) I →
          a=α ∧ b=β)) ∧
      (∀ (l : Filter ℝ) (a_c : ℝ),
        Tendsto d.radius l (𝓝 a_c) → Tendsto d.primitive l (𝓝 0) →
        Tendsto observe l (𝓝 0) ∧
        (∀ a b : ℝ, Tendsto (fun t => a*d.radius t+b*observe t) l (𝓝 (a*a_c)))) := by
  dsimp only
  intro I t₀ hI hconn ht₀ hpos hbase
  let a := d.radius
  let da := d.radiusDerivative
  let K := d.curvature
  let F := d.primitive
  have hb : ∀ t∈I, HasDerivAt (secondSolution d) (secondDerivative d t) t ∧
      HasDerivAt (secondDerivative d) (K t*secondSolution d t) t ∧
      a t*secondDerivative d t-da t*secondSolution d t=1 := by
    intro t ht
    obtain ⟨ha,hda,hF⟩ := hbase t ht
    have ha0 := (hpos t ht).ne'
    refine ⟨?_,?_,?_⟩
    · unfold secondSolution secondDerivative
      convert ha.mul hF using 1
      field_simp [ha0]
    · have hInv := ha.inv ha0
      unfold secondDerivative secondSolution
      convert (hda.mul hF).add hInv using 1
      field_simp [ha0]
      ring
    · unfold secondDerivative secondSolution
      change a t*(da t*F t+(a t)⁻¹)-da t*(a t*F t)=1
      field_simp [show a t≠0 from ha0]
      ring
  refine ⟨hb,?_,?_⟩
  · intro j j' hj
    let W := fun t => a t*j' t-da t*j t
    let β := W t₀
    let B := fun t => j t/a t-β*F t
    let α := B t₀
    have hWderiv : ∀ t∈I, HasDerivAt W 0 t := by
      intro t ht
      obtain ⟨ha,hda,hF⟩ := hbase t ht
      obtain ⟨hdj,hdj'⟩ := hj t ht
      convert (ha.mul hdj').sub (hda.mul hdj) using 1
      ring
    have hW : ∀ t∈I, W t=β := by
      intro t ht
      exact hI.is_const_of_deriv_eq_zero hconn
        (fun x hx => (hWderiv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hWderiv x hx).deriv) ht ht₀
    have hBderiv : ∀ t∈I, HasDerivAt B 0 t := by
      intro t ht
      obtain ⟨ha,hda,hF⟩ := hbase t ht
      obtain ⟨hdj,hdj'⟩ := hj t ht
      have ha0 := (hpos t ht).ne'
      have h := (hdj.div ha ha0).sub (hF.const_mul β)
      convert h using 1
      change 0 = (j' t*a t-j t*da t)/(a t)^2-β*((a t)⁻¹)^2
      have hwt := hW t ht
      unfold W at hwt
      field_simp [show a t≠0 from ha0]
      linarith
    have hB : ∀ t∈I, B t=α := by
      intro t ht
      exact hI.is_const_of_deriv_eq_zero hconn
        (fun x hx => (hBderiv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hBderiv x hx).deriv) ht ht₀
    change EqOn j (fun t => α*a t+β*secondSolution d t) I ∧ _
    constructor
    · intro t ht
      have hh := hB t ht
      unfold B at hh
      have hd : j t/a t = α+β*F t := by linarith
      have h := (div_eq_iff (hpos t ht).ne').mp hd
      unfold secondSolution
      change j t=α*a t+β*(a t*F t)
      linarith
    · intro c₁ c₂ hc
      obtain ⟨ha,_,_⟩ := hbase t₀ ht₀
      have hcomb : HasDerivAt (fun t => c₁*a t+c₂*secondSolution d t)
          (c₁*da t₀+c₂*secondDerivative d t₀) t₀ :=
        (ha.const_mul c₁).add (((hb t₀ ht₀).1).const_mul c₂)
      have hevent : j =ᶠ[𝓝 t₀] (fun t => c₁*a t+c₂*secondSolution d t) := by
        filter_upwards [hI.mem_nhds ht₀] with t ht
        exact hc ht
      have hde := (hcomb.congr_of_eventuallyEq hevent).unique (hj t₀ ht₀).1
      have hvalue := hc ht₀
      change j t₀=c₁*a t₀+c₂*secondSolution d t₀ at hvalue
      have hβ : c₂=β := by
        unfold β W
        rw [← hde,hvalue]
        have hw := (hb t₀ ht₀).2.2
        linear_combination -c₂*hw
      have hα : c₁=α := by
        unfold α B
        rw [hvalue,← hβ]
        unfold secondSolution
        change c₁=(c₁*a t₀+c₂*(a t₀*F t₀))/a t₀-c₂*F t₀
        field_simp [show a t₀≠0 from (hpos t₀ ht₀).ne']
        ring
      exact ⟨hα,hβ⟩
  · intro l a_c ha hF
    have hsecond : Tendsto (secondSolution d) l (𝓝 0) := by
      change Tendsto (fun t => d.radius t*d.primitive t) l (𝓝 0)
      simpa using ha.mul hF
    refine ⟨hsecond,?_⟩
    intro c₁ c₂
    simpa using (tendsto_const_nhds.mul ha).add (tendsto_const_nhds.mul hsecond)

end D5.S3.Quantum.Analysis.NullConeGravity.RealJacobiReduction
