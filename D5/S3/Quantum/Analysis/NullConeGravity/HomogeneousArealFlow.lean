/- GID: D5/S3/Quantum/Analysis/NullConeGravity/HomogeneousArealFlow
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/HomogeneousArealFlow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact positive-radius homogeneous areal Hamiltonian solution and backward endpoint. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Omega original.

The homogeneous material areal Hamiltonian in scale-factor time has a
conserved logarithmic coordinate and affine positive-radius evolution.
The exact nonlinear equations in the original canonical variables are
solved on the maximal interval of positivity.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Quantum.Analysis.NullConeGravity.HomogeneousArealFlow

/-- Initial area scale, radius and shape, and positive Hamiltonian constants. -/
structure InitialData where
  area₀ : ℝ
  radius₀ : ℝ
  shape₀ : ℝ
  coefficient : ℝ
  reference : ℝ

/-- Conserved logarithmic coordinate. -/
noncomputable def logarithmicCoordinate (a R u : ℝ) : ℝ :=
  u-Real.log R+Real.log a

/-- The constant radius slope in scale-factor time. -/
noncomputable def speed (d : InitialData) : ℝ :=
  d.coefficient*Real.exp (logarithmicCoordinate d.area₀ d.radius₀ d.shape₀)

/-- Affine radius. -/
noncomputable def radius (d : InitialData) (a : ℝ) : ℝ :=
  d.radius₀+speed d*(a-d.area₀)

/-- Shape on the positive branch of the radius. -/
noncomputable def shape (d : InitialData) (a : ℝ) : ℝ :=
  logarithmicCoordinate d.area₀ d.radius₀ d.shape₀+Real.log (radius d a)-Real.log a

/-- The radius-zero endpoint in the scale-factor variable. -/
noncomputable def threshold (d : InitialData) : ℝ :=
  d.area₀-d.radius₀/speed d

private theorem exp_coordinate (a R u : ℝ) (ha : 0 < a) (hR : 0 < R) :
    Real.exp (logarithmicCoordinate a R u) = a*Real.exp u/R := by
  unfold logarithmicCoordinate
  rw [Real.exp_add,Real.exp_sub,Real.exp_log ha,Real.exp_log hR]
  ring

private theorem coordinate_derivative (R u : ℝ → ℝ) (a K : ℝ) (ha : 0<a) (hR : 0<R a)
    (hR' : HasDerivAt R K a) (hu' : HasDerivAt u (K/R a-1/a) a) :
    HasDerivAt (fun t => logarithmicCoordinate t (R t) (u t)) 0 a := by
  have hlogR := (Real.hasDerivAt_log hR.ne').comp a hR'
  have hloga := Real.hasDerivAt_log ha.ne'
  unfold logarithmicCoordinate
  convert (hu'.sub hlogR).add hloga using 1
  · rfl
  · field_simp [hR.ne',ha.ne']
    ring

/-- Nonlinear canonical equations, conserved coordinate, positive branch and its uniqueness. -/
theorem homogeneous_areal_flow (d : InitialData) :
    let observe := radius d
    0 < d.area₀ → 0 < d.radius₀ → 0 < d.reference → 0 < d.coefficient →
      let q := fun a => Real.log (observe a/d.reference)
      let P := fun a => observe a*shape d a
      0 < speed d ∧
      observe d.area₀=d.radius₀ ∧ shape d d.area₀=d.shape₀ ∧
      (∀ a, 0<observe a ↔ threshold d<a) ∧
      (∀ a, 0<a → threshold d<a →
        d.reference*Real.exp (q a)=observe a ∧ P a/observe a=shape d a ∧
        logarithmicCoordinate a (observe a) (shape d a) =
          logarithmicCoordinate d.area₀ d.radius₀ d.shape₀ ∧
        HasDerivAt observe (d.coefficient*a*Real.exp (shape d a)/observe a) a ∧
        HasDerivAt (shape d)
          (d.coefficient*a*Real.exp (shape d a)/(observe a)^2-1/a) a ∧
        HasDerivAt q (d.coefficient*a*Real.exp (shape d a)/(observe a)^2) a ∧
        HasDerivAt P (-(observe a)/a+
          d.coefficient*a*Real.exp (shape d a)*(1+shape d a)/observe a) a) ∧
      (∀ (I : Set ℝ) (q₁ P₁ : ℝ → ℝ),
        IsOpen I → IsPreconnected I → d.area₀∈I →
        (∀ a∈I, 0<a) →
        let R₁ := fun a => d.reference*Real.exp (q₁ a)
        let u₁ := fun a => P₁ a/R₁ a
        R₁ d.area₀=d.radius₀ → u₁ d.area₀=d.shape₀ →
        (∀ a∈I, HasDerivAt q₁ (d.coefficient*a*Real.exp (u₁ a)/(R₁ a)^2) a ∧
          HasDerivAt P₁ (-(R₁ a)/a+
            d.coefficient*a*Real.exp (u₁ a)*(1+u₁ a)/R₁ a) a) →
        ∀ a∈I, logarithmicCoordinate a (R₁ a) (u₁ a) =
          logarithmicCoordinate d.area₀ d.radius₀ d.shape₀ ∧
          R₁ a=observe a ∧ u₁ a=shape d a ∧ threshold d<a) ∧
      observe (threshold d)=0 ∧ ContinuousAt observe (threshold d) ∧
      (∀ extend : ℝ → ℝ, ContinuousAt extend (threshold d) →
        Set.EqOn extend observe (Set.Ioi (threshold d)) →
        extend (threshold d)=0) := by
  dsimp only
  intro ha₀ hR₀ href hC
  let K := speed d
  let Y := logarithmicCoordinate d.area₀ d.radius₀ d.shape₀
  have hK : 0<K := mul_pos hC (Real.exp_pos _)
  have hrad₀ : radius d d.area₀=d.radius₀ := by simp [radius]
  have hshape₀ : shape d d.area₀=d.shape₀ := by
    unfold shape logarithmicCoordinate
    rw [hrad₀]
    ring
  have hdomain : ∀ a, 0<radius d a ↔ threshold d<a := by
    intro a
    unfold radius threshold
    change 0<d.radius₀+K*(a-d.area₀) ↔ d.area₀-d.radius₀/K<a
    have he : d.radius₀+K*(a-d.area₀) = K*(a-(d.area₀-d.radius₀/K)) := by
      field_simp [hK.ne']
      ring
    rw [he,mul_pos_iff_of_pos_left hK,sub_pos]
  have hrad : ∀ a, HasDerivAt (radius d) K a := by
    intro a
    unfold radius
    convert (((hasDerivAt_id a).sub_const d.area₀).const_mul K).const_add d.radius₀ using 1
    · rfl
    · ring
  refine ⟨hK,hrad₀,hshape₀,hdomain,?_,?_,?_,?_,?_⟩
  · intro a ha hth
    have hR := (hdomain a).2 hth
    have hcoord : logarithmicCoordinate a (radius d a) (shape d a)=Y := by
      simp only [shape,logarithmicCoordinate,Y]
      ring
    have hforce : d.coefficient*a*Real.exp (shape d a)/radius d a=K := by
      rw [show d.coefficient*a*Real.exp (shape d a)/radius d a =
        d.coefficient*(a*Real.exp (shape d a)/radius d a) by ring,
        ← exp_coordinate a (radius d a) (shape d a) ha hR, hcoord]
      rfl
    have hshape : HasDerivAt (shape d) (K/radius d a-1/a) a := by
      have hlogR := (Real.hasDerivAt_log hR.ne').comp a (hrad a)
      unfold shape
      convert (hlogR.const_add Y).sub (Real.hasDerivAt_log ha.ne') using 1
      · rfl
      · field_simp [hR.ne',ha.ne']
    have hq : HasDerivAt (fun t => Real.log (radius d t/d.reference)) (K/radius d a) a := by
      have hscaled := (hrad a).div_const d.reference
      have hlog := (Real.hasDerivAt_log (div_ne_zero hR.ne' href.ne')).comp a hscaled
      convert hlog using 1
      · rfl
      · field_simp [hR.ne',href.ne']
    have hP : HasDerivAt (fun t => radius d t*shape d t)
        (-(radius d a)/a+K*(1+shape d a)) a := by
      convert (hrad a).mul hshape using 1
      field_simp [hR.ne',ha.ne']
      ring
    have hdiv : d.coefficient*a*Real.exp (shape d a)/(radius d a)^2=K/radius d a := by
      rw [pow_two,← div_div,hforce]
    have hPforce : d.coefficient*a*Real.exp (shape d a)*(1+shape d a)/radius d a =
        K*(1+shape d a) := by rw [← hforce]; ring
    refine ⟨?_,?_,hcoord,?_,?_,?_,?_⟩
    · rw [Real.exp_log (div_pos hR href)]
      field_simp [href.ne']
    · field_simp [hR.ne']
    · rw [hforce]
      exact hrad a
    · rw [hdiv]
      exact hshape
    · rw [hdiv]
      exact hq
    · rw [hPforce]
      exact hP
  · intro I q₁ P₁ hI hconn h₀ haI
    let R₁ := fun a => d.reference*Real.exp (q₁ a)
    let u₁ := fun a => P₁ a/R₁ a
    intro hRinit huinit hEq
    change R₁ d.area₀=d.radius₀ at hRinit
    change u₁ d.area₀=d.shape₀ at huinit
    have hRpos : ∀ a, 0<R₁ a := fun _ => mul_pos href (Real.exp_pos _)
    let force := fun a => d.coefficient*a*Real.exp (u₁ a)/R₁ a
    have hRu : ∀ a∈I, HasDerivAt R₁ (force a) a ∧
        HasDerivAt u₁ (force a/R₁ a-1/a) a := by
      intro a ha
      have hp := hEq a ha
      change HasDerivAt q₁ (d.coefficient*a*Real.exp (u₁ a)/(R₁ a)^2) a ∧
        HasDerivAt P₁ (-(R₁ a)/a+d.coefficient*a*Real.exp (u₁ a)*(1+u₁ a)/R₁ a) a at hp
      have hR' : HasDerivAt R₁ (force a) a := by
        convert (hp.1.exp.const_mul d.reference) using 1
        dsimp only [force]
        have hrdef : d.reference*Real.exp (q₁ a)=R₁ a := rfl
        rw [← mul_assoc,hrdef]
        field_simp [(hRpos a).ne']
      refine ⟨hR',?_⟩
      have hu' := hp.2.div hR' (hRpos a).ne'
      convert hu' using 1
      dsimp only [force]
      have huval : P₁ a=u₁ a*R₁ a := by dsimp [u₁]; field_simp [(hRpos a).ne']
      rw [huval]
      field_simp [(hRpos a).ne',(haI a ha).ne']
      ring
    let y := fun a => logarithmicCoordinate a (R₁ a) (u₁ a)
    have hyderiv : ∀ a∈I, HasDerivAt y 0 a := by
      intro a ha
      exact coordinate_derivative R₁ u₁ a (force a) (haI a ha) (hRpos a)
        (hRu a ha).1 (hRu a ha).2
    have hyinit : y d.area₀=Y := by
      dsimp [y,Y]
      rw [hRinit,huinit]
    have hyconst : ∀ a∈I, y a=Y := by
      intro a ha
      rw [← hyinit]
      exact hI.is_const_of_deriv_eq_zero hconn (fun x hx => (hyderiv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hyderiv x hx).deriv) ha h₀
    have hForce : ∀ a∈I, force a=K := by
      intro a ha
      unfold force
      rw [show d.coefficient*a*Real.exp (u₁ a)/R₁ a =
        d.coefficient*(a*Real.exp (u₁ a)/R₁ a) by ring,
        ← exp_coordinate a (R₁ a) (u₁ a) (haI a ha) (hRpos a)]
      change d.coefficient*Real.exp (y a)=K
      rw [hyconst a ha]
      rfl
    have hReq : Set.EqOn R₁ (radius d) I := by
      apply hI.eqOn_of_deriv_eq hconn
      · intro a ha
        exact (hRu a ha).1.differentiableAt.differentiableWithinAt
      · intro a ha
        exact (hrad a).differentiableAt.differentiableWithinAt
      · intro a ha
        rw [(hRu a ha).1.deriv,(hrad a).deriv,hForce a ha]
      · exact h₀
      · rw [hRinit,hrad₀]
    intro a ha
    have hRa : R₁ a=radius d a := hReq ha
    have hUa : u₁ a=shape d a := by
      have h := hyconst a ha
      unfold y logarithmicCoordinate at h
      unfold shape
      rw [← hRa]
      change u₁ a=Y+Real.log (R₁ a)-Real.log a
      linarith
    exact ⟨hyconst a ha,hRa,hUa,(hdomain a).1 (hRa ▸ hRpos a)⟩
  · unfold radius threshold
    change d.radius₀+K*(d.area₀-d.radius₀/K-d.area₀)=0
    field_simp [hK.ne']
    ring
  · exact (hrad _).continuousAt
  · intro extend he heq
    have ha := (hrad (threshold d)).continuousAt.continuousWithinAt (s := Set.Ioi (threshold d))
    have hExt := he.continuousWithinAt (s := Set.Ioi (threshold d))
    have hEqEvent : extend =ᶠ[𝓝[>] (threshold d)] radius d :=
      eventually_nhdsWithin_of_forall fun x hx => heq hx
    have hsame : extend (threshold d)=radius d (threshold d) :=
      tendsto_nhds_unique hExt (ha.congr' hEqEvent.symm)
    rw [hsame]
    unfold radius threshold
    change d.radius₀+K*(d.area₀-d.radius₀/K-d.area₀)=0
    field_simp [hK.ne']
    ring

end D5.S3.Quantum.Analysis.NullConeGravity.HomogeneousArealFlow
