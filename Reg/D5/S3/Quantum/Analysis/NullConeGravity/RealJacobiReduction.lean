import D5.S3.Quantum.Analysis.NullConeGravity.RealJacobiReduction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source-equivalent registration for the second Jacobi solution. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.RealJacobiReduction

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.RealJacobiReduction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set Filter
open scoped Topology

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature JacobiData
    (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ d t => secondSolution d t) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ d : JacobiData,
      let observe := R.readout () d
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
          (∀ a b : ℝ, Tendsto (fun t => a*d.radius t+b*observe t) l (𝓝 (a*a_c))))

private abbrev sample : JacobiData := ⟨fun _ => 1, fun _ => 0, fun _ => 0, id⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbase : ∀ t∈(Set.univ : Set ℝ), HasDerivAt sample.radius (sample.radiusDerivative t) t ∧
      HasDerivAt sample.radiusDerivative (sample.curvature t*sample.radius t) t ∧
      HasDerivAt sample.primitive (((sample.radius t)⁻¹)^2) t := by
    intro t ht
    refine ⟨?_,?_,?_⟩
    · simpa [sample] using hasDerivAt_const t (1:ℝ)
    · simpa [sample] using hasDerivAt_const t (0:ℝ)
    · simpa [sample] using hasDerivAt_id t
  have hb := (h sample Set.univ 0 isOpen_univ isPreconnected_univ
      (Set.mem_univ 0) (by intro t ht; norm_num [sample]) hbase).1 0 (Set.mem_univ 0)
  have hd := hb.1
  change HasDerivAt (fun _ : ℝ => (0:ℝ)) (secondDerivative sample 0) 0 at hd
  have hbad := hd.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  norm_num [sample,secondDerivative] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨sample, 0,1,?_⟩
  change secondSolution sample 0 ≠ secondSolution sample 1
  norm_num [sample,secondSolution]

def source : Registration arena (type_of% @real_jacobi_reduction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨real_jacobi_reduction, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_jacobi_reduction) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.RealJacobiReduction.real_jacobi_reduction.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.RealJacobiReduction.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d t => secondSolution d t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.RealJacobiReduction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.RealJacobiReduction
