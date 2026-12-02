import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.FixedCarrierGramRank.Upper

/-! The observed orbit maps and a falsifying intervention for the product criterion. -/

namespace Reg.Support.FixedCarrierGramRank.ProductCriterion

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank

universe g i

noncomputable section

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ G : Type g, Σ _ : Group G, Σ I : Type i, I → G)
    (fun p => p.1) (fun p => p.2.2.1 × ℤ → p.1)

def actual : Realization signature.{g,i} :=
  realize signature (fun _ ⟨_, group, _, f⟩ u p =>
    letI := group
    f p.1 * u ^ p.2) (fun e => nomatch e)

private def constant : Realization signature.{g,i} :=
  realize signature (fun _ ⟨_, group, _, _⟩ _ _ =>
    letI := group
    1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{g,i}
  Law R := ∀ {G : Type g} [group : Group G] {I : Type i} [Nonempty I] (f : I → G) (u : G),
    Function.Injective (R.readout () ⟨G, group, I, f⟩ u) ↔
      ¬ IsOfFinOrder u ∧ ∀ ⦃j k : I⦄, j ≠ k → (f j)⁻¹ * f k ∉ Subgroup.zpowers u

private abbrev TestGroup := ULift.{g} (Multiplicative ℤ)

private abbrev lag : TestGroup.{g} := ⟨Multiplicative.ofAdd 1⟩

private theorem lag_infinite : ¬ IsOfFinOrder lag.{g} := by
  rw [← injective_zpow_iff_not_isOfFinOrder]
  intro n m h
  have hz := congrArg (fun a : TestGroup.{g} => a.down.toAdd) h
  simpa [lag, Int.zsmul_eq_mul] using hz

private theorem constant_fails : ¬ arena.{g,i}.Law constant := by
  intro law
  have h := (law (I := PUnit.{i+1}) (fun _ => 1) lag).mpr
    ⟨lag_infinite, fun {_ _} hne => (hne (Subsingleton.elim _ _)).elim⟩
  have he := h (a₁ := (PUnit.unit, 0)) (a₂ := (PUnit.unit, 1)) rfl
  exact Int.zero_ne_one (congrArg Prod.snd he)

private theorem dependence : ObservationalDependence signature.{g,i} actual := by
  intro _
  refine ⟨⟨TestGroup.{g}, inferInstance, PUnit.{i+1}, fun _ => 1⟩, 1, lag, ?_⟩
  intro h
  have he := congrFun h (PUnit.unit, 1)
  change (1 : TestGroup.{g}) * (1 : TestGroup.{g}) ^ (1 : ℤ) =
    (1 : TestGroup.{g}) * lag ^ (1 : ℤ) at he
  have he' : (1 : TestGroup.{g}) = lag := by simpa using he
  have hz : (0 : ℤ) = 1 := congrArg (fun a : TestGroup.{g} => a.down.toAdd) he'
  exact Int.zero_ne_one hz

def family : Registration arena.{g,i} (type_of% @injective_mul_zpow_iff.{g,i}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@injective_mul_zpow_iff.{g,i}, constant, constant_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ constant_fails
  dependence := dependence

end
end Reg.Support.FixedCarrierGramRank.ProductCriterion
