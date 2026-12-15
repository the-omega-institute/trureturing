import D5.S3.Combinatorics.Graph.SpecialPartition.BonatoReduction
import D5.S3.Combinatorics.Graph.TriangleFactors.Basic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Combinatorics.Graph.SpecialPartition.BonatoReduction

open LeanInformationAudit Finset
open scoped Classical
open _root_.D5.S3.Combinatorics.Graph.SpecialPartition
open _root_.D5.S3.Combinatorics.Graph.SpecialPartition.Bonato.Reduction
open _root_.D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u

private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Type u) SimpleGraph SimpleGraph

private def edgeless : Realization signature.{u} :=
  realize signature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev Three := ULift.{u} (Fin 3)

private theorem three_card : Fintype.card Three.{u} = 3 * 1 := by simp

private theorem complete_factor : HasTriangleFactor (⊤ : SimpleGraph Three.{u}) := by
  classical
  refine ⟨{univ}, ?_, ?_⟩
  · intro T hT
    rw [mem_singleton.mp hT, SimpleGraph.isNClique_iff]
    simp [SimpleGraph.IsClique]
  · intro v
    exact ⟨univ, ⟨mem_singleton_self _, mem_univ _⟩, fun T hT => mem_singleton.mp hT.1⟩

private theorem edgeless_no_factor : ¬ HasTriangleFactor (⊥ : SimpleGraph Three.{u}) := by
  rintro ⟨F, hF, hcover⟩
  obtain ⟨T, hT, _⟩ := hcover (ULift.up 0)
  have h := (SimpleGraph.isNClique_bot_iff.mp (hF T hT.1)).1
  omega

private theorem dependence :
    ObservationalDependence signature.{u}
      (realize signature (fun _ _ X => X) (fun e => nomatch e)) := by
  intro _
  refine ⟨Three, ⊤, ⊥, ?_⟩
  intro h
  change (⊤ : SimpleGraph Three.{u}) = ⊥ at h
  exact edgeless_no_factor (h ▸ complete_factor)

namespace distanceOne

def arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (X : SimpleGraph V)
    {k m : ℕ} (_hk : 3 ≤ k) (_hm : Fintype.card V = 3 * m),
    HasTriangleFactor (R.readout () V X) ↔ IsSpecial (base X k m) k 1

private theorem edgeless_fails : ¬ arena.{u}.Law edgeless := by
  intro h
  let X : SimpleGraph Three.{u} := ⊤
  have positive := (triangle_iff_special_one X (k := 3) (by decide) three_card).mp complete_factor
  exact edgeless_no_factor ((h X (k := 3) (by decide) three_card).mpr positive)

def family : Registration arena.{u} (type_of% (@triangle_iff_special_one.{u})) where
  actual := realize signature (fun _ _ X => X) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@triangle_iff_special_one.{u}, edgeless, edgeless_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law _ _ edgeless_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, u, 0, 0}
      (@triangle_iff_special_one.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.SpecialPartition.Bonato.Reduction.triangle_iff_special_one.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpecialPartition.BonatoReduction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end distanceOne

namespace subdivided

def arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (X : SimpleGraph V)
    {k d m : ℕ} (_hk : 3 ≤ k) (_hd : 2 ≤ d)
    (_hupper : d ≤ 2 * k - 3) (_hm : Fintype.card V = 3 * m),
    HasTriangleFactor (R.readout () V X) ↔ IsSpecial (graph X k d m) k d

private theorem edgeless_fails : ¬ arena.{u}.Law edgeless := by
  intro h
  let X : SimpleGraph Three.{u} := ⊤
  have positive := (triangle_iff_special X (k := 3) (d := 2) (by decide) (by decide) (by decide) three_card).mp complete_factor
  exact edgeless_no_factor ((h X (k := 3) (d := 2) (by decide) (by decide) (by decide) three_card).mpr positive)

def family : Registration arena.{u} (type_of% (@triangle_iff_special.{u})) where
  actual := realize signature (fun _ _ X => X) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@triangle_iff_special.{u}, edgeless, edgeless_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law _ _ edgeless_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, u, 0, 0}
      (@triangle_iff_special.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.SpecialPartition.Bonato.Reduction.triangle_iff_special.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpecialPartition.BonatoReduction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end subdivided

end
end Reg.D5.S3.Combinatorics.Graph.SpecialPartition.BonatoReduction
