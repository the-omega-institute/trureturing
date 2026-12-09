import D5.S3.Quantum.Foundation.RealGramFeatureMap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Quantum.Foundation.RealGramFeatureMap

open _root_.D5.S3.Quantum.Foundation.RealGramFeatureMap (exists_euclidean_of_gram_rank_le)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- The index type and the ambient inner product space have independent universes.
set_option linter.checkUnivs false

noncomputable section

universe u v

private abbrev Params := Σ _M : Type u, ℕ

private abbrev State (p : Params.{u}) := p.1 → EuclideanSpace ℝ (Fin p.2)

private abbrev Output (p : Params.{u}) := p.1 → p.1 → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u} State Output

private def read (p : Params.{u}) (f : State p) : Output p :=
  fun x y => ⟪f x, f y⟫_ℝ

private def actual : Realization signature.{u} :=
  realize signature (fun _ => read) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {M : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (ψ : M → E) (r : ℕ)
      (_hrank : ∀ (n : ℕ) (x : Fin n → M), (Matrix.gram ℝ (ψ ∘ x)).rank ≤ r),
    ∃ φ : M → EuclideanSpace ℝ (Fin r),
      let gramPair := R.readout () ⟨M, r⟩
      ∀ x y : M, gramPair φ x y = ⟪ψ x, ψ y⟫_ℝ

private abbrev Ambient := EuclideanSpace ℝ (ULift.{v} (Fin 1))

private abbrev input_point : ULift.{u} Unit := ⟨()⟩

private def unitVector : Ambient.{v} := EuclideanSpace.single ⟨0⟩ 1

private theorem unit_inner : ⟪unitVector.{v}, unitVector.{v}⟫_ℝ = 1 := by
  simp [unitVector, EuclideanSpace.single]

private theorem rejects_zero : ¬ arena.{u,v}.Law rejected := by
  intro h
  let ψ : ULift.{u} Unit → Ambient.{v} := fun _ => unitVector
  have hrank (n : ℕ) (x : Fin n → ULift.{u} Unit) : (Matrix.gram ℝ (ψ ∘ x)).rank ≤ 1 := by
    have gram_eq : Matrix.gram ℝ (ψ ∘ x) =
        Matrix.vecMulVec (fun _ : Fin n => (1 : ℝ)) (fun _ : Fin n => 1) := by
      ext i j
      change ⟪unitVector.{v}, unitVector.{v}⟫_ℝ = (1 : ℝ) * 1
      rw [unit_inner, mul_one]
    rw [gram_eq]
    exact Matrix.rank_vecMulVec_le _ _
  obtain ⟨_, hRead⟩ := h ψ 1 hrank
  have hbad := hRead input_point input_point
  change (0 : ℝ) = ⟪unitVector.{v}, unitVector.{v}⟫_ℝ at hbad
  rw [unit_inner] at hbad
  exact zero_ne_one hbad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let p : Params.{u} := ⟨ULift.{u} Unit, 1⟩
  let unitImage : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨p, fun _ => 0, fun _ => unitImage, fun h => ?_⟩
  have hbad := congrFun (congrFun h input_point) input_point
  change ⟪(0 : EuclideanSpace ℝ (Fin 1)), 0⟫_ℝ = ⟪unitImage, unitImage⟫_ℝ at hbad
  simp [unitImage, EuclideanSpace.single] at hbad

def source : Registration arena.{u,v} (type_of% @exists_euclidean_of_gram_rank_le.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_euclidean_of_gram_rank_le.{u,v}, rejected, rejects_zero⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u,v}.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_euclidean_of_gram_rank_le.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.RealGramFeatureMap.exists_euclidean_of_gram_rank_le.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.RealGramFeatureMap.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.RealGramFeatureMap
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.Foundation.RealGramFeatureMap
