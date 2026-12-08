import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Foundation.FlatRealCompositionGram

open Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram
  (normalized_gram_density_iff productVector)

universe u v w

noncomputable section

set_option linter.checkUnivs false in
private abbrev Params :=
  Σ m : Type u, Σ n : Type v, Σ r : Type w, Σ _ : Fintype m, Σ _ : Fintype n, Fintype r

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v,w}
  State p := Matrix p.2.2.1 (p.1 × p.2.1) ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix (p.1 × p.2.1) (p.1 × p.2.1) ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observed (p : Params.{u,v,w}) (G : signature.{u,v,w}.State p) :
    signature.{u,v,w}.Output () p :=
  letI : Fintype p.1 := p.2.2.2.1
  letI : Fintype p.2.1 := p.2.2.2.2.1
  letI : Fintype p.2.2.1 := p.2.2.2.2.2
  (Fintype.card (p.1 × p.2.1) : ℝ)⁻¹ • (Gᵀ * G)

private def actual : Realization signature.{u,v,w} :=
  realize signature (fun _ p G => observed p G) (fun e => nomatch e)

private def rejected : Realization signature.{u,v,w} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law model := ∀ {m : Type u} {n : Type v} {r : Type w}
    [hm : Fintype m] [hn : Fintype n] [hr : Fintype r] [Nonempty m] [Nonempty n]
    (G : Matrix r (m × n) ℝ),
    let d := (Fintype.card (m × n) : ℝ)
    let B := model.readout () ⟨m, n, r, hm, hn, hr⟩ G
    (B.PosSemidef ∧ B.trace = 1 ∧ B.rank = G.rank ∧
      ∀ (x : m → ℝ) (y : n → ℝ),
        productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
          d⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y))) ↔
    (∀ (x : m → ℝ) (y : n → ℝ),
      (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y))

private abbrev singletonParameters : Params.{u,v,w} :=
  ⟨PUnit.{u+1}, PUnit.{v+1}, PUnit.{w+1}, inferInstance, inferInstance, inferInstance⟩

private def singletonCoefficient : signature.{u,v,w}.State singletonParameters :=
  fun _ _ => 1

private theorem singleton_norm (x : PUnit.{u+1} → ℝ) (y : PUnit.{v+1} → ℝ) :
    let G := singletonCoefficient.{u,v,w}
    (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simp [singletonCoefficient, productVector, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  ring

private theorem rejects_zero : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  have htrace := ((h singletonCoefficient.{u,v,w}).mpr singleton_norm).2.1
  change (0 : Matrix (PUnit.{u+1} × PUnit.{v+1}) (PUnit.{u+1} × PUnit.{v+1}) ℝ).trace = 1 at htrace
  exact zero_ne_one (by simpa only [Matrix.trace_zero] using htrace)

private theorem dependence : ObservationalDependence signature.{u,v,w} actual := by
  intro i
  cases i
  refine ⟨singletonParameters, 0, singletonCoefficient, ?_⟩
  have htrace := ((normalized_gram_density_iff singletonCoefficient.{u,v,w}).mpr singleton_norm).2.1
  change (observed singletonParameters singletonCoefficient).trace = 1 at htrace
  intro h
  have ht := congrArg Matrix.trace h
  change (observed singletonParameters 0).trace =
    (observed singletonParameters singletonCoefficient).trace at ht
  rw [htrace] at ht
  simp [observed] at ht

def source : Registration arena.{u,v,w} (type_of% @normalized_gram_density_iff.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_gram_density_iff.{u,v,w}, rejected, rejects_zero⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejects_zero⟩
    · intro e
      exact nomatch e
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalized_gram_density_iff.{u,v,w}) (Realization signature.{u,v,w}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Foundation.FlatRealCompositionGram.normalized_gram_density_iff.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Foundation.FlatRealCompositionGram.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p G => observed p G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.FlatRealCompositionGram
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Foundation.FlatRealCompositionGram
