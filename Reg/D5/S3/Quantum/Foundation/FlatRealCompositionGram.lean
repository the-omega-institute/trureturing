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

namespace Reg.D5.S3.Quantum.Foundation.FlatRealCompositionGram.RankFactor

open Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram
  (exists_rank_gram_of_flat productVector)

universe u v

noncomputable section

set_option linter.checkUnivs false in
private abbrev Params :=
  Σ m : Type u, Σ n : Type v, Σ _ : Fintype m, Fintype n

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v}
  State p := Matrix (p.1 × p.2.1) (p.1 × p.2.1) ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix (p.1 × p.2.1) (p.1 × p.2.1) ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observed (p : Params.{u,v}) (B : signature.{u,v}.State p) :
    signature.{u,v}.Output () p :=
  letI : Fintype p.1 := p.2.2.1
  letI : Fintype p.2.1 := p.2.2.2
  (Fintype.card (p.1 × p.2.1) : ℝ) • B

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ p B => observed p B) (fun e => nomatch e)

private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{u,v}
  Law model := ∀ {m : Type u} {n : Type v} [hm : Fintype m] [hn : Fintype n]
      [Nonempty m] [Nonempty n]
      (B : Matrix (m × n) (m × n) ℝ) (_ : B.PosSemidef)
      (_ : ∀ (x : m → ℝ) (y : n → ℝ),
        productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
          (Fintype.card (m × n) : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y))),
    ∃ H : Matrix (Fin B.rank) (m × n) ℝ,
      model.readout () ⟨m, n, hm, hn⟩ B = Hᵀ * H ∧ H.rank = B.rank ∧
      ∀ (x : m → ℝ) (y : n → ℝ),
        (H *ᵥ productVector x y) ⬝ᵥ (H *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y)

private abbrev singletonParameters : Params.{u,v} :=
  ⟨PUnit.{u+1}, PUnit.{v+1}, inferInstance, inferInstance⟩

private theorem singleton_flat (x : PUnit.{u+1} → ℝ) (y : PUnit.{v+1} → ℝ) :
    let B : signature.{u,v}.State singletonParameters := 1
    productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
      (Fintype.card (PUnit.{u+1} × PUnit.{v+1}) : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  simp [productVector, dotProduct, Fintype.sum_prod_type]
  ring

private theorem rejects_zero : ¬ arena.{u,v}.Law rejected := by
  intro h
  let B : signature.{u,v}.State singletonParameters := 1
  obtain ⟨H, hH, _, hnorm⟩ := h B Matrix.PosSemidef.one singleton_flat
  change 0 = Hᵀ * H at hH
  let x : PUnit.{u+1} → ℝ := fun _ => 1
  let y : PUnit.{v+1} → ℝ := fun _ => 1
  let p := productVector x y
  have hzero := congrArg (fun M => p ⬝ᵥ (M *ᵥ p)) hH
  rw [Matrix.zero_mulVec, dotProduct_zero, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec] at hzero
  have hnonzero := hnorm x y
  change (H *ᵥ p) ⬝ᵥ (H *ᵥ p) = _ at hnonzero
  rw [← hzero] at hnonzero
  simp [x, y, dotProduct] at hnonzero

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro i
  cases i
  refine ⟨singletonParameters, 0, 1, ?_⟩
  intro h
  let a : PUnit.{u+1} × PUnit.{v+1} := (PUnit.unit, PUnit.unit)
  have he := congrArg (fun M => M a a) h
  change observed singletonParameters 0 a a = observed singletonParameters 1 a a at he
  simp only [observed, Fintype.card_prod, Fintype.card_punit, Nat.cast_one,
    one_mul, one_smul] at he
  change (0 : Matrix (PUnit.{u+1} × PUnit.{v+1}) (PUnit.{u+1} × PUnit.{v+1}) ℝ) a a =
    (1 : Matrix (PUnit.{u+1} × PUnit.{v+1}) (PUnit.{u+1} × PUnit.{v+1}) ℝ) a a at he
  exact zero_ne_one (by simpa only [Matrix.zero_apply, Matrix.one_apply_eq] using he)

def source : Registration arena.{u,v} (type_of% @exists_rank_gram_of_flat.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_rank_gram_of_flat.{u,v}, rejected, rejects_zero⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejects_zero⟩
    · intro e
      exact nomatch e
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_rank_gram_of_flat.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Foundation.FlatRealCompositionGram.exists_rank_gram_of_flat.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Foundation.FlatRealCompositionGram.RankFactor.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p B => observed p B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.FlatRealCompositionGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Foundation.FlatRealCompositionGram.RankFactor

namespace Reg.D5.S3.Quantum.Foundation.FlatRealCompositionGram.Compression

open Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (exists_rank_gram)

universe u v

noncomputable section

set_option linter.checkUnivs false in
private abbrev Params := Σ _ : Type u, Σ ρ : Type v, Fintype ρ

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v}
  State p := Matrix p.2.1 p.1 ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix p.1 p.1 ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observed (p : Params.{u,v}) (G : signature.{u,v}.State p) :
    signature.{u,v}.Output () p :=
  letI : Fintype p.2.1 := p.2.2
  Gᵀ * G

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ p G => observed p G) (fun e => nomatch e)

private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ _ _ => -1) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{u,v}
  Law model := ∀ {ι : Type u} {ρ : Type v} [Fintype ι] [hρ : Fintype ρ] (G : Matrix ρ ι ℝ),
    ∃ H : Matrix (Fin G.rank) ι ℝ, Hᵀ * H = model.readout () ⟨ι, ρ, hρ⟩ G

private abbrev singletonParameters : Params.{u,v} :=
  ⟨PUnit.{u+1}, PUnit.{v+1}, inferInstance⟩

private def singletonCoefficient : signature.{u,v}.State singletonParameters :=
  fun _ _ => 1

private theorem rejects_negative : ¬ arena.{u,v}.Law rejected := by
  intro h
  obtain ⟨H, hH⟩ := h singletonCoefficient.{u,v}
  have hpos : (Hᵀ * H).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self H
  have hnonneg := hpos.diag_nonneg (i := PUnit.unit)
  rw [hH] at hnonneg
  change (0 : ℝ) ≤ -1 at hnonneg
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) hnonneg

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro i
  cases i
  refine ⟨singletonParameters, 0, singletonCoefficient, ?_⟩
  intro h
  have he := congrArg (fun M => M PUnit.unit PUnit.unit) h
  change (observed singletonParameters 0) PUnit.unit PUnit.unit =
    (observed singletonParameters singletonCoefficient) PUnit.unit PUnit.unit at he
  have hz : (observed singletonParameters.{u,v} 0) PUnit.unit PUnit.unit = 0 := by
    simp [observed]
  have ho : (observed singletonParameters singletonCoefficient.{u,v}) PUnit.unit PUnit.unit = 1 := by
    simp [observed, singletonCoefficient, Matrix.mul_apply]
  rw [hz, ho] at he
  exact zero_ne_one he

def source : Registration arena.{u,v} (type_of% @exists_rank_gram.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_rank_gram.{u,v}, rejected, rejects_negative⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejects_negative⟩
    · intro e
      exact nomatch e
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_rank_gram.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.FlatRealCompositionGram.exists_rank_gram.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.FlatRealCompositionGram.Compression.source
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
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Foundation.FlatRealCompositionGram.Compression
