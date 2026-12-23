import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.CharacterSums.TraceEvaluationCode
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.ZMod.Basic

/-! Source-bound observations for trace evaluation codes. -/

set_option autoImplicit false

namespace Reg.D5.S3.CharacterSums.TraceEvaluationCode

open LeanInformationAudit
open _root_.D5.S3.CharacterSums.TraceEvaluationCode
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Polynomial

universe u v

private abbrev SampleK := ULift.{u} (ZMod 2)
private abbrev SampleF := ULift.{v} (ZMod 2)

private def sampleIso : SampleK.{u} ≃+* SampleF.{v} :=
  ULift.ringEquiv.trans ULift.ringEquiv.symm

private local instance sampleAlgebra : Algebra SampleK.{u} SampleF.{v} :=
  sampleIso.toRingHom.toAlgebra

private theorem sample_card : Fintype.card SampleF.{v} = 2 := by
  rw [Fintype.card_ulift, ZMod.card]

private theorem orbit_zero {K : Type u} {F : Type v} [Field K] [Fintype K] [Field F] [Fintype F]
    [Algebra K F] : orbitLabels K F 0 = {0} := by
  classical
  have hm : 0 < Module.finrank K F := Module.finrank_pos
  ext j
  simp only [orbitLabels, zero_add, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨e, i⟩, ⟨he, _⟩, rfl⟩
    have : e = 0 := by omega
    simp [this, reduceLabel]
  · rintro rfl
    exact ⟨(0, 0), ⟨Nat.zero_lt_one, hm⟩, by simp [reduceLabel]⟩

private theorem sample_last : last SampleF.{v} = 1 := by
  rw [last, sample_card]

private theorem sample_interpolate :
    interpolate (algebraMap SampleK.{u} SampleF.{v} ∘ sampleIso.symm) = Polynomial.X := by
  classical
  symm
  unfold interpolate
  apply @Lagrange.eq_interpolate_of_eval_eq SampleF.{v} _ SampleF.{v}
    (Classical.decEq _) Finset.univ id _ _ (fun _ _ _ _ heq => heq)
  · change Polynomial.X.degree < (Fintype.card SampleF.{v} : WithBot ℕ)
    rw [sample_card, Polynomial.degree_X]
    decide
  · intro x _
    rw [Polynomial.eval_X, Function.comp_apply]
    exact sampleIso.apply_symm_apply x

namespace OrbitCard

set_option linter.checkUnivs false in
private abbrev Params := Σ K : Type u, Σ F : Type v, Σ _ : Field K,
    Σ _ : Fintype K, Σ _ : Field F, Σ _ : Fintype F, Algebra K F

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    letI := p.2.2.2.2.2.1
    letI := p.2.2.2.2.2.2
    (orbitLabels p.1 p.2.1 x).card) (fun e => nomatch e)

private noncomputable def intervention : Realization signature.{u,v} :=
  realize signature
    (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u,v}
  Law V := ∀ {K : Type u} {F : Type v} [Field K] [Fintype K]
      [Field F] [Fintype F] [Algebra K F],
    V.readout ()
      ⟨K, F, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance⟩ (last F) = Fintype.card F

private theorem intervention_fails : ¬ arena.{u,v}.Law intervention := by
  intro h
  exact (show 0 ≠ Fintype.card SampleF.{v} by rw [sample_card]; decide)
    (h (K := SampleK.{u}) (F := SampleF.{v}))

noncomputable def evidence :
    Registration arena.{u,v}
      (type_of% @orbitLabels_last_card.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orbitLabels_last_card.{u,v},
    intervention, intervention_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨intervention, ?_, rfl, intervention_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨SampleK.{u}, SampleF.{v}, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩, 0, last SampleF.{v}, ?_⟩
    change (orbitLabels SampleK.{u} SampleF.{v} 0).card ≠
      (orbitLabels SampleK.{u} SampleF.{v} (last SampleF.{v})).card
    rw [orbit_zero, orbitLabels_last_card, sample_card, Finset.card_singleton]
    decide

open scoped Classical in
noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orbitLabels_last_card.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.TraceEvaluationCode.orbitLabels_last_card
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.TraceEvaluationCode.OrbitCard.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    letI := p.2.2.2.2.2.1
    letI := p.2.2.2.2.2.2
    (orbitLabels p.1 p.2.1 x).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.TraceEvaluationCode
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"],
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrbitCard

namespace TraceRank

set_option linter.checkUnivs false in
private abbrev Params := Σ K : Type u, Σ F : Type v, Σ _ : Field K,
    Σ _ : Fintype K, Σ _ : Field F, Σ _ : Fintype F, Algebra K F

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    letI := p.2.2.2.2.2.1
    letI := p.2.2.2.2.2.2
    Module.finrank p.1 (traceCode p.1 p.2.1 x)) (fun e => nomatch e)

private noncomputable def intervention : Realization signature.{u,v} :=
  realize signature
    (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u,v}
  Law V := ∀ {K : Type u} {F : Type v} [Field K] [Fintype K]
      [Field F] [Fintype F] [Algebra K F] (r : ℕ),
    V.readout ()
      ⟨K, F, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance⟩ r = (orbitLabels K F r).card

private theorem intervention_fails : ¬ arena.{u,v}.Law intervention := by
  intro h
  have heq := h (K := SampleK.{u}) (F := SampleF.{v}) (last SampleF.{v})
  exact (show 0 ≠ Fintype.card SampleF.{v} by rw [sample_card]; decide)
    (heq.trans (orbitLabels_last_card (K := SampleK.{u})))

noncomputable def evidence :
    Registration arena.{u,v}
      (type_of% @finrank_traceCode.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finrank_traceCode.{u,v},
    intervention, intervention_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨intervention, ?_, rfl, intervention_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨SampleK.{u}, SampleF.{v}, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩, 0, last SampleF.{v}, ?_⟩
    change Module.finrank SampleK.{u} (traceCode SampleK.{u} SampleF.{v} 0) ≠
      Module.finrank SampleK.{u} (traceCode SampleK.{u} SampleF.{v} (last SampleF.{v}))
    rw [finrank_traceCode, finrank_traceCode, orbit_zero, orbitLabels_last_card, sample_card,
      Finset.card_singleton]
    decide

open scoped Classical in
noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finrank_traceCode.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.TraceEvaluationCode.finrank_traceCode
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.TraceEvaluationCode.TraceRank.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    letI := p.2.2.2.2.2.1
    letI := p.2.2.2.2.2.2
    Module.finrank p.1 (traceCode p.1 p.2.1 x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.TraceEvaluationCode
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"],
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TraceRank

namespace LastDual

-- Observe the word in the zero test. At the sample field pair the intervention
-- sends every word to zero, so the law incorrectly admits the constant-one word.

set_option linter.checkUnivs false in
private abbrev Params := Σ _ : Type u, Type v

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v}
  State p := p.2 → p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2 → p.1
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

private noncomputable def intervention : Realization signature.{u,v} :=
  realize signature
    (fun _ p x => by
      classical
      exact if h : p = ⟨SampleK.{u}, SampleF.{v}⟩ then
        h.symm ▸ (0 : SampleF.{v} → SampleK.{u}) else x) (fun e => nomatch e)

set_option linter.checkUnivs false in
open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u,v}
  Law V := ∀ {K : Type u} {F : Type v} [Field K] [Fintype K]
      [Field F] [Fintype F] [Algebra K F] (u : F → K),
    IsTraceDual (last F) u ↔ V.readout () ⟨K, F⟩ u = 0

private theorem intervention_fails : ¬ arena.{u,v}.Law intervention := by
  intro h
  have heq : intervention.readout () ⟨SampleK.{u}, SampleF.{v}⟩ 1 = 0 := by
    classical
    simp [intervention, realize]
  have hdual := (h (1 : SampleF.{v} → SampleK.{u})).mpr heq
  exact one_ne_zero ((isTraceDual_last _).mp hdual)

noncomputable def evidence :
    Registration arena.{u,v}
      (type_of% @isTraceDual_last.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isTraceDual_last.{u,v},
    intervention, intervention_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨intervention, ?_, rfl, intervention_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    exact ⟨⟨SampleK.{u}, SampleF.{v}⟩, 0, 1, zero_ne_one⟩

open scoped Classical in
noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isTraceDual_last.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.TraceEvaluationCode.isTraceDual_last
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.TraceEvaluationCode.LastDual.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.TraceEvaluationCode
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "arg"],
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LastDual

namespace DualSupport

set_option linter.checkUnivs false in
private abbrev Params := Σ K : Type u, Σ F : Type v, Σ _ : Field K,
    Σ _ : Field F, Σ _ : Fintype F, Σ _ : Algebra K F, Σ _ : ℕ, F → K

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    letI := p.2.2.2.2.2.1
    (interpolate (algebraMap p.1 p.2.1 ∘ p.2.2.2.2.2.2.2)).coeff x) (fun e => nomatch e)

private noncomputable def intervention : Realization signature.{u,v} :=
  realize signature
    (fun _ p _ => @One.one p.2.1 (letI := p.2.2.2.1; inferInstance)) (fun e => nomatch e)

set_option linter.checkUnivs false in
open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u,v}
  Law V := ∀ {K : Type u} {F : Type v} [Field K] [Fintype K]
      [Field F] [Fintype F] [Algebra K F] (r : ℕ) (_hr : r < last F) (w : F → K),
    IsTraceDual r w ↔
      ∀ j ∉ dualOrbitLabels K F r, V.readout ()
        ⟨K, F, inferInstance, inferInstance, inferInstance, inferInstance,
        r, w⟩ j = 0

private theorem intervention_fails : ¬ arena.{u,v}.Law intervention := by
  intro h
  have hzero : IsTraceDual 0 (0 : SampleF.{v} → SampleK.{u}) := by
    simp [IsTraceDual]
  have hall := (h 0 (by rw [sample_last]; decide) (0 : SampleF.{v} → SampleK.{u})).mp hzero
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (dualOrbitLabels SampleK.{u} SampleF.{v} 0)
  exact one_ne_zero (hall j hj)

noncomputable def evidence :
    Registration arena.{u,v}
      (type_of% @isTraceDual_iff_orbit_support.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isTraceDual_iff_orbit_support.{u,v},
    intervention, intervention_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨intervention, ?_, rfl, intervention_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨SampleK.{u}, SampleF.{v}, inferInstance, inferInstance, inferInstance,
      inferInstance, 0, sampleIso.symm⟩, 0, 1, ?_⟩
    change (interpolate (algebraMap SampleK.{u} SampleF.{v} ∘ sampleIso.symm)).coeff 0 ≠
      (interpolate (algebraMap SampleK.{u} SampleF.{v} ∘ sampleIso.symm)).coeff 1
    rw [sample_interpolate]
    simp

open scoped Classical in
noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isTraceDual_iff_orbit_support.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.TraceEvaluationCode.isTraceDual_iff_orbit_support
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.TraceEvaluationCode.DualSupport.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    letI := p.2.2.2.2.2.1
    (interpolate (algebraMap p.1 p.2.1 ∘ p.2.2.2.2.2.2.2)).coeff x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.TraceEvaluationCode
    definition := none
    coordinates := #[0, 1, 7, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body", "body", "fn", "arg"],
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DualSupport

namespace TraceFiber

set_option linter.checkUnivs false in
private abbrev Params := Σ K : Type u, Σ F : Type v, Σ _ : Field K,
    Σ _ : Field F, Σ _ : Algebra K F, ℕ

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v}
  State p := p.2.1 → p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    Nat.card {P : Polynomial.degreeLT p.2.1 (p.2.2.2.2.2 + 1) //
      traceEval p.1 p.2.1 p.2.2.2.2.2 P = x}) (fun e => nomatch e)

private noncomputable def intervention : Realization signature.{u,v} :=
  realize signature
    (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u,v}
  Law V := ∀ {K : Type u} {F : Type v} [Field K] [Fintype K]
      [Field F] [Fintype F] [Algebra K F] (r : ℕ) (w : F → K) (_hw : w ∈ traceCode K F r),
    V.readout () ⟨K, F, inferInstance, inferInstance, inferInstance, r⟩ w =
      Fintype.card K ^ (Module.finrank K F * (r + 1) - (orbitLabels K F r).card)

private abbrev sample : Params.{u,v} :=
  ⟨SampleK.{u}, SampleF.{v}, inferInstance, inferInstance, inferInstance, 0⟩

private theorem zero_fiber_pos : 0 < actual.readout () sample.{u,v} 0 := by
  have hzero : (0 : SampleF.{v} → SampleK.{u}) ∈ traceCode SampleK.{u} SampleF.{v} 0 :=
    Submodule.zero_mem _
  change 0 < Nat.card {P : Polynomial.degreeLT SampleF.{v} (0 + 1) //
    traceEval SampleK.{u} SampleF.{v} 0 P = 0}
  rw [card_traceEval_fiber 0 _ hzero]
  exact pow_pos Fintype.card_pos _

-- The readout is defined on every target word. This target has an empty fiber
-- at cutoff zero, while the zero word lies in the image at the same cutoff.
private theorem nonconstant_fiber_empty : actual.readout () sample.{u,v} sampleIso.symm = 0 := by
  change Nat.card {P : Polynomial.degreeLT SampleF.{v} (0 + 1) //
    traceEval SampleK.{u} SampleF.{v} 0 P = sampleIso.symm} = 0
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨P, hP⟩
  have hdeg : P.val.degree ≤ (↑(0 : ℕ) : WithBot ℕ) := by
    simpa only [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE] using P.prop
  have hc := Polynomial.eq_C_of_degree_le_zero hdeg
  have heq : sampleIso.symm (0 : SampleF.{v}) = sampleIso.symm 1 := by
    rw [← hP]
    change Algebra.trace SampleK.{u} SampleF.{v} (P.val.eval 0) =
      Algebra.trace SampleK.{u} SampleF.{v} (P.val.eval 1)
    rw [hc, Polynomial.eval_C, Polynomial.eval_C]
  exact zero_ne_one (sampleIso.symm.injective heq)

private theorem intervention_fails : ¬ arena.{u,v}.Law intervention := by
  intro h
  have hzero : (0 : SampleF.{v} → SampleK.{u}) ∈ traceCode SampleK.{u} SampleF.{v} 0 :=
    Submodule.zero_mem _
  exact (pow_pos (Fintype.card_pos (α := SampleK.{u})) _).ne' (h 0 0 hzero).symm

noncomputable def evidence :
    Registration arena.{u,v}
      (type_of% @card_traceEval_fiber.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_traceEval_fiber.{u,v},
    intervention, intervention_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨intervention, ?_, rfl, intervention_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    exact ⟨sample, 0, sampleIso.symm, fun heq =>
      (ne_of_gt zero_fiber_pos) (heq.trans nonconstant_fiber_empty)⟩

open scoped Classical in
noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_traceEval_fiber.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.TraceEvaluationCode.card_traceEval_fiber
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.TraceEvaluationCode.TraceFiber.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    Nat.card {P : Polynomial.degreeLT p.2.1 (p.2.2.2.2.2 + 1) //
      traceEval p.1 p.2.1 p.2.2.2.2.2 P = x}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.TraceEvaluationCode
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg"],
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TraceFiber

namespace TraceSupport

set_option linter.checkUnivs false in
private abbrev Params := Σ K : Type u, Σ F : Type v, Σ _ : Field K,
    Σ _ : Field F, Σ _ : Fintype F, Σ _ : Algebra K F, Σ _ : F → K, ℕ

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    letI := p.2.2.2.2.2.1
    (interpolate (algebraMap p.1 p.2.1 ∘ p.2.2.2.2.2.2.1)).coeff x) (fun e => nomatch e)

private noncomputable def intervention : Realization signature.{u,v} :=
  realize signature
    (fun _ p _ => @One.one p.2.1 (letI := p.2.2.2.1; inferInstance)) (fun e => nomatch e)

set_option linter.checkUnivs false in
open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u,v}
  Law V := ∀ {K : Type u} {F : Type v} [Field K] [Fintype K]
      [Field F] [Fintype F] [Algebra K F] [FiniteDimensional K F] [Algebra.IsSeparable K F]
      (w : F → K) (r : ℕ),
    w ∈ traceCode K F r ↔
      ∀ j ∉ orbitLabels K F r, V.readout ()
        ⟨K, F, inferInstance, inferInstance, inferInstance, inferInstance,
        w, r⟩ j = 0

private theorem intervention_fails : ¬ arena.{u,v}.Law intervention := by
  intro h
  have hzero : (0 : SampleF.{v} → SampleK.{u}) ∈ traceCode SampleK.{u} SampleF.{v} 0 :=
    Submodule.zero_mem _
  have hall := (h (0 : SampleF.{v} → SampleK.{u}) 0).mp hzero
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (orbitLabels SampleK.{u} SampleF.{v} 0)
  exact one_ne_zero (hall j hj)

noncomputable def evidence :
    Registration arena.{u,v}
      (type_of% @mem_traceCode_iff_orbit_support.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_traceCode_iff_orbit_support.{u,v},
    intervention, intervention_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨intervention, ?_, rfl, intervention_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨SampleK.{u}, SampleF.{v}, inferInstance, inferInstance, inferInstance,
      inferInstance, sampleIso.symm, 0⟩, 0, 1, ?_⟩
    change (interpolate (algebraMap SampleK.{u} SampleF.{v} ∘ sampleIso.symm)).coeff 0 ≠
      (interpolate (algebraMap SampleK.{u} SampleF.{v} ∘ sampleIso.symm)).coeff 1
    rw [sample_interpolate]
    simp

open scoped Classical in
noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_traceCode_iff_orbit_support.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.TraceEvaluationCode.mem_traceCode_iff_orbit_support
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.TraceEvaluationCode.TraceSupport.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    letI := p.2.2.2.2.2.1
    (interpolate (algebraMap p.1 p.2.1 ∘ p.2.2.2.2.2.2.1)).coeff x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.TraceEvaluationCode
    definition := none
    coordinates := #[0, 1, 9, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body", "body", "fn", "arg"],
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TraceSupport

end Reg.D5.S3.CharacterSums.TraceEvaluationCode
