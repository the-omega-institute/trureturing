import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.CharacterSums.CompleteWeightEnumerator

/-! The symbol multiplicity changes when the observed symbol changes. -/

set_option autoImplicit false

namespace Reg.D5.S3.CharacterSums.CompleteWeightEnumerator

open LeanInformationAudit
open _root_.D5.S3.CharacterSums.CompleteWeightEnumerator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u v

set_option linter.checkUnivs false in
private abbrev Params := Σ ι : Type u, Σ A : Type v, Σ _ : Fintype ι, ι → A

private abbrev signature : Signature where
  Params := Params.{u,v}
  State p := p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p a => @wordComposition p.1 p.2.1 p.2.2.1 p.2.2.2 a)
    (fun e => nomatch e)

private def erased : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u,v}
  Law V := ∀ {ι : Type u} {A : Type v} [Fintype ι] (w : ι → A) (a : A),
    V.readout () ⟨ι, A, inferInstance, w⟩ a =
      (Finset.univ.filter fun i => w i = a).card

private abbrev sample : Params.{u,v} :=
  ⟨ULift.{u} Unit, ULift.{v} Bool, inferInstance, fun _ => ⟨true⟩⟩

private theorem sample_true : actual.readout () sample.{u,v} ⟨true⟩ = 1 := by
  rw [show actual.readout () sample.{u,v} ⟨true⟩ =
    wordComposition (fun _ : ULift.{u} Unit => (⟨true⟩ : ULift.{v} Bool)) ⟨true⟩ from rfl]
  rw [wordComposition_apply]
  simp

private theorem sample_false : actual.readout () sample.{u,v} ⟨false⟩ = 0 := by
  rw [show actual.readout () sample.{u,v} ⟨false⟩ =
    wordComposition (fun _ : ULift.{u} Unit => (⟨true⟩ : ULift.{v} Bool)) ⟨false⟩ from rfl]
  rw [wordComposition_apply]
  simp

private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro h
  have h := h sample.{u,v}.2.2.2 ⟨true⟩
  have hactual := wordComposition_apply sample.{u,v}.2.2.2 ⟨true⟩
  exact Nat.zero_ne_one (h.trans (hactual.symm.trans sample_true.{u,v}))

noncomputable def compositionEvidence :
    Registration arena.{u,v} (type_of% @wordComposition_apply.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@wordComposition_apply, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨sample, ⟨true⟩, ⟨false⟩, ?_⟩
    rw [sample_true, sample_false]
    exact Nat.one_ne_zero

noncomputable def compositionAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wordComposition_apply.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := .str `D5.S3.CharacterSums.CompleteWeightEnumerator.wordComposition_apply
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.CompleteWeightEnumerator.compositionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨compositionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p a => @wordComposition p.1 p.2.1 p.2.2.1 p.2.2.2 a)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.CompleteWeightEnumerator
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"],
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe z

open scoped Matrix

namespace Pairing

set_option linter.checkUnivs false in
private abbrev Params := Σ ι : Type u, Σ A : Type v, Σ _ : Fintype ι, Σ _ : Field A,
    Σ _ : Submodule A (ι → A), ι → A

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v}
  State p := p.1 → p.2.1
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
    p.2.2.2.2.2 ⬝ᵥ x) (fun e => nomatch e)

private noncomputable def intervention : Realization signature.{u,v} :=
  realize signature
    (fun _ p _ => @One.one p.2.1 (letI := p.2.2.2.1; inferInstance)) (fun e => nomatch e)

set_option linter.checkUnivs false in
open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u,v}
  Law V := ∀ {ι : Type u} {A : Type v} [Fintype ι] [Field A]
      (C : Submodule A (ι → A)) (w : ι → A),
    w ∈ dotProductDual C ↔ ∀ a ∈ C,
      V.readout () ⟨ι, A, inferInstance, inferInstance, C, a⟩ w = 0

private abbrev sample : Params.{u,v} :=
  ⟨ULift.{u} Unit, ULift.{v} ℚ, inferInstance, inferInstance, ⊤, 1⟩

private theorem intervention_fails : ¬ arena.{u,v}.Law intervention := by
  intro h
  have hpair := (h (⊤ : Submodule (ULift.{v} ℚ) (ULift.{u} Unit → ULift.{v} ℚ)) 0).mp
    (by simp only [mem_dotProductDual, dotProduct_zero, implies_true])
  exact one_ne_zero (hpair 0 (Submodule.zero_mem _))

noncomputable def evidence :
    Registration arena.{u,v}
      (type_of% @mem_dotProductDual.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_dotProductDual.{u,v},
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
    refine ⟨sample, 0, 1, ?_⟩
    change (1 : ULift.{u} Unit → ULift.{v} ℚ) ⬝ᵥ 0 ≠
      (1 : ULift.{u} Unit → ULift.{v} ℚ) ⬝ᵥ 1
    simp [dotProduct]

open scoped Classical in
noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_dotProductDual.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.CompleteWeightEnumerator.mem_dotProductDual
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.CompleteWeightEnumerator.Pairing.evidence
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
    p.2.2.2.2.2 ⬝ᵥ x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.CompleteWeightEnumerator
    definition := none
    coordinates := #[0, 1, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "arg", "body", "body", "fn", "arg"],
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pairing

private abbrev SampleIndex := ULift.{u} Unit
private abbrev SampleAlphabet := ULift.{v} (ZMod 2)
private abbrev SampleTarget := ULift.{z} ℚ

private noncomputable local instance sampleIndexDecEq : DecidableEq SampleIndex.{u} :=
  Classical.decEq _

private noncomputable local instance sampleAlphabetDecEq : DecidableEq SampleAlphabet.{v} :=
  Classical.decEq _

private local instance sampleCharZero : CharZero SampleTarget.{z} where
  cast_injective a b h := Nat.cast_injective (congrArg ULift.down h : (a : ℚ) = (b : ℚ))

private theorem sampleRoot : (-1 : SampleTarget.{z}) ^ 2 = 1 := by simp

private def sampleChar : AddChar SampleAlphabet.{v} SampleTarget.{z} :=
  (AddChar.zmodChar 2 sampleRoot.{z}).compAddMonoidHom
    (ULift.ringEquiv : SampleAlphabet.{v} ≃+* ZMod 2).toAddMonoidHom

private theorem sampleChar_ne_one : sampleChar.{v,z} ≠ 1 := by
  intro h
  have heq := DFunLike.congr_fun h (1 : SampleAlphabet.{v})
  have hval : sampleChar.{v,z} (1 : SampleAlphabet.{v}) = -1 := by
    change AddChar.zmodChar 2 sampleRoot.{z} ((1 : SampleAlphabet.{v}).down) = _
    change AddChar.zmodChar 2 sampleRoot.{z} ((1 : ℕ) : ZMod 2) = _
    rw [AddChar.zmodChar_apply', pow_one]
  rw [AddChar.one_apply, hval] at heq
  have hdown : (-1 : ℚ) = 1 := congrArg ULift.down heq
  norm_num at hdown

private abbrev sampleCode : Submodule SampleAlphabet.{v}
    (SampleIndex.{u} → SampleAlphabet.{v}) := ⊥

private noncomputable def zeroComposition : SampleAlphabet.{v} →₀ ℕ :=
  wordComposition (0 : SampleIndex.{u} → SampleAlphabet.{v})

private theorem zeroComposition_ne_zero : zeroComposition.{u,v} ≠ 0 := by
  intro h
  have heq := congrArg (fun d : SampleAlphabet.{v} →₀ ℕ => d 0) h
  change wordComposition (0 : SampleIndex.{u} → SampleAlphabet.{v}) 0 = 0 at heq
  rw [wordComposition_apply] at heq
  simp at heq

private theorem sampleCode_coe_zero (w : sampleCode.{u, v}) :
    (w : SampleIndex.{u} → SampleAlphabet.{v}) = 0 :=
  (Submodule.mem_bot _).mp w.property

private theorem eval_sampleCode :
    MvPolynomial.eval (fun _ : SampleAlphabet.{v} => (1 : SampleTarget.{z}))
      (completeWeightEnumerator sampleCode.{u,v}) = 1 := by
  classical
  let : Subsingleton sampleCode.{u,v} := Submodule.subsingleton_iff_eq_bot.mpr rfl
  simp [completeWeightEnumerator, MvPolynomial.eval_monomial]

private theorem sampleTransform_ne_zero :
    dualWeightEnumeratorTransform sampleCode.{u,v} sampleChar.{v,z} ≠ 0 := by
  classical
  intro h
  have hval := congrArg
    (MvPolynomial.eval (fun _ : SampleAlphabet.{v} => (1 : SampleTarget.{z}))) h
  rw [dualWeightEnumeratorTransform_eq _ _ sampleChar_ne_one,
    map_mul, MvPolynomial.eval_C, eval_sampleCode, mul_one, map_zero] at hval
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hval

open scoped Classical in
private theorem sampleCoeff_true :
    (dualWeightEnumeratorTransform sampleCode.{u,v} sampleChar.{v,z}).coeff
      zeroComposition.{u,v} / (Fintype.card (dotProductDual sampleCode.{u,v}) : SampleTarget.{z}) =
        1 := by
  classical
  rw [coeff_dualWeightEnumeratorTransform_div_card _ _ sampleChar_ne_one,
    Finset.filter_true_of_mem (fun w _ => by rw [sampleCode_coe_zero]; rfl)]
  let : Subsingleton sampleCode.{u,v} := Submodule.subsingleton_iff_eq_bot.mpr rfl
  simp

open scoped Classical in
private theorem sampleCoeff_false :
    (dualWeightEnumeratorTransform sampleCode.{u,v} sampleChar.{v,z}).coeff 0 /
      (Fintype.card (dotProductDual sampleCode.{u,v}) : SampleTarget.{z}) = 0 := by
  classical
  rw [coeff_dualWeightEnumeratorTransform_div_card _ _ sampleChar_ne_one,
    Finset.filter_false_of_mem (fun w _ => by
      rw [sampleCode_coe_zero]
      exact zeroComposition_ne_zero)]
  simp

namespace Coefficient

set_option linter.checkUnivs false in
private abbrev Params := Σ ι : Type u, Σ A : Type v, Σ K : Type z,
    Σ _ : Fintype ι, Σ _ : Field A, Σ _ : Fintype A, Σ _ : Field K,
    Σ _ : Submodule A (ι → A), AddChar A K

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v,z}
  State p := p.2.1 →₀ ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
private noncomputable def observe : ∀ p : Params, signature.State p → signature.Output () p
  | ⟨ι, A, K, fι, fA, finA, fK, C, ψ⟩, x =>
    letI : Fintype ι := fι
    letI : Field A := fA
    letI : Fintype A := finA
    letI : Field K := fK
    (dualWeightEnumeratorTransform C ψ).coeff x / (Fintype.card (dotProductDual C) : K)

private noncomputable def actual : Realization signature.{u,v,z} :=
  realize signature (fun _ => observe) (fun e => nomatch e)

private noncomputable def erase : ∀ p : Params, signature.State p → signature.Output () p
  | ⟨_, _, K, _, _, _, fK, _, _⟩, _ =>
    letI : Field K := fK
    0

private noncomputable def intervention : Realization signature.{u,v,z} :=
  realize signature (fun _ => erase) (fun e => nomatch e)

set_option linter.checkUnivs false in
open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u,v,z}
  Law V := ∀ {ι : Type u} {A : Type v} {K : Type z} [Fintype ι] [Field A]
      [Fintype A] [Field K] [CharZero K] (C : Submodule A (ι → A))
      (ψ : AddChar A K) (_hψ : ψ ≠ 1) (d : A →₀ ℕ),
    V.readout ()
      ⟨ι, A, K, inferInstance, inferInstance, inferInstance, inferInstance, C, ψ⟩ d =
      ((Finset.univ.filter fun w : C => wordComposition (w : ι → A) = d).card : K)

private theorem intervention_fails : ¬ arena.{u,v,z}.Law intervention := by
  intro h
  have hz := h sampleCode.{u,v} sampleChar.{v,z} sampleChar_ne_one zeroComposition.{u,v}
  have ha := coeff_dualWeightEnumeratorTransform_div_card sampleCode.{u,v}
    _ sampleChar_ne_one zeroComposition
  exact zero_ne_one (hz.trans (ha.symm.trans sampleCoeff_true))

noncomputable def evidence :
    Registration arena.{u,v,z}
      (type_of% @coeff_dualWeightEnumeratorTransform_div_card.{u,v,z}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coeff_dualWeightEnumeratorTransform_div_card.{u,v,z},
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
    refine ⟨⟨SampleIndex.{u}, SampleAlphabet.{v}, SampleTarget.{z},
      inferInstance, inferInstance, inferInstance, inferInstance,
      sampleCode.{u,v}, sampleChar.{v,z}⟩,
      zeroComposition, 0, ?_⟩
    exact fun heq => one_ne_zero (sampleCoeff_true.symm.trans (heq.trans sampleCoeff_false))

open scoped Classical in
noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coeff_dualWeightEnumeratorTransform_div_card.{u,v,z})
    (Realization signature.{u,v,z}) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.CompleteWeightEnumerator.coeff_dualWeightEnumeratorTransform_div_card
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.CompleteWeightEnumerator.Coefficient.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.CompleteWeightEnumerator
    definition := none
    coordinates := #[0, 1, 2, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg"],
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coefficient

namespace Transform

set_option linter.checkUnivs false in
private abbrev Params := Σ ι : Type u, Σ A : Type v, Σ _ : Type z,
    Σ _ : Fintype ι, Σ _ : Field A, Fintype A

set_option linter.checkUnivs false in
private abbrev signature : Signature where
  Params := Params.{u,v,z}
  State p := letI := p.2.2.2.2.1; Submodule p.2.1 (p.1 → p.2.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
private noncomputable def observe : ∀ p : Params, signature.State p → ℕ
  | ⟨ι, A, _, fι, fA, finA⟩, C =>
    letI : Fintype ι := fι
    letI : Field A := fA
    letI : Fintype A := finA
    Fintype.card (dotProductDual C)

private noncomputable def actual : Realization signature.{u,v,z} :=
  realize signature (fun _ => observe) (fun e => nomatch e)

private def intervention : Realization signature.{u,v,z} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u,v,z}
  Law V := ∀ {ι : Type u} {A : Type v} {K : Type z} [Fintype ι] [Field A]
      [Fintype A] [Field K] (C : Submodule A (ι → A)) (ψ : AddChar A K) (_hψ : ψ ≠ 1),
    dualWeightEnumeratorTransform C ψ =
      MvPolynomial.C (V.readout ()
        ⟨ι, A, K, inferInstance, inferInstance, inferInstance⟩ C : K) *
          completeWeightEnumerator C

private theorem intervention_fails : ¬ arena.{u,v,z}.Law intervention := by
  intro h
  have hz := h sampleCode.{u,v} sampleChar.{v,z} sampleChar_ne_one
  change dualWeightEnumeratorTransform sampleCode sampleChar =
    MvPolynomial.C (↑(0 : ℕ) : SampleTarget.{z}) * completeWeightEnumerator sampleCode at hz
  exact sampleTransform_ne_zero (by simpa using hz)

open scoped Classical in
private theorem dual_sizes_differ :
    Fintype.card (dotProductDual sampleCode.{u,v}) ≠
      Fintype.card (dotProductDual (⊤ : Submodule SampleAlphabet.{v}
        (SampleIndex.{u} → SampleAlphabet.{v}))) := by
  classical
  let Top : Submodule SampleAlphabet.{v} (SampleIndex.{u} → SampleAlphabet.{v}) := ⊤
  have htop : dotProductDual Top = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    apply dotProduct_eq_zero
    intro a
    rw [dotProduct_comm]
    exact (mem_dotProductDual Top w).mp hw a (Submodule.mem_top)
  let : Subsingleton (dotProductDual Top) := Submodule.subsingleton_iff_eq_bot.mpr htop
  let : Unique (dotProductDual Top) := Unique.mk' _
  have hsize_top : Fintype.card (dotProductDual Top) = 1 := Fintype.card_unique
  have hmem : (1 : SampleIndex.{u} → SampleAlphabet.{v}) ∈ dotProductDual sampleCode.{u,v} := by
    rw [mem_dotProductDual]
    intro a ha
    rw [(Submodule.mem_bot _).mp ha, zero_dotProduct]
  have hsize_bot : 1 < Fintype.card (dotProductDual sampleCode.{u,v}) := by
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    refine ⟨⟨0, ⟨1, hmem⟩, ?_⟩⟩
    intro heq
    exact zero_ne_one (congrArg Subtype.val heq)
  change Fintype.card (dotProductDual sampleCode.{u,v}) ≠ Fintype.card (dotProductDual Top)
  rw [hsize_top]
  exact hsize_bot.ne'

noncomputable def evidence :
    Registration arena.{u,v,z}
      (type_of% @dualWeightEnumeratorTransform_eq.{u,v,z}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dualWeightEnumeratorTransform_eq.{u,v,z},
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
    exact ⟨⟨SampleIndex.{u}, SampleAlphabet.{v}, SampleTarget.{z},
      inferInstance, inferInstance, inferInstance⟩, sampleCode, ⊤, dual_sizes_differ⟩

open scoped Classical in
noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dualWeightEnumeratorTransform_eq.{u,v,z})
    (Realization signature.{u,v,z}) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.CompleteWeightEnumerator.dualWeightEnumeratorTransform_eq
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.CompleteWeightEnumerator.Transform.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.CompleteWeightEnumerator
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "arg"],
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Transform

end Reg.D5.S3.CharacterSums.CompleteWeightEnumerator
