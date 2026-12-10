import D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Reg.Support.SingleDependentReadout

/-! Observe the residue index used to recover a coefficient. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial
open scoped BigOperators

universe u

noncomputable section

private abbrev coefficientSignature : Signature where
  Params := Σ _ : ℕ, ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def coefficientActual : Realization coefficientSignature :=
  realize coefficientSignature (fun _ pe j => j % pe.1 ^ pe.2) (fun e => nomatch e)

private def coefficientRejected : Realization coefficientSignature :=
  realize coefficientSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev coefficientArena : Arena where
  signature := coefficientSignature
  Law R := ∀ {K : Type u} [Field K] [CharZero K]
    {p e : ℕ} (_ : p.Prime) {ζ : K} (_ : IsPrimitiveRoot ζ (p ^ (e + 1)))
    {P : ℚ[X]} (_ : P.degree < (p ^ (e + 1) : ℕ)) (_ : aeval ζ P = 0)
    {j : ℕ} (_ : j < p ^ (e + 1)), P.coeff j = P.coeff (R.readout () ⟨p, e⟩ j)

private theorem coefficientRejected_fails : ¬ coefficientArena.{u}.Law coefficientRejected := by
  intro bad
  let _ : CharZero (ULift.{u} ℚ) :=
    ⟨fun _ _ h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩
  have hζ : IsPrimitiveRoot (-1 : ULift.{u} ℚ) 2 :=
    IsPrimitiveRoot.neg_one 0 (by decide)
  have h := bad (K := ULift.{u} ℚ) (p := 2) (e := 0) (by decide)
    hζ (P := X + 1) (by
      change (X + (1 : ℚ[X])).degree < (2 : WithBot ℕ)
      exact (degree_add_le _ _).trans_lt (by simp))
    (by simp)
    (j := 0) (by decide)
  norm_num [coefficientRejected, realize, coeff_X, coeff_one] at h

def coefficientFamily :
    Registration coefficientArena.{u} (type_of% @coeff_eq_coeff_mod_of_aeval_eq_zero.{u}) where
  actual := coefficientActual
  bridge := Iff.rfl
  variation :=
    ⟨@coeff_eq_coeff_mod_of_aeval_eq_zero.{u}, coefficientRejected, coefficientRejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨coefficientRejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
        rfl, coefficientRejected_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨2, 1⟩, 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def coefficientAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@coeff_eq_coeff_mod_of_aeval_eq_zero.{u}) (Realization coefficientSignature) Unit Unit where
  unitName := Lean.Name.str ``coeff_eq_coeff_mod_of_aeval_eq_zero "__information_unit"
  realizationName :=
    `Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations.coefficientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coefficientArena.{u}⟩
  objectArena := .source ⟨coefficientArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source coefficientArena.{u} ⟨coefficientFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize coefficientSignature (fun _ pe j => j % pe.1 ^ pe.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
    definition := none
    coordinates := #[3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def identityIndex : Realization coefficientSignature :=
  realize coefficientSignature (fun _ _ j => j) (fun e => nomatch e)

private def periodicIndex : Realization coefficientSignature :=
  realize coefficientSignature (fun _ ph j => j % ph.2) (fun e => nomatch e)

private abbrev converseArena : Arena where
  signature := coefficientSignature
  Law R := ∀ {K : Type u} [Field K] [CharZero K]
    {p h : ℕ} (_ : 0 < h) {ζ : K} (_ : ζ ^ (h * p) = 1) (_ : ζ ^ h ≠ 1)
    {P : ℚ[X]} (_ : P.degree < (p * h : ℕ))
    (_ : ∀ j < p * h, P.coeff j = P.coeff (R.readout () ⟨p, h⟩ j)),
    aeval ζ P = 0

private theorem converseRejected_fails : ¬ converseArena.{u}.Law identityIndex := by
  intro bad
  let _ : CharZero (ULift.{u} ℚ) :=
    ⟨fun _ _ h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩
  have hne : (-1 : ULift.{u} ℚ) ^ (1 : ℕ) ≠ 1 := by
    intro heq
    have hrat : (-1 : ℚ) = 1 := by simpa using congrArg ULift.down heq
    norm_num at hrat
  have h := bad (K := ULift.{u} ℚ) (p := 2) (h := 1) (by decide)
    (ζ := -1) (by norm_num) hne (P := 1)
    (by norm_num) (fun _ _ => rfl)
  simp at h

def converseFamily :
    Registration converseArena.{u} (type_of% @aeval_eq_zero_of_coeff_eq_coeff_mod.{u}) where
  actual := periodicIndex
  bridge := Iff.rfl
  variation :=
    ⟨@aeval_eq_zero_of_coeff_eq_coeff_mod.{u}, identityIndex, converseRejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ periodicIndex identityIndex
      converseRejected_fails
  dependence := by
    intro i
    refine ⟨⟨2, 2⟩, 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

private def foldActual : Realization coefficientSignature :=
  realize coefficientSignature (fun _ pe j => foldedResidue (pe.1 ^ pe.2) j)
    (fun e => nomatch e)

private def foldToOne : Realization coefficientSignature :=
  realize coefficientSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def foldToZero : Realization coefficientSignature :=
  realize coefficientSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem foldDependence : ObservationalDependence coefficientSignature foldActual := by
  intro i
  refine ⟨⟨3, 1⟩, 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private theorem primeThree : Nat.Prime 3 := by decide
private theorem oddThree : Odd (3 : ℕ) := ⟨1, rfl⟩

private abbrev rootPairArena : Arena where
  signature := coefficientSignature
  Law R := ∀ {K : Type u} [Field K] [CharZero K]
    {p e : ℕ} (_ : p.Prime) (_ : Odd p) {ζ : K} (_ : IsPrimitiveRoot ζ (p ^ (e + 1))),
    let q := p ^ (e + 1)
    let h := p ^ e
    ∀ c : PathIndex q → ℤ,
      (∑ i, (c i : K) * (ζ ^ i.val + ζ ^ (q - i.val))) = 0 ↔
        ∃ w : ℕ → ℤ, w 0 = 0 ∧ ∀ i, c i = w (R.readout () ⟨p, e⟩ i.val)

private theorem rootPairRejected_fails : ¬ rootPairArena.{u}.Law foldToOne := by
  intro bad
  let _ : CharZero (ULift.{u} ℂ) :=
    ⟨fun _ _ h => Nat.cast_injective (R := ℂ) (congrArg ULift.down h)⟩
  let f : ℂ ≃+* ULift.{u} ℂ := ULift.ringEquiv.symm
  have hζ := (Complex.isPrimitiveRoot_exp 3 (by decide)).map_of_injective (f := f) f.injective
  have hzero := (bad (p := 3) (e := 0) primeThree oddThree hζ (fun _ => 1)).2
    ⟨fun j => if j = 0 then 0 else 1, rfl, fun _ => rfl⟩
  obtain ⟨w, hwzero, hw⟩ :=
    (sum_root_pairs_eq_zero_iff primeThree oddThree hζ (fun _ => 1)).1 hzero
  have h := hw (⟨1, by decide⟩ : PathIndex 3)
  change (1 : ℤ) = w 0 at h
  simp [hwzero] at h

def rootPairFamily :
    Registration rootPairArena.{u} (type_of% @sum_root_pairs_eq_zero_iff.{u}) where
  actual := foldActual
  bridge := Iff.rfl
  variation := ⟨@sum_root_pairs_eq_zero_iff.{u}, foldToOne, rootPairRejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ foldActual foldToOne rootPairRejected_fails
  dependence := foldDependence

private abbrev frequencyArena : Arena where
  signature := coefficientSignature
  Law R := ∀ {p e : ℕ} (_ : p.Prime) (_ : Odd p),
    let q := p ^ (e + 1)
    let h := p ^ e
    ∀ c : PathIndex q → ℤ,
      (∑ i, (c i : ℝ) * frequency q i) = 0 ↔
        ∃ w : ℕ → ℤ, ∀ i, c i =
          ∑ r ∈ Finset.Icc 1 (h / 2), if r = R.readout () ⟨p, e⟩ i.val then w r else 0

private theorem frequencyRejected_fails : ¬ frequencyArena.Law foldToOne := by
  intro bad
  have hzero := (bad (p := 3) (e := 1) primeThree oddThree (fun _ => 1)).2
    ⟨fun _ => 1, fun i => by
      change (1 : ℤ) = ∑ r ∈ Finset.Icc 1 1, if r = 1 then 1 else 0
      simp⟩
  obtain ⟨w, hw⟩ := (sum_frequencies_eq_zero_iff
    (p := 3) (e := 1) primeThree oddThree (fun _ => 1)).1 hzero
  have h := hw (⟨3, by decide⟩ : PathIndex 9)
  change (1 : ℤ) = ∑ r ∈ Finset.Icc 1 1, if r = 0 then w r else 0 at h
  simp [Finset.sum_ite_eq'] at h

def frequencyFamily : Registration frequencyArena (type_of% @sum_frequencies_eq_zero_iff) where
  actual := foldActual
  bridge := Iff.rfl
  variation := ⟨@sum_frequencies_eq_zero_iff, foldToOne, frequencyRejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ foldActual foldToOne frequencyRejected_fails
  dependence := foldDependence

private def cardFold : Realization coefficientSignature :=
  realize coefficientSignature (fun _ ph j => foldedResidue ph.2 j) (fun e => nomatch e)

private abbrev cardArena : Arena where
  signature := coefficientSignature
  Law R := ∀ {p h r : ℕ} (_ : 0 < p) (_ : 1 ≤ r) (_ : 2 * r < h),
    (Finset.univ.filter (fun i : PathIndex (p * h) => R.readout () ⟨p, h⟩ i.val = r)).card = p

private theorem cardRejected_fails : ¬ cardArena.Law foldToZero := by
  intro bad
  have h := bad (p := 2) (h := 4) (r := 1) (by decide) (by decide) (by decide)
  simp [foldToZero, realize] at h

def cardFamily : Registration cardArena (type_of% @card_folded_block) where
  actual := cardFold
  bridge := Iff.rfl
  variation := ⟨@card_folded_block, foldToZero, cardRejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ cardFold foldToZero cardRejected_fails
  dependence := by
    intro i
    refine ⟨⟨2, 4⟩, 1, 2, ?_⟩
    change (1 : ℕ) ≠ 2
    decide

def converseAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@aeval_eq_zero_of_coeff_eq_coeff_mod.{u}) (Realization coefficientSignature) Unit Unit where
  unitName := Lean.Name.str ``aeval_eq_zero_of_coeff_eq_coeff_mod "__information_unit"
  realizationName := ``converseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨converseArena.{u}⟩
  objectArena := .source ⟨converseArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source converseArena.{u} ⟨converseFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize coefficientSignature (fun _ ph j => j % ph.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
    definition := none
    coordinates := #[3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "domain", "body", "body", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rootPairAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_root_pairs_eq_zero_iff.{u}) (Realization coefficientSignature) Unit Unit where
  unitName := Lean.Name.str ``sum_root_pairs_eq_zero_iff "__information_unit"
  realizationName := ``rootPairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rootPairArena.{u}⟩
  objectArena := .source ⟨rootPairArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source rootPairArena.{u} ⟨rootPairFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize coefficientSignature (fun _ pe j => foldedResidue (pe.1 ^ pe.2) j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
    definition := none
    coordinates := #[3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "body", "arg",
        "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def frequencyAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_frequencies_eq_zero_iff) (Realization coefficientSignature) Unit Unit where
  unitName := Lean.Name.str ``sum_frequencies_eq_zero_iff "__information_unit"
  realizationName := ``frequencyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨frequencyArena⟩
  objectArena := .source ⟨frequencyArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source frequencyArena ⟨frequencyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize coefficientSignature (fun _ pe j => foldedResidue (pe.1 ^ pe.2) j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "arg", "body", "body", "arg", "arg", "body", "fn", "fn",
        "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def cardAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_folded_block) (Realization coefficientSignature) Unit Unit where
  unitName := Lean.Name.str ``card_folded_block "__information_unit"
  realizationName := ``cardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cardArena⟩
  objectArena := .source ⟨cardArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source cardArena ⟨cardFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize coefficientSignature (fun _ ph j => foldedResidue ph.2 j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg", "fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
