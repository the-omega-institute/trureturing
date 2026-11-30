import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.ULift
import Mathlib.Tactic.Linarith
import D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity

/-!
Audit the scaled gap and the minimum reading in the bounded integer Gram tests.
The interventions increase the cap by one and exchange the smaller reading for the larger.
A rational boundary pair witnesses the failure of each modified universal law.
-/

namespace Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
  (exists_integer_gram_gap_iff integer_gram_nonneg_iff)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section
universe u

private abbrev signature : Signature where
  Params := Σ R : Type u, Σ _ : CommRing R, ℤ
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p d => letI := p.2.1; 2 * (p.2.2 : p.1) * d)
    (fun e => nomatch e)

private def raisedCap : Realization signature.{u} :=
  realize signature (fun _ p d => letI := p.2.1; 2 * ((p.2.2 + 1 : ℤ) : p.1) * d)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law obs := ∀ {R : Type u} [ring : CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (B : ℤ) (_hB : 0 < B) (d : R),
    (∃ a b : R, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ |a - b| = d ∧
      ∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
        0 ≤ ((p : R) + (q : R)) ^ 2 + (r : R) ^ 2 +
          2 * (r : R) * ((p : R) * a + (q : R) * b)) ↔
    0 ≤ d ∧ obs.readout () ⟨R, ring, B⟩ d ≤ 1

private theorem raised_cap_rejected : ¬ arena.{u}.Law raisedCap := by
  intro h
  let R := ULift.{u} ℚ
  let : IsStrictOrderedRing R :=
    Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl) Iff.rfl Iff.rfl
  have hB : (0 : ℤ) < 1 := by decide
  let half : R := ⟨1 / 2⟩
  have hep := (exists_integer_gram_gap_iff 1 hB half).mpr (by
    change (0 : ℚ) ≤ 1 / 2 ∧ 2 * 1 * (1 / 2 : ℚ) ≤ 1
    norm_num)
  have bound := ((h 1 hB half).mp hep).2
  change (2 : ℚ) * 2 * (1 / 2) ≤ 1 at bound
  norm_num at bound

def family : Registration arena.{u} (type_of% @exists_integer_gram_gap_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_integer_gram_gap_iff.{u}, raisedCap, raised_cap_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨raisedCap, ?_, rfl, raised_cap_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} ℚ, inferInstance, 1⟩, 0, 1, ?_⟩
    intro he
    have hd := congrArg ULift.down he
    change (2 : ℚ) * 1 * 0 = 2 * 1 * 1 at hd
    norm_num at hd

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_integer_gram_gap_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p d => letI := p.2.1; 2 * (p.2.2 : p.1) * d)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev minimumSignature : Signature where
  Params := Σ R : Type u, Σ _ : LinearOrder R, R
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def minimumActual : Realization minimumSignature.{u} :=
  realize minimumSignature (fun _ p b => letI := p.2.1; min p.2.2 b) (fun e => nomatch e)

private def useMaximum : Realization minimumSignature.{u} :=
  realize minimumSignature (fun _ p b => letI := p.2.1; max p.2.2 b) (fun e => nomatch e)

private abbrev minimumArena : Arena where
  signature := minimumSignature.{u}
  Law obs := ∀ {R : Type u} [CommRing R] [order : LinearOrder R]
    [IsStrictOrderedRing R] (B : ℤ) (_hB : 0 < B) (a b : R),
    (∀ p q r : ℤ, |p| ≤ B → |q| ≤ B → |r| ≤ B →
      0 ≤ ((p : R) + (q : R)) ^ 2 + (r : R) ^ 2 +
        2 * (r : R) * ((p : R) * a + (q : R) * b)) ↔
    2 * (B : R) * |a - b| ≤ 1 ∧ (B : R) * |a - b| ≤ 1 - obs.readout () ⟨R, order, a⟩ b ∧
      (B : R) * |a - b| ≤ 1 + max a b

private theorem maximum_rejected : ¬ minimumArena.{u}.Law useMaximum := by
  intro h
  let R := ULift.{u} ℚ
  let : IsStrictOrderedRing R :=
    Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl) Iff.rfl Iff.rfl
  have hB : (0 : ℤ) < 1 := by decide
  let half : R := ⟨1 / 2⟩
  have hep := (integer_gram_nonneg_iff 1 hB (1 : R) half).mpr (by
    change 2 * 1 * |(1 : ℚ) - 1 / 2| ≤ 1 ∧
      1 * |(1 : ℚ) - 1 / 2| ≤ 1 - min 1 (1 / 2) ∧
      1 * |(1 : ℚ) - 1 / 2| ≤ 1 + max 1 (1 / 2)
    norm_num [abs_of_nonneg, min_def, max_def])
  have bound := ((h 1 hB (1 : R) half).mp hep).2.1
  change 1 * |(1 : ℚ) - 1 / 2| ≤ 1 - max 1 (1 / 2) at bound
  norm_num [abs_of_nonneg, max_def] at bound

def minimumFamily : Registration minimumArena.{u} (type_of% @integer_gram_nonneg_iff.{u}) where
  actual := minimumActual
  bridge := Iff.rfl
  variation := ⟨@integer_gram_nonneg_iff.{u}, useMaximum, maximum_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨useMaximum, ?_, rfl, maximum_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} ℚ, inferInstance, 1⟩, 0, 1, ?_⟩
    intro he
    have hd := congrArg ULift.down he
    change min (1 : ℚ) 0 = min 1 1 at hd
    norm_num [min_def] at hd

def minimumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integer_gram_nonneg_iff.{u}) (Realization minimumSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity.minimumUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity.minimumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨minimumArena⟩
  objectArena := .source ⟨minimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimumArena ⟨minimumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize minimumSignature (fun _ p b => letI := p.2.1; min p.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.IntegerGramUnitFidelity
