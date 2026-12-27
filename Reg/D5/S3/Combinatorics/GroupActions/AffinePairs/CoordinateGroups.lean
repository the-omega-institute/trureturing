import D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Reg.Support.UniverseSingleReadout

/-! Registrations for the affine groups with diagonal and with monomial linear parts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups

open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
open MulAction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The field with three elements in an arbitrary universe. -/
private abbrev Field3 := ULift.{u} (ZMod 3)

/-- A set with one coordinate in an arbitrary universe. -/
private abbrev One := PUnit.{v + 1}

private theorem card_field3 : Nat.card Field3.{u} = 3 := by
  rw [Nat.card_congr Equiv.ulift, Nat.card_zmod]

private theorem zero_ne_ones : (0 : One.{v} → Field3.{u}) ≠ 1 := fun e =>
  absurd (congrArg ULift.down (congrFun e PUnit.unit)) (by decide)

private theorem hammingDist_ones [DecidableEq Field3.{u}] :
    hammingDist (0 : One.{v} → Field3.{u}) 1 = 1 := by
  have h1 := hammingDist_pos.2 zero_ne_ones.{u, v}
  have h2 : hammingDist (0 : One.{v} → Field3.{u}) 1 ≤ 1 :=
    hammingDist_le_card_fintype.trans Fintype.card_unique.le
  omega

private theorem neg_one_ne : (-1 : Field3.{u}ˣ) ≠ 1 := fun e =>
  absurd (congrArg (fun c : Field3ˣ => c.val.down) e) (by decide)

private theorem zpowers_neg_one : Subgroup.zpowers (-1 : Field3.{u}ˣ) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun u => ?_
  have h : ∀ v : ZMod 3, v ≠ 0 → v = 1 ∨ v = -1 := by decide
  rcases h u.val.down fun e => u.ne_zero (ULift.ext e) with e | e
  · exact ⟨0, Units.ext (ULift.ext e.symm)⟩
  · exact ⟨1, Units.ext (ULift.ext (by simpa using e.symm))⟩

namespace Diagonal

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ ι : Type v, Σ _ : DivisionRing K, ι → K)
    (fun p => p.2.1 → p.1) (fun _ => ℕ)

private def actual : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ p y =>
      letI := p.2.2.1
      Nat.card (orbit (affineGroup (p.2.1 → p.1ˣ) (p.2.1 → p.1)) (p.2.2.2, y)))
    (fun e => nomatch e)

/-- An orbit count that vanishes for every pair. -/
private def rejected : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {ι : Type v} [iK : DivisionRing K] [Fintype ι] [DecidableEq K],
      (∀ x y : ι → K, orbit (affineGroup (ι → Kˣ) (ι → K)) (x, y) =
        {p | ∀ i, p.1 i = p.2 i ↔ x i = y i}) ∧
      (∀ x y : ι → K, r.readout () ⟨K, ι, iK, x⟩ y =
        Nat.card K ^ Fintype.card ι * (Nat.card K - 1) ^ hammingDist x y) ∧
      Nat.card (orbitRel.Quotient (affineGroup (ι → Kˣ) (ι → K)) ((ι → K) × (ι → K))) =
        2 ^ Fintype.card ι ∧
      Nat.card (affineGroup (ι → Kˣ) (ι → K)) =
        (Nat.card K - 1) ^ Fintype.card ι * Nat.card K ^ Fintype.card ι

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  classical
  have h1 := (h (K := Field3) (ι := One)).2.1 0 0
  rw [card_field3] at h1
  exact (Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))).ne h1

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  classical
  refine ⟨⟨Field3, One, inferInstance, 0⟩, 0, 1, ?_⟩
  have h := (diagonal_pairs (K := Field3.{u}) (ι := One.{v})).2.1 0
  refine fun e => absurd ((h 0).symm.trans (e.trans (h 1))) ?_
  rw [card_field3, hammingDist_self, hammingDist_ones, Fintype.card_unique]
  norm_num

def source : Registration arena.{u, v} (type_of% @diagonal_pairs.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@diagonal_pairs.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagonal_pairs.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``diagonal_pairs "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ p y =>
        letI := p.2.2.1
        Nat.card (orbit (affineGroup (p.2.1 → p.1ˣ) (p.2.1 → p.1)) (p.2.2.2, y)))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "body", "body", "fn",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Diagonal

namespace Monomial

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ ι : Type v, Σ _ : Fintype ι, Σ _ : DecidableEq K, ι → K)
    (fun p => p.2.1 → p.1) (fun _ => ℕ)

private def actual : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ p y =>
      letI := p.2.2.1; letI := p.2.2.2.1
      hammingDist p.2.2.2.2 y)
    (fun e => nomatch e)

/-- A distance that vanishes for every pair. -/
private def rejected : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {ι : Type v} [Field K] [iι : Fintype ι] [iK : DecidableEq K],
      (∀ x y : ι → K, orbit (affineGroup (monomialGroup K ι) (ι → K)) (x, y) =
        {p | hammingDist p.1 p.2 = r.readout () ⟨K, ι, iι, iK, x⟩ y}) ∧
      (∀ x y : ι → K, Nat.card (orbit (affineGroup (monomialGroup K ι) (ι → K)) (x, y)) =
        Nat.card K ^ Fintype.card ι * ((Fintype.card ι).choose (hammingDist x y) *
          (Nat.card K - 1) ^ hammingDist x y)) ∧
      Nat.card (orbitRel.Quotient (affineGroup (monomialGroup K ι) (ι → K))
        ((ι → K) × (ι → K))) = Fintype.card ι + 1 ∧
      Nat.card (affineGroup (monomialGroup K ι) (ι → K)) =
        (Nat.card K - 1) ^ Fintype.card ι * (Fintype.card ι).factorial *
          Nat.card K ^ Fintype.card ι

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  classical
  have h1 : ((0, 1) : (One.{v} → Field3.{u}) × (One.{v} → Field3.{u})) ∈
      {p | hammingDist p.1 p.2 = 0} := (h (K := Field3) (ι := One)).1 0 1 ▸ mem_orbit_self _
  exact one_ne_zero (hammingDist_ones.{u, v}.symm.trans h1)

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  classical
  refine ⟨⟨Field3, One, inferInstance, inferInstance, 0⟩, 0, 1, fun e => ?_⟩
  have e' : hammingDist (0 : One.{v} → Field3.{u}) 0 = hammingDist (0 : One.{v} → Field3.{u}) 1 := e
  rw [hammingDist_self, hammingDist_ones] at e'
  exact zero_ne_one e'

def source : Registration arena.{u, v} (type_of% @monomial_pairs.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@monomial_pairs.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@monomial_pairs.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``monomial_pairs "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ p y =>
        letI := p.2.2.1; letI := p.2.2.2.1
        hammingDist p.2.2.2.2 y)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "arg",
        "arg", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Monomial

namespace Homotheties

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ ι : Type v, Σ _ : DivisionRing K, Σ _ : Kˣ, ι → K)
    (fun p => p.2.1 → p.1) (fun p => p.2.1 → p.1)

private def actual : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ p w =>
      letI := p.2.2.1
      p.2.2.2.1 • (w - p.2.2.2.2) + p.2.2.2.2)
    (fun e => nomatch e)

/-- Maps that send every point to zero. -/
private def rejected : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ p _ => letI := p.2.2.1; 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {ι : Type v} [iK : DivisionRing K] (c : Kˣ) (_ : c ≠ 1),
      Subgroup.closure {g : Equiv.Perm (ι → K) | ∃ a, ∀ w, g w =
          r.readout () ⟨K, ι, iK, c, a⟩ w} = affineGroup (Subgroup.zpowers c) (ι → K)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := h (K := Field3) (ι := One) (-1) neg_one_ne
  have h2 : (Equiv.addRight 1 : Equiv.Perm (One.{v} → Field3.{u})) ∈
      affineGroup (Subgroup.zpowers (-1 : Field3ˣ)) (One → Field3) :=
    ⟨1, 1, fun w => by rw [one_smul]; rfl⟩
  rw [← h1] at h2
  have h3 := (Subgroup.closure_le (K := ⊥)).2 (fun g hg => ?_) h2
  · have h4 : (0 : One.{v} → Field3.{u}) + 1 = 0 :=
      congrArg (fun g : Equiv.Perm (One → Field3) => g 0) (Subgroup.mem_bot.1 h3)
    exact zero_ne_ones (h4.symm.trans (zero_add _))
  · obtain ⟨a, e⟩ := hg
    exact absurd (g.injective ((e 0).trans (e 1).symm)) zero_ne_ones

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨Field3, One, inferInstance, 1, 0⟩, 0, 1, fun e => ?_⟩
  have e' : (1 : Field3.{u}ˣ) • ((0 : One.{v} → Field3.{u}) - 0) + 0 =
    (1 : Field3.{u}ˣ) • ((1 : One.{v} → Field3.{u}) - 0) + 0 := e
  rw [one_smul, one_smul, sub_zero, sub_zero, add_zero, add_zero] at e'
  exact zero_ne_ones e'

def source : Registration arena.{u, v} (type_of% @closure_homotheties.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@closure_homotheties.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@closure_homotheties.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``closure_homotheties "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ p w =>
        letI := p.2.2.1
        p.2.2.2.1 • (w - p.2.2.2.2) + p.2.2.2.2)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
    definition := none
    coordinates := #[0, 1, 3, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "body", "arg",
        "body", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Homotheties

namespace CoordinateGenerators

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature (Σ K : Type u, Σ ι : Type v, Σ _ : Field K, Σ _ : Kˣ, ι → K)
    (fun p => p.2.1 → p.1) (fun p => p.2.1 → p.1)

private def actual : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ p w =>
      letI := p.2.2.1
      p.2.2.2.1 • (w - p.2.2.2.2) + p.2.2.2.2)
    (fun e => nomatch e)

/-- Maps that send every point to zero. -/
private def rejected : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ p _ => letI := p.2.2.1; 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {K : Type u} {ι : Type v} [iK : Field K] [Finite ι] [DecidableEq ι] (c : Kˣ) (_ : c ≠ 1)
        (_ : Subgroup.zpowers c = ⊤),
      Subgroup.closure ({g : Equiv.Perm (ι → K) | ∃ a, ∀ w, g w =
            r.readout () ⟨K, ι, iK, c, a⟩ w} ∪
          {g | ∃ i, ∀ w, g w = Function.update w i (c * w i)}) = affineGroup (ι → Kˣ) (ι → K) ∧
      Subgroup.closure ({g : Equiv.Perm (ι → K) | ∃ a, ∀ w, g w = c • (w - a) + a} ∪
          ({g | ∃ i, ∀ w, g w = Function.update w i (c * w i)} ∪
            {g | ∃ σ : Equiv.Perm ι, ∀ w, g w = w ∘ σ})) =
        affineGroup (monomialGroup K ι) (ι → K)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := (h (K := Field3) (ι := One) (-1) neg_one_ne zpowers_neg_one).1
  have h2 : (Equiv.addRight 1 : Equiv.Perm (One.{v} → Field3.{u})) ∈
      affineGroup (One → Field3ˣ) (One → Field3) := ⟨1, 1, fun w => by rw [one_smul]; rfl⟩
  rw [← h1] at h2
  have h3 := (Subgroup.closure_le (K := stabilizer (Equiv.Perm (One.{v} → Field3.{u}))
    (0 : One.{v} → Field3.{u}))).2 (fun g hg => ?_) h2
  · have h4 : (0 : One.{v} → Field3.{u}) + 1 = 0 := mem_stabilizer_iff.1 h3
    exact zero_ne_ones (h4.symm.trans (zero_add _))
  · rcases hg with ⟨a, e⟩ | ⟨i, e⟩
    · exact absurd (g.injective ((e 0).trans (e 1).symm)) zero_ne_ones
    · refine mem_stabilizer_iff.2 ((e 0).trans ?_)
      rw [Pi.zero_apply, mul_zero]
      exact Function.update_eq_self i (0 : One.{v} → Field3.{u})

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨Field3, One, inferInstance, 1, 0⟩, 0, 1, fun e => ?_⟩
  have e' : (1 : Field3.{u}ˣ) • ((0 : One.{v} → Field3.{u}) - 0) + 0 =
    (1 : Field3.{u}ˣ) • ((1 : One.{v} → Field3.{u}) - 0) + 0 := e
  rw [one_smul, one_smul, sub_zero, sub_zero, add_zero, add_zero] at e'
  exact zero_ne_ones e'

def source : Registration arena.{u, v} (type_of% @closure_homotheties_coordinates.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@closure_homotheties_coordinates.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@closure_homotheties_coordinates.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``closure_homotheties_coordinates "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ p w =>
        letI := p.2.2.1
        p.2.2.2.1 • (w - p.2.2.2.2) + p.2.2.2.2)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
    definition := none
    coordinates := #[0, 1, 5, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "arg", "arg", "fn", "arg", "arg", "body", "arg", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoordinateGenerators

end Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
