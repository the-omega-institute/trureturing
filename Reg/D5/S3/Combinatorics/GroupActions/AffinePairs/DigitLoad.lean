import D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Polynomial.Eval.Defs
import Reg.Support.UniverseSingleReadout

/-! Registrations for the load of the pairs with a given difference and of the pairs in an orbit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad

open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open MulAction Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v

/-- A set with one coordinate in an arbitrary universe. -/
private abbrev One := PUnit.{u + 1}

private theorem load_zeros : load ((0, 0) : (One.{u} → Scalar) × (One.{u} → Scalar)) = 0 := rfl

private theorem load_ones : load ((1, 1) : (One.{u} → Scalar) × (One.{u} → Scalar)) = 2 := rfl

/-- If a sum of powers of the variable does not change when all exponents are replaced by zero,
then all exponents are zero. -/
theorem eq_zero_of_sum {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∑ _a ∈ s, (X : ℕ[X]) ^ 0 = ∑ a ∈ s, X ^ f a) : ∀ a ∈ s, f a = 0 := by
  by_contra! hne
  obtain ⟨a, ha, hfa⟩ := hne
  have h1 := congrArg (eval 0) h
  simp only [eval_finsetSum, eval_pow, eval_X, eval_one, pow_zero] at h1
  refine absurd h1 (Finset.sum_lt_sum (fun i _ => pow_le_one₀ le_rfl zero_le_one) ⟨a, ha, ?_⟩).ne'
  rw [zero_pow hfa]
  exact zero_lt_one

namespace DifferenceClass

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ _ : Fintype ι, ι → Scalar)
    (fun p => p.1 → Scalar) (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p x =>
      letI := p.2.1
      load (x, x - p.2.2))
    (fun e => nomatch e)

/-- A load that vanishes for every pair. -/
private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {ι : Type u} [iι : Fintype ι] [DecidableEq ι] (d : ι → Scalar),
      ∑ x : ι → Scalar, (X : ℕ[X]) ^ r.readout () ⟨ι, iι, d⟩ x =
          loadPolynomial (Fintype.card ι) (oddCount d) ∧
        Set.range (fun x : ι → Scalar => load (x, x - d)) =
          {v | ∃ j ≤ Fintype.card ι, v = oddCount d + 2 * j}

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := (h (ι := One) 0).1.trans (difference_class_load (0 : One → Scalar)).1.symm
  have h2 := eq_zero_of_sum _ _ h1 1 (Finset.mem_univ _)
  rw [sub_zero, load_ones] at h2
  exact two_ne_zero h2

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨One, inferInstance, 0⟩, 0, 1, fun e => ?_⟩
  have e' : load ((0, 0 - 0) : (One.{u} → Scalar) × (One.{u} → Scalar)) =
    load ((1, 1 - 0) : (One.{u} → Scalar) × (One.{u} → Scalar)) := e
  rw [sub_zero, sub_zero, load_zeros, load_ones] at e'
  exact absurd e' (by decide)

def source : Registration arena.{u} (type_of% @difference_class_load.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@difference_class_load.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@difference_class_load.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``difference_class_load "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ p x =>
        letI := p.2.1
        load (x, x - p.2.2))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DifferenceClass

namespace AffineOrbit

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Fintype ι)
    (fun p => (p.1 → Scalar) × (p.1 → Scalar)) (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p w =>
      letI := p.2
      load w)
    (fun e => nomatch e)

/-- A load that vanishes for every pair. -/
private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {ι : Type u} [iι : Fintype ι] [DecidableEq ι] (H : Type v) [Group H]
        [DistribMulAction H (ι → Scalar)] (w : (ι → Scalar) × (ι → Scalar)),
      open Classical in
      ∑ p : (ι → Scalar) × (ι → Scalar) with p ∈ orbit (affineGroup H (ι → Scalar)) w,
          (X : ℕ[X]) ^ r.readout () ⟨ι, iι⟩ p =
        ∑ e : ι → Scalar with e ∈ orbit H (w.1 - w.2),
          loadPolynomial (Fintype.card ι) (oddCount e) ∧
      load '' orbit (affineGroup H (ι → Scalar)) w =
        {v | ∃ e ∈ orbit H (w.1 - w.2), ∃ j ≤ Fintype.card ι, v = oddCount e + 2 * j}

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  classical
  have h1 := (h (ι := One) (ULift.{v} Scalarˣ) (0, 0)).1.trans
    (affine_orbit_load (ι := One) (ULift.{v} Scalarˣ) (0, 0)).1.symm
  have h2 := eq_zero_of_sum _ _ h1 (1, 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (mem_orbit_pair_iff _ 0 0 1 1).2 (by rw [sub_self, sub_self]; exact mem_orbit_self _)⟩)
  rw [load_ones] at h2
  exact two_ne_zero h2

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨One, inferInstance⟩, (0, 0), (1, 1), fun e =>
    absurd (load_zeros.symm.trans (e.trans load_ones)) (by decide)⟩

def source : Registration arena.{u, v} (type_of% @affine_orbit_load.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_orbit_load.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_orbit_load.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``affine_orbit_load "__information_unit"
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
  readout := some (realize sig.{u} (fun _ p w =>
        letI := p.2
        load w)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg",
        "arg", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AffineOrbit

namespace Mean

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Fintype ι)
    (fun p => (p.1 → Scalar) × (p.1 → Scalar)) (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p w =>
      letI := p.2
      load w)
    (fun e => nomatch e)

/-- A load that vanishes for every pair. -/
private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {ι : Type u} [iι : Fintype ι] (S : Finset ((ι → Scalar) × (ι → Scalar)))
        (_ : ∀ u : Scalar, ∀ p ∈ S, (p.1 + fun _ => u, p.2 + fun _ => u) ∈ S),
      2 * ∑ p ∈ S, r.readout () ⟨ι, iι⟩ p = 3 * Fintype.card ι * S.card

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := h (ι := One) Finset.univ fun _ _ _ => Finset.mem_univ _
  have h2 : 0 < (Finset.univ : Finset ((One.{u} → Scalar) × (One.{u} → Scalar))).card :=
    Finset.card_pos.2 ⟨(0, 0), Finset.mem_univ _⟩
  have h3 : 2 * ∑ _p ∈ (Finset.univ : Finset ((One.{u} → Scalar) × (One.{u} → Scalar))), 0 =
    3 * Fintype.card One.{u} * _ := h1
  rw [Finset.sum_const_zero, Fintype.card_unique] at h3
  omega

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨One, inferInstance⟩, (0, 0), (1, 1), fun e =>
    absurd (load_zeros.symm.trans (e.trans load_ones)) (by decide)⟩

def source : Registration arena.{u} (type_of% @two_mul_sum_load.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_mul_sum_load.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_mul_sum_load.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``two_mul_sum_load "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ p w =>
        letI := p.2
        load w)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Mean

end Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
