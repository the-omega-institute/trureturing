import D5.S3.Combinatorics.GroupActions.AffinePairs.OrbitLoads
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
import Reg.Support.UniverseSingleReadout

/-! Registrations for the load on the orbits of three affine groups. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.OrbitLoads

open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.OrbitLoads
open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
open Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad (eq_zero_of_sum)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open MulAction Polynomial QuadraticAlgebra
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u

/-- A set with one coordinate in an arbitrary universe. -/
private abbrev One := PUnit.{u + 1}

namespace ScalarOrbit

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
    ∀ {ι : Type u} [iι : Fintype ι] [DecidableEq ι] (x y : ι → Scalar) (a b c : ℕ)
        (_ : digitCount (x - y) 1 = a) (_ : digitCount (x - y) ω = b)
        (_ : digitCount (x - y) (ω + 1) = c),
      open Classical in
      ∑ p : (ι → Scalar) × (ι → Scalar) with p ∈ orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y),
          (X : ℕ[X]) ^ r.readout () ⟨ι, iι⟩ p =
        (if x = y then loadPolynomial (Fintype.card ι) 0 else
          loadPolynomial (Fintype.card ι) (a + b) + loadPolynomial (Fintype.card ι) (a + c) +
            loadPolynomial (Fintype.card ι) (b + c)) ∧
      load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) =
        {v | ∃ s, (s = a + b ∨ s = a + c ∨ s = b + c) ∧ ∃ j ≤ Fintype.card ι, v = s + 2 * j} ∧
      IsLeast (load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y))
        (a + b + c - max a (max b c)) ∧
      IsGreatest (load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y))
        (2 * Fintype.card ι + (a + b + c) - min a (min b c))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  classical
  have h1 := (h (ι := One) 0 0 _ _ _ rfl rfl rfl).1.trans
    (scalar_orbit_load (0 : One → Scalar) 0 _ _ _ rfl rfl rfl).1.symm
  have h2 := eq_zero_of_sum _ _ h1 (1, 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (mem_orbit_pair_iff _ 0 0 1 1).2 (by rw [sub_self, sub_self]; exact mem_orbit_self _)⟩)
  exact absurd h2 (by decide)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨One, inferInstance⟩, (0, 0), (1, 1), fun e =>
    absurd (show (0 : ℕ) = 2 from e) (by decide)⟩

def source : Registration arena.{u} (type_of% @scalar_orbit_load.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalar_orbit_load.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scalar_orbit_load.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``scalar_orbit_load "__information_unit"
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
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.OrbitLoads
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ScalarOrbit

namespace FullRange

private abbrev sig : Signature :=
  signature (Σ ι : Type u, ι → Scalar)
    (fun p => p.1 → Scalar) (fun p => p.1 → Scalar)

private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p y => p.2 - y)
    (fun e => nomatch e)

/-- A difference that vanishes for every pair. -/
private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {ι : Type u} [Fintype ι] (x y : ι → Scalar),
      ((0 ∈ load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) ∧
          3 * Fintype.card ι ∈ load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y)) ↔
        ∃ u : Scalarˣ, r.readout () ⟨ι, x⟩ y = fun _ => (u : Scalar)) ∧
      ((∃ u : Scalarˣ, x - y = fun _ => (u : Scalar)) →
        load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) =
          {v | ∃ j ≤ Fintype.card ι, v = 2 * j ∨ v = Fintype.card ι + 2 * j}) ∧
      (2 ≤ Fintype.card ι →
        ¬ Set.Iic (3 * Fintype.card ι) ⊆
          load '' orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨u, hu⟩ := (h (1 : One → Scalar) 0).1.1
    ((scalar_orbit_full_range (1 : One → Scalar) 0).1.2 ⟨1, sub_zero _⟩)
  exact u.ne_zero (congrFun hu PUnit.unit).symm

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨One, 0⟩, 0, 1, fun e => ?_⟩
  have e' : (0 : Scalar) - 0 = 0 - 1 := congrFun e PUnit.unit
  exact absurd e' (by decide)

def source : Registration arena.{u} (type_of% @scalar_orbit_full_range.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalar_orbit_full_range.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scalar_orbit_full_range.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``scalar_orbit_full_range "__information_unit"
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
  readout := some (realize sig.{u} (fun _ p y => p.2 - y)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.OrbitLoads
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FullRange

namespace CoordinateOrbit

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ _ : Fintype ι, ι → Scalar)
    (fun p => p.1 → Scalar) (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p y =>
      letI := p.2.1
      hammingDist p.2.2 y)
    (fun e => nomatch e)

/-- A distance that vanishes for every pair. -/
private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {ι : Type u} [iι : Fintype ι] (x y : ι → Scalar),
      load '' orbit (affineGroup (ι → Scalarˣ) (ι → Scalar)) (x, y) =
        (if x = y then {v | ∃ j ≤ Fintype.card ι, v = 2 * j} else
          Set.Iic (2 * Fintype.card ι + r.readout () ⟨ι, iι, x⟩ y)) ∧
      load '' orbit (affineGroup (monomialGroup Scalar ι) (ι → Scalar)) (x, y) =
        load '' orbit (affineGroup (ι → Scalarˣ) (ι → Scalar)) (x, y)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := (h (1 : One → Scalar) 0).1.symm.trans (coordinate_orbit_load (1 : One → Scalar) 0).1
  have hne : (1 : One.{u} → Scalar) ≠ 0 := fun e =>
    absurd (congrFun e PUnit.unit) (by decide)
  rw [ite_eq_right hne, ite_eq_right hne] at h1
  have h2 : 2 * Fintype.card One.{u} + 0 =
    2 * Fintype.card One.{u} + hammingDist (1 : One.{u} → Scalar) 0 := Set.Iic_injective h1
  exact (hammingDist_pos.2 hne).ne (Nat.add_left_cancel h2)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨One, inferInstance, 0⟩, 0, 1, fun e => ?_⟩
  have e' : hammingDist (0 : One.{u} → Scalar) 0 = hammingDist (0 : One.{u} → Scalar) 1 := e
  rw [hammingDist_self] at e'
  exact (hammingDist_pos.2 fun h0 : (0 : One.{u} → Scalar) = 1 =>
    absurd (congrFun h0 PUnit.unit) (by decide)).ne e'

def source : Registration arena.{u} (type_of% @coordinate_orbit_load.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coordinate_orbit_load.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coordinate_orbit_load.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``coordinate_orbit_load "__information_unit"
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
  readout := some (realize sig.{u} (fun _ p y =>
        letI := p.2.1
        hammingDist p.2.2 y)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.OrbitLoads
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoordinateOrbit

end Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.OrbitLoads
