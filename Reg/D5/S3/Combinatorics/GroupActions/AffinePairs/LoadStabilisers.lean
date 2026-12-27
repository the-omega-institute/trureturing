import D5.S3.Combinatorics.GroupActions.AffinePairs.LoadStabilisers
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the maps that preserve the load and for the two extreme loads. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.LoadStabilisers

open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.LoadStabilisers
open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open MulAction QuadraticAlgebra
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u

/-- A set with one coordinate in an arbitrary universe. -/
private abbrev One := PUnit.{u + 1}

namespace LoadInvariant

private abbrev sig : Signature :=
  signature (Σ ι : Type u, Σ _ : Fintype ι, ι → Scalar)
    (fun p => p.1 → Scalar) (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p y =>
      letI := p.2.1
      load (p.2.2, y))
    (fun e => nomatch e)

/-- A load that vanishes for every pair. -/
private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {ι : Type u} [iι : Fintype ι] (g : Equiv.Perm (ι → Scalar))
        (_ : g ∈ affineGroup ((ι → Scalar) ≃ₗ[Scalar] (ι → Scalar)) (ι → Scalar)),
      (∀ x y, load (g x, g y) = r.readout () ⟨ι, iι, x⟩ y) ↔
        ∃ σ : Equiv.Perm ι, ∀ w, g w = w ∘ σ

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := (h (ι := One) 1 (Subgroup.one_mem _)).2 ⟨1, fun _ => rfl⟩ 1 1
  exact absurd (show (2 : ℕ) = 0 from h1) (by decide)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨One, inferInstance, 0⟩, 0, 1, fun e =>
    absurd (show (0 : ℕ) = 1 from e) (by decide)⟩

def source : Registration arena.{u} (type_of% @load_invariant_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@load_invariant_iff.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@load_invariant_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``load_invariant_iff "__information_unit"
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
        load (p.2.2, y))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.LoadStabilisers
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LoadInvariant

namespace CoordinateInvariant

private abbrev sig : Signature :=
  signature (Σ ι : Type u, ι → Scalar)
    (fun p => p.1) (fun _ => ZMod 2)

private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p i => (p.2 i).im)
    (fun e => nomatch e)

/-- A second coordinate that vanishes for every digit. -/
private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r :=
    ∀ {ι : Type u},
      (∀ g ∈ affineGroup ((ι → Scalar) ≃ₗ[Scalar] (ι → Scalar)) (ι → Scalar),
        (∀ w i, (g w i).im = r.readout () ⟨ι, w⟩ i) ↔
          ∃ t : ι → Scalar, (∀ i, t i = 0 ∨ t i = 1) ∧ ∀ w, g w = w + t) ∧
      (Finite ι → Nat.card {g : Equiv.Perm (ι → Scalar) //
        g ∈ affineGroup ((ι → Scalar) ≃ₗ[Scalar] (ι → Scalar)) (ι → Scalar) ∧
          ∀ w i, (g w i).im = (w i).im} = 2 ^ Nat.card ι)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := ((h (ι := One)).1 1 (Subgroup.one_mem _)).2
    ⟨0, fun _ => Or.inl rfl, fun w => (add_zero w).symm⟩ (fun _ => ω) PUnit.unit
  exact absurd (show (1 : ZMod 2) = 0 from h1) (by decide)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨ULift Bool, fun i => if i.down then ω else 0⟩, ⟨true⟩, ⟨false⟩, fun e =>
    absurd (show (1 : ZMod 2) = 0 from e) (by decide)⟩

def source : Registration arena.{u} (type_of% @im_invariant_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@im_invariant_iff.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@im_invariant_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``im_invariant_iff "__information_unit"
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
  readout := some (realize sig.{u} (fun _ p i => (p.2 i).im)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.LoadStabilisers
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoordinateInvariant

namespace Extremes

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
    ∀ {ι : Type u} [iι : Fintype ι] (x y : ι → Scalar) (u : Scalarˣ)
        (_ : x - y = fun _ => (u : Scalar)),
      {p ∈ orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) | r.readout () ⟨ι, iι⟩ p = 0} =
        {(fun _ => ω + 1, 0)} ∧
      {p ∈ orbit (affineGroup Scalarˣ (ι → Scalar)) (x, y) | load p = 3 * Fintype.card ι} =
        {(fun _ => 1, fun _ => ω + 1), (fun _ => ω, fun _ => ω + 1)}

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h1 := (h (1 : One → Scalar) 0 1 (sub_zero _)).1
  have h2 : ((1, 0) : (One.{u} → Scalar) × (One.{u} → Scalar)) ∈
      ({(fun _ => ω + 1, 0)} : Set _) := h1 ▸ ⟨mem_orbit_self _, rfl⟩
  exact absurd (congrFun (congrArg Prod.fst h2) PUnit.unit) (by decide)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨One, inferInstance⟩, (0, 0), (1, 1), fun e =>
    absurd (show (0 : ℕ) = 2 from e) (by decide)⟩

def source : Registration arena.{u} (type_of% @constant_difference_extremes.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@constant_difference_extremes.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@constant_difference_extremes.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``constant_difference_extremes "__information_unit"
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
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.LoadStabilisers
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg",
        "body", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Extremes

end Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.LoadStabilisers
