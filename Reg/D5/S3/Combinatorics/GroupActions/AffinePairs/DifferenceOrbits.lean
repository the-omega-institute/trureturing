import D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ULift
import Reg.Support.UniverseSingleReadout

/-! Registrations for the orbits of an affine group on pairs of points. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits

open _root_.D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
open MulAction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v w

/-- The units of the integers in an arbitrary universe. -/
private abbrev Signs := ULift.{u} ℤˣ

/-- The integers in an arbitrary universe. -/
private abbrev Numbers := ULift.{v} ℤ

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The field with three elements in an arbitrary universe. -/
private abbrev Field3 := ULift.{v} (ZMod 3)

/-- The nonzero elements of the field with three elements in an arbitrary universe. -/
private abbrev Units3 := ULift.{u} (ZMod 3)ˣ

private theorem zero_ne_one3 : (0 : Field3.{v}) ≠ 1 := fun e =>
  absurd (congrArg ULift.down e) (by decide)

private theorem free3 (h : Units3.{u}) (v : Field3.{v}) (hv : v ≠ 0) (e : h • v = v) :
    h = 1 := by
  have hv' : v.down ≠ 0 := fun h0 => hv (ULift.ext h0)
  have e' : (h.down : ZMod 3) * v.down = 1 * v.down := by
    rw [one_mul]; exact congrArg ULift.down e
  exact ULift.ext (Units.ext (mul_right_cancel₀ hv' e'))

private theorem card_orbit_ne :
    Nat.card (orbit (affineGroup Units3.{u} Field3.{v}) ((0, 0) : Field3.{v} × Field3.{v})) ≠
      Nat.card (orbit (affineGroup Units3.{u} Field3.{v}) ((0, 1) : Field3.{v} × Field3.{v})) := by
  have h := affineGroup_counts_of_free (H := Units3.{u}) (V := Field3.{v}) free3
  rw [h.2.1, h.1 0 1 zero_ne_one3, Nat.card_congr Equiv.ulift, Nat.card_congr Equiv.ulift,
    Nat.card_zmod, Nat.card_units, Nat.card_zmod]
  norm_num

namespace PairOrbit

private abbrev sig : Signature :=
  signature (Σ V : Type v, Σ _ : AddGroup V, V)
    (fun p => p.1) (fun p => p.1)

private def actual : Realization sig.{v} :=
  realize sig.{v} (fun _ p y =>
      letI := p.2.1
      p.2.2 - y)
    (fun e => nomatch e)

/-- A difference that vanishes for every pair. -/
private def rejected : Realization sig.{v} :=
  realize sig.{v} (fun _ p _ => letI := p.2.1; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{v}
  Law r :=
    ∀ (H : Type u) {V : Type v} [Group H] [inst : AddGroup V] [DistribMulAction H V]
        (x y x' y' : V),
      (x', y') ∈ orbit (affineGroup H V) (x, y) ↔
        x' - y' ∈ orbit H (r.readout () ⟨V, inst, x⟩ y)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨g, hg⟩ := (h Signs (V := Numbers) 1 0 1 0).1 (mem_orbit_self _)
  have hg' : g • (0 : Numbers) = 1 - 0 := hg
  rw [smul_zero, sub_zero] at hg'
  exact zero_ne_one (congrArg ULift.down hg')

private theorem dependence : ObservationalDependence sig.{v} actual := by
  intro _
  refine ⟨⟨Numbers, inferInstance, 0⟩, 0, 1, fun e => ?_⟩
  have e' : (0 : ℤ) - 0 = 0 - 1 := congrArg ULift.down e
  norm_num at e'

def source : Registration arena.{u, v} (type_of% @mem_orbit_pair_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_orbit_pair_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_orbit_pair_iff.{u, v}) (Realization sig.{v}) Unit Unit where
  unitName := .str ``mem_orbit_pair_iff "__information_unit"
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
  readout := some (realize sig.{v} (fun _ p y =>
        letI := p.2.1
        p.2.2 - y)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
    definition := none
    coordinates := #[1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairOrbit

namespace Counts

private abbrev sig : Signature :=
  signature (Σ H : Type u, Σ V : Type v, Σ _ : Group H, Σ _ : AddGroup V,
    Σ _ : DistribMulAction H V, V)
    (fun p => p.2.1) (fun _ => ℕ)

private def actual : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ p y =>
      letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
      Nat.card (orbit (affineGroup p.1 p.2.1) (p.2.2.2.2.2, y)))
    (fun e => nomatch e)

/-- An orbit count that vanishes for every pair. -/
private def rejected : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ (H : Type u) (V : Type v) [iH : Group H] [iV : AddGroup V] [iA : DistribMulAction H V],
      Nat.card (affineGroup H V) * Nat.card (toPermHom H V).ker = Nat.card H * Nat.card V ∧
      (∀ x y : V, r.readout () ⟨H, V, iH, iV, iA, x⟩ y = Nat.card V * Nat.card (orbit H (x - y))) ∧
      Nat.card (orbitRel.Quotient (affineGroup H V) (V × V)) = Nat.card (orbitRel.Quotient H V)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := (h Units3 Field3).2.1 0 0
  have : Nonempty (orbit Units3.{u} (0 - 0 : Field3.{v})) := ⟨⟨_, mem_orbit_self _⟩⟩
  exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne h1

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  exact ⟨⟨Units3, Field3, inferInstance, inferInstance, inferInstance, 0⟩, 0, 1, card_orbit_ne⟩

def source : Registration arena.{u, v} (type_of% @affineGroup_counts.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affineGroup_counts.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affineGroup_counts.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``affineGroup_counts "__information_unit"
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
        letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
        Nat.card (orbit (affineGroup p.1 p.2.1) (p.2.2.2.2.2, y)))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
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

end Counts

namespace Invariants

private abbrev sig : Signature :=
  signature (Σ V : Type v, Σ _ : AddGroup V, V)
    (fun p => p.1) (fun p => p.1)

private def actual : Realization sig.{v} :=
  realize sig.{v} (fun _ p y =>
      letI := p.2.1
      p.2.2 - y)
    (fun e => nomatch e)

/-- A difference that vanishes for every pair. -/
private def rejected : Realization sig.{v} :=
  realize sig.{v} (fun _ p _ => letI := p.2.1; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{v}
  Law r :=
    ∀ (H : Type u) {V : Type v} [Group H] [inst : AddGroup V] [DistribMulAction H V]
        {β : Type w} (f : V × V → β),
      (∀ g ∈ affineGroup H V, ∀ x y, f (g x, g y) = f (x, y)) ↔
        ∃ F : V → β, (∀ (h : H) (d : V), F (h • d) = F d) ∧
          ∀ x y, f (x, y) = F (r.readout () ⟨V, inst, x⟩ y)

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  obtain ⟨F, -, hF⟩ := (h Signs (V := Numbers) fun p => (⟨p.1 = p.2⟩ : ULift.{w} Prop)).1
    fun g _ x y => congrArg ULift.up (propext g.injective.eq_iff)
  have e : ((0 : Numbers.{v}) = 0) = ((0 : Numbers.{v}) = 1) :=
    congrArg ULift.down ((hF 0 0).trans (hF 0 1).symm)
  exact zero_ne_one (congrArg ULift.down (e.mp rfl))

private theorem dependence : ObservationalDependence sig.{v} actual := by
  intro _
  refine ⟨⟨Numbers, inferInstance, 0⟩, 0, 1, fun e => ?_⟩
  have e' : (0 : ℤ) - 0 = 0 - 1 := congrArg ULift.down e
  norm_num at e'

def source : Registration arena.{u, v, w} (type_of% @invariant_iff_difference.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@invariant_iff_difference.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@invariant_iff_difference.{u, v, w}) (Realization sig.{v}) Unit Unit where
  unitName := .str ``invariant_iff_difference "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{v} (fun _ p y =>
        letI := p.2.1
        p.2.2 - y)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
    definition := none
    coordinates := #[1, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body",
        "arg", "body", "body", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Invariants

namespace Generation

private abbrev sig : Signature :=
  signature (Σ H : Type u, Σ V : Type v, Σ _ : Group H, Σ _ : AddGroup V,
    Σ _ : DistribMulAction H V, Σ _ : H, V)
    (fun p => p.2.1) (fun p => p.2.1)

private def actual : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ p w =>
      letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
      p.2.2.2.2.2.1 • w + p.2.2.2.2.2.2)
    (fun e => nomatch e)

/-- Maps that send every point to zero. -/
private def rejected : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ p _ => letI := p.2.2.2.1; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {H : Type u} {V : Type v} [iH : Group H] [iV : AddGroup V] [iA : DistribMulAction H V]
        (c : H) (S : Set H) (g : Equiv.Perm V),
      g ∈ Subgroup.closure ({g : Equiv.Perm V | ∃ a, ∀ w, g w = c • (w - a) + a} ∪
          {g : Equiv.Perm V | ∃ s ∈ S, ∀ w, g w = s • w}) ↔
        ∃ h ∈ Subgroup.closure (insert c S),
          ∃ t ∈ AddSubgroup.closure
            {t : V | ∃ k ∈ Subgroup.closure (insert c S), ∃ a, t = k • (-(c • a) + a)},
          ∀ w, g w = r.readout () ⟨H, V, iH, iV, iA, h, t⟩ w

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, e⟩ := (h (1 : Signs) ∅ (1 : Equiv.Perm Numbers)).1 (Subgroup.one_mem _)
  exact one_ne_zero (congrArg ULift.down (e 1))

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  refine ⟨⟨Signs, Numbers, inferInstance, inferInstance, inferInstance, 1, 0⟩, 0, 1, fun e => ?_⟩
  have e' : (1 : Signs.{u}) • (0 : Numbers.{v}) + 0 = (1 : Signs.{u}) • (1 : Numbers.{v}) + 0 := e
  rw [one_smul, one_smul, add_zero, add_zero] at e'
  exact zero_ne_one (congrArg ULift.down e')

def source : Registration arena.{u, v} (type_of% @mem_closure_recentred.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_closure_recentred.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_closure_recentred.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``mem_closure_recentred "__information_unit"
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
        letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
        p.2.2.2.2.2.1 • w + p.2.2.2.2.2.2)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
    definition := none
    coordinates := #[0, 1, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "body", "arg", "arg", "body", "arg", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Generation

namespace FreeCounts

private abbrev sig : Signature :=
  signature (Σ H : Type u, Σ V : Type v, Σ _ : Group H, Σ _ : AddGroup V,
    Σ _ : DistribMulAction H V, V)
    (fun p => p.2.1) (fun _ => ℕ)

private def actual : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ p y =>
      letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
      Nat.card (orbit (affineGroup p.1 p.2.1) (p.2.2.2.2.2, y)))
    (fun e => nomatch e)

/-- An orbit count that vanishes for every pair. -/
private def rejected : Realization sig.{u, v} :=
  realize sig.{u, v} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v}
  Law r :=
    ∀ {H : Type u} {V : Type v} [iH : Group H] [iV : AddGroup V] [iA : DistribMulAction H V]
        (_ : ∀ (h : H) (v : V), v ≠ 0 → h • v = v → h = 1) [Finite V],
      (∀ x y : V, x ≠ y →
        r.readout () ⟨H, V, iH, iV, iA, x⟩ y = Nat.card V * Nat.card H) ∧
      (∀ x : V, Nat.card (orbit (affineGroup H V) (x, x)) = Nat.card V) ∧
      Nat.card (orbitRel.Quotient (affineGroup H V) (V × V)) =
        1 + (Nat.card V - 1) / Nat.card H ∧
      (Nontrivial V → Nat.card (affineGroup H V) = Nat.card V * Nat.card H)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne ((h free3).1 0 1 zero_ne_one3)

private theorem dependence : ObservationalDependence sig.{u, v} actual := by
  intro _
  exact ⟨⟨Units3, Field3, inferInstance, inferInstance, inferInstance, 0⟩, 0, 1, card_orbit_ne⟩

def source : Registration arena.{u, v} (type_of% @affineGroup_counts_of_free.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affineGroup_counts_of_free.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affineGroup_counts_of_free.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``affineGroup_counts_of_free "__information_unit"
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
        letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1
        Nat.card (orbit (affineGroup p.1 p.2.1) (p.2.2.2.2.2, y)))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FreeCounts

end Reg.D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
