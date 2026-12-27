import D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import Reg.Support.UniverseSingleReadout

/-! Registrations for the doubling theorem: the quotient cell and the two rules are observed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling

open Set
open scoped Pointwise
open _root_.D5.S3.Combinatorics.Polycubes.KeystoneDissection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
  (one_mem_block zero_mem_block mem_double
  notched_nonempty isTiling_notched isTiling_empty not_isTiling_empty)

namespace MemIterateDoubleIff

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ) (fun p => Cell p.1) (fun p => Cell p.1)

private def actual : Realization sig :=
  realize sig (fun _ p x i => x i / 2 ^ p.2) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} {F : Set (Cell d)} {k : ℕ} {x : Cell d},
    x ∈ double^[k] F ↔ r.readout () ⟨d, k⟩ x ∈ F

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h : (1 : Cell 1) ∈ ({0} : Set (Cell 1)) :=
    (law (d := 1) (F := {0}) (k := 0) (x := 1)).2 rfl
  exact one_ne_zero (congrFun h 0)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 1, fun h => ?_⟩
  have h1 : (0 : ℤ) / 2 ^ 0 = 1 / 2 ^ 0 := congrFun h 0
  norm_num at h1

def source : Registration arena (type_of% @mem_iterate_double_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_iterate_double_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_iterate_double_iff) (Realization sig) Unit Unit where
  unitName := .str ``mem_iterate_double_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x i => x i / 2 ^ p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MemIterateDoubleIff

namespace IterateDissectBijOn

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ) (fun p => Set (Set (Cell p.1))) (fun p => Set (Set (Cell p.1)))

private def actual : Realization sig :=
  realize sig (fun _ p τ => dissect^[p.2] τ) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : d ≠ 2) {F : Set (Cell d)}
    (_ : ∀ i, BddBelow ((fun z : Cell d => z i) '' F) ∨ BddAbove ((fun z : Cell d => z i) '' F))
    (k : ℕ), BijOn (r.readout () ⟨d, k⟩) {τ | IsTiling τ F} {τ | IsTiling τ (double^[k] F)}

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (d := 1) (by decide) (F := notched 1) (fun i => Or.inl ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    have := hx.1 i
    dsimp only
    omega⟩) 0).mapsTo (isTiling_notched (one_mem_block 1))
  exact not_isTiling_empty (notched_nonempty one_pos (one_mem_block 1)) h

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨⟨0, 0⟩, ∅, {∅}, (singleton_ne_empty _).symm⟩

def source : Registration arena (type_of% @iterate_dissect_bijOn) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@iterate_dissect_bijOn, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_dissect_bijOn) (Realization sig) Unit Unit where
  unitName := .str ``iterate_dissect_bijOn "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p τ => dissect^[p.2] τ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IterateDissectBijOn

namespace InsertDissectBijOn

private abbrev sig : Signature :=
  signature (Σ d : ℕ, Σ _ : Cell d, Cell d) (fun p => Set (Set (Cell p.1)))
    (fun p => Set (Set (Cell p.1)))

private def actual : Realization sig :=
  realize sig
    (fun _ p τ => insert ((((2 : ℤ) • p.2.1) +ᵥ block p.1) \ {p.2.2}) (dissect τ))
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 0 < d) (_ : d ≠ 2) {F : Set (Cell d)} (_ : F.Finite)
    {z₀ y : Cell d} (_ : z₀ ∈ F) (_ : y ∈ ((2 : ℤ) • z₀) +ᵥ block d),
    BijOn (r.readout () ⟨d, z₀, y⟩)
      {τ | IsTiling τ (F \ {z₀})} {τ | IsTiling τ (double F \ {y})}

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (d := 1) one_pos (by decide) (F := {0}) (finite_singleton 0) (z₀ := 0) (y := 0)
    rfl ⟨0, zero_mem_block 1, by rw [smul_zero]; exact zero_vadd _ _⟩).mapsTo (x := ∅) (by
      rw [mem_ofPred_eq, sdiff_self]
      exact isTiling_empty)
  refine not_isTiling_empty (R := double {0} \ {0})
    ⟨1, mem_double.2 ?_, fun h => one_ne_zero (congrFun h 0)⟩ h
  exact funext fun _ => by norm_num

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 0, 0⟩, ∅, {(1 : Cell 1) +ᵥ notched 0}, fun h => ?_⟩
  have h : insert ((((2 : ℤ) • (0 : Cell 1)) +ᵥ block 1) \ {0}) (dissect ∅) =
    insert ((((2 : ℤ) • (0 : Cell 1)) +ᵥ block 1) \ {0}) (dissect {(1 : Cell 1) +ᵥ notched 0}) := h
  have h1 : (((2 : ℤ) • (1 : Cell 1) + 1) +ᵥ notched (0 : Cell 1)) ∈
      insert ((((2 : ℤ) • (0 : Cell 1)) +ᵥ block 1) \ {0}) (dissect ∅) :=
    h ▸ mem_insert_of_mem _ ⟨1, 0, zero_mem_block 1, rfl, Or.inl rfl⟩
  rcases h1 with h1 | ⟨_, _, _, h1, _⟩
  · obtain ⟨x, hx⟩ := notched_nonempty one_pos (zero_mem_block 1)
    have h2 := h1 ▸ vadd_mem_vadd_set (a := (2 : ℤ) • (1 : Cell 1) + 1) hx
    obtain ⟨y, hy, he⟩ := h2.1
    have h3 : (2 : ℤ) * 0 + y 0 = 2 * 1 + 1 + x 0 := congrFun he 0
    have h4 := hy 0
    have h5 := hx.1 0
    omega
  · exact h1

def source : Registration arena (type_of% @insert_dissect_bijOn) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@insert_dissect_bijOn, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@insert_dissect_bijOn) (Realization sig) Unit Unit where
  unitName := .str ``insert_dissect_bijOn "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig
    (fun _ p τ => insert ((((2 : ℤ) • p.2.1) +ᵥ block p.1) \ {p.2.2}) (dissect τ))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
    definition := none
    coordinates := #[0, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InsertDissectBijOn

end Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
