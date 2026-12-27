import D5.S1.Dynamics.Symbolic.BlockInflation.ShiftUnions
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Int.Order.Units
import Reg.Support.UniverseSingleReadout

/-! Observation of unions of translates in the scale laws of set sums. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.ShiftUnions

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ShiftUnions
open scoped Pointwise

universe u

private theorem dependence_of_univ {ι : Type u}
    (h : translateUnion ({0} : Set (ι → ℤ)) ∅ = translateUnion {0} Set.univ) : False := by
  have h1 : (0 : ι → ℤ) ∈ translateUnion {0} Set.univ := ⟨0, trivial, 0, rfl, add_zero 0⟩
  rw [← h] at h1
  obtain ⟨x, hx, -⟩ := h1
  exact hx

namespace Inclusion

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Set (ι → ℤ)) (fun p => Set (p.1 → ℤ)) (fun p => Set (p.1 → ℤ))

private noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ p X => translateUnion p.2 X)
    (fun e => nomatch e)

/-- Every union of translates is replaced by the whole lattice. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law T := ∀ {ι : Type u} {b : ℕ} (N X : Set (ι → ℤ)) (_ : 1 ≤ b),
    inflateSet b (T.readout () ⟨ι, N⟩ X) ⊆ (translateUnion N)^[b] (inflateSet b X)

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := law (ι := PUnit.{u + 1}) (b := 1) ∅ ∅ le_rfl (Set.mem_univ (0 : PUnit.{u + 1} → ℤ))
  obtain ⟨x, hx, -⟩ : (0 : PUnit.{u + 1} → ℤ) ∈ translateUnion ∅ (inflateSet 1 ∅) := h
  exact hx

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  exact ⟨⟨PUnit.{u + 1}, {0}⟩, (∅ : Set (PUnit.{u + 1} → ℤ)), (Set.univ : Set (PUnit.{u + 1} →
      ℤ)), dependence_of_univ⟩

noncomputable def source : Registration arena.{u}
    (type_of% @inflate_translateUnion_subset.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inflate_translateUnion_subset, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inflate_translateUnion_subset.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``inflate_translateUnion_subset "__information_unit"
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
  readout := some
    (realize signature
      (fun _ p X => translateUnion p.2 X)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.ShiftUnions
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Inclusion

namespace Boxes

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Set (ι → ℤ)) (fun p => Set (p.1 → ℤ)) (fun p => Set (p.1 → ℤ))

private noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ p X => translateUnion p.2 X)
    (fun e => nomatch e)

/-- Every step is replaced by the identity. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ X => X) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law T := ∀ {ι : Type u} {b : ℕ} [Finite ι] (N : Set (ι → ℤ)) (_ : 2 ≤ b),
    SetScaleLaw (T.readout () ⟨ι, N⟩) b ↔ N = ∅ ∨ ∃ J : ι → Set ℤ,
      (∀ i, (J i).Nonempty) ∧ (∀ i, (J i).OrdConnected) ∧ N = Set.univ.pi J

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (ι := PUnit.{u + 1}) (b := 2) {v | v PUnit.unit = 0 ∨ v PUnit.unit = 2} le_rfl).1
    fun _ => rfl
  have h0 : (fun _ => 0 : PUnit.{u + 1}
      → ℤ) ∈ {v : PUnit.{u + 1} → ℤ | v PUnit.unit = 0 ∨ v PUnit.unit = 2} :=
    Or.inl rfl
  have h2 : (fun _ => 2 : PUnit.{u + 1}
      → ℤ) ∈ {v : PUnit.{u + 1} → ℤ | v PUnit.unit = 0 ∨ v PUnit.unit = 2} :=
    Or.inr rfl
  rcases h with h | ⟨J, -, hJ, h⟩
  · rw [h] at h0
    exact h0
  · rw [h] at h0 h2
    have h1 : (fun _ => 1 : PUnit.{u + 1} → ℤ) ∈ Set.univ.pi J := fun i _ =>
      (hJ i).out (h0 i trivial) (h2 i trivial) ⟨zero_le_one, one_le_two⟩
    rw [← h] at h1
    rcases h1 with h1 | h1 <;> exact absurd h1 (by norm_num)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  exact ⟨⟨PUnit.{u + 1}, {0}⟩, (∅ : Set (PUnit.{u + 1} → ℤ)), (Set.univ : Set (PUnit.{u + 1} →
      ℤ)), dependence_of_univ⟩

noncomputable def source : Registration arena.{u} (type_of% @scaleLaw_translateUnion_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleLaw_translateUnion_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleLaw_translateUnion_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``scaleLaw_translateUnion_iff "__information_unit"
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
  readout := some
    (realize signature
      (fun _ p X => translateUnion p.2 X)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.ShiftUnions
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Boxes

namespace Symmetric

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type u) (fun ι => Set (ι → ℤ) → Set (ι → ℤ)) (fun ι => Set (ι → ℤ))

private noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ _ F => F {0})
    (fun e => nomatch e)

/-- The image of the origin is replaced by the empty set: no bound on the radius. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law T := ∀ {ι : Type u} {b : ℕ} [Finite ι] {F : Set (ι → ℤ) → Set (ι → ℤ)}
    (_ : ∀ p X, F ((· + p) '' X) = (· + p) '' F X)
    (_ : ∀ S : Set (Set (ι → ℤ)), F (⋃₀ S) = ⋃ X ∈ S, F X)
    (_ : ∀ π ε X, F (signedPerm π ε '' X) = signedPerm π ε '' F X)
    (_ : T.readout () ι F ⊆ Set.Icc (-1) 1) (_ : 2 ≤ b),
    SetScaleLaw F b ↔ (F = fun _ => ∅) ∨ F = id ∨ F = fun X => X + Set.Icc (-1) 1

/-- Every nonempty set is sent to the whole lattice. -/
private def fill (ι : Type u) (X : Set (ι → ℤ)) : Set (ι → ℤ) := {_v | X.Nonempty}

private theorem fill_scaleLaw (ι : Type u) : SetScaleLaw (fill ι) 2 := by
  intro (X : Set (ι → ℤ))
  have h : ∀ v, v ∈ fill ι (inflateSet 2 X) ↔ X.Nonempty := fun v =>
    ⟨fun ⟨w, hw⟩ => ⟨_, hw⟩, fun ⟨x, hx⟩ =>
      let ⟨w, hw⟩ := IsBlockLattice.exists_div_eq x 2 one_le_two
      ⟨w, show w / ((2 : ℕ) : ι → ℤ) ∈ X from hw ▸ hx⟩⟩
  exact Set.ext fun v => ⟨fun ⟨w, hw⟩ => (h w).1 hw, fun hv => ⟨v, (h v).2 hv⟩⟩

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (ι := PUnit.{u + 1}) (b := 2) (F := fill PUnit.{u + 1})
    (fun p X => Set.ext fun v => ⟨fun ⟨_, x, hx, _⟩ => ⟨v - p, ⟨x, hx⟩, sub_add_cancel v p⟩,
      fun ⟨_, ⟨x, hx⟩, _⟩ => ⟨_, x, hx, rfl⟩⟩)
    (fun S => Set.ext fun v => ⟨fun ⟨x, X, hX, hx⟩ => Set.mem_biUnion hX ⟨x, hx⟩, fun hv =>
      let ⟨X, hX, x, hx⟩ := Set.mem_iUnion₂.1 hv
      ⟨x, X, hX, hx⟩⟩)
    (fun π ε X => Set.ext fun v => ⟨fun ⟨_, x, hx, _⟩ =>
      ⟨fun i => ε (π.symm i) * v (π.symm i), ⟨x, hx⟩, funext fun i => by
        rw [signedPerm, π.symm_apply_apply, ← mul_assoc, Int.units_coe_mul_self, one_mul]⟩,
      fun ⟨_, ⟨x, hx⟩, _⟩ => ⟨_, x, hx, rfl⟩⟩)
    (Set.empty_subset _) le_rfl).1 (fill_scaleLaw PUnit.{u + 1})
  have h5 : (fun _ => 5 : PUnit.{u + 1} → ℤ) ∈ fill PUnit.{u + 1} {0} := ⟨0, rfl⟩
  rcases h with h | h | h <;> rw [h] at h5
  · exact h5
  · exact absurd (congrFun h5 PUnit.unit) (by norm_num)
  · obtain ⟨x, rfl, n, hn, hxn⟩ := h5
    have h1 : n PUnit.unit ≤ 1 := hn.2 PUnit.unit
    have h2 : (0 : ℤ) + n PUnit.unit = 5 := congrFun hxn PUnit.unit
    omega

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨PUnit.{u + 1}, (id : Set (PUnit.{u + 1} → ℤ) → Set (PUnit.{u + 1} → ℤ)), fun _ => ∅,
      fun h => ?_⟩
  have h1 : ({0} : Set (PUnit.{u + 1} → ℤ)) = ∅ := h
  exact Set.singleton_ne_empty 0 h1

noncomputable def source : Registration arena.{u} (type_of% @scaleLaw_symmetric_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaleLaw_symmetric_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaleLaw_symmetric_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``scaleLaw_symmetric_iff "__information_unit"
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
  readout := some
    (realize signature
      (fun _ _ F => F {0})
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.ShiftUnions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Symmetric

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.ShiftUnions
