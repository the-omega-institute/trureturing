import D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
import D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the keystone rule: the rule itself and the doubled chair are observed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs

open Set
open scoped Pointwise
open _root_.D5.S3.Combinatorics.Polycubes.KeystoneDissection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

/-- The chair `K_o` has a cell. -/
theorem notched_nonempty {d : ℕ} (hd : 0 < d) {o : Cell d} (ho : o ∈ block d) :
    (notched o).Nonempty := by
  refine ⟨fun i => 1 - o i, fun i => ?_, fun h => ?_⟩
  · have := ho i
    dsimp only
    omega
  · have h1 := congrFun h ⟨0, hd⟩
    omega

theorem isTiling_empty {d : ℕ} : IsTiling ∅ (∅ : Set (Cell d)) :=
  ⟨fun _ h => h.elim, pairwiseDisjoint_empty, sUnion_empty⟩

theorem isTiling_notched {d : ℕ} {o : Cell d} (ho : o ∈ block d) :
    IsTiling {notched o} (notched o) := by
  refine ⟨?_, pairwiseDisjoint_singleton _ _, sUnion_singleton _⟩
  rintro _ rfl
  exact ⟨0, o, ho, (zero_vadd _ _).symm⟩

theorem not_isTiling_empty {d : ℕ} {R : Set (Cell d)} (hR : R.Nonempty) : ¬ IsTiling ∅ R := by
  intro h
  have h1 := h.cover
  rw [sUnion_empty] at h1
  exact hR.ne_empty h1.symm

theorem mem_double {d : ℕ} {F : Set (Cell d)} {x : Cell d} :
    x ∈ double F ↔ (fun i => x i / 2) ∈ F := by
  simpa only [Function.iterate_one, pow_one] using mem_iterate_double_iff (F := F) (k := 1) (x := x)

theorem double_nonempty {d : ℕ} {F : Set (Cell d)} (hF : F.Nonempty) : (double F).Nonempty := by
  obtain ⟨z, hz⟩ := hF
  refine ⟨fun i => 2 * z i, mem_double.2 ?_⟩
  convert hz using 1
  funext i
  omega

theorem one_mem_block (d : ℕ) : (1 : Cell d) ∈ block d := fun _ => Or.inr rfl

theorem zero_mem_block (d : ℕ) : (0 : Cell d) ∈ block d := fun _ => Or.inl rfl

theorem zero_mem_notched : (0 : Cell 1) ∈ notched (1 : Cell 1) :=
  ⟨zero_mem_block 1, fun h => zero_ne_one (congrFun h 0)⟩

theorem zero_notMem_notched : (0 : Cell 1) ∉ notched (0 : Cell 1) := fun h => h.2 rfl

theorem dissect_nonempty {d : ℕ} (w : Cell d) {o : Cell d} (ho : o ∈ block d) :
    (dissect {w +ᵥ notched o}).Nonempty := ⟨_, w, o, ho, rfl, Or.inl rfl⟩

namespace DissectBijOnEvenBlocks

private abbrev sig : Signature :=
  signature ℕ (fun d => Set (Set (Cell d))) (fun d => Set (Set (Cell d)))

private def actual : Realization sig :=
  realize sig (fun _ _ τ => dissect τ) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (F : Set (Cell d)), BijOn (r.readout () d) {τ | IsTiling τ F}
    {τ | IsTiling τ (double F) ∧ ∀ z ∈ F, ∃ T ∈ τ, T ⊆ ((2 : ℤ) • z) +ᵥ block d}

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (notched (1 : Cell 1))).mapsTo (isTiling_notched (one_mem_block 1))
  exact not_isTiling_empty (double_nonempty (notched_nonempty one_pos (one_mem_block 1))) h.1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨1, ∅, {(0 : Cell 1) +ᵥ notched 1}, fun h => ?_⟩
  have h : dissect (∅ : Set (Set (Cell 1))) = dissect {(0 : Cell 1) +ᵥ notched 1} := h
  obtain ⟨T, hT⟩ := dissect_nonempty (0 : Cell 1) (one_mem_block 1)
  rw [← h] at hT
  obtain ⟨_, _, _, h1, _⟩ := hT
  exact h1

def source : Registration arena (type_of% @dissect_bijOn_evenBlocks) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dissect_bijOn_evenBlocks, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dissect_bijOn_evenBlocks) (Realization sig) Unit Unit where
  unitName := .str ``dissect_bijOn_evenBlocks "__information_unit"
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
  readout := some (realize sig (fun _ _ τ => dissect τ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DissectBijOnEvenBlocks

namespace IsTilingDoubleVaddNotchedIff

private abbrev sig : Signature :=
  signature (Σ d : ℕ, Cell d) (fun p => Cell p.1) (fun p => Set (Cell p.1))

private def actual : Realization sig :=
  realize sig (fun _ p o => double (p.2 +ᵥ notched o)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {d : ℕ} (_ : 0 < d) (w : Cell d) {o : Cell d} (_ : o ∈ block d)
    {τ : Set (Set (Cell d))},
    (IsTiling τ (r.readout () ⟨d, w⟩ o) ↔ τ = dissect {w +ᵥ notched o}) ∧
      dissect {w +ᵥ notched o} = insert (((2 : ℤ) • w + 1) +ᵥ notched o)
        ((fun e => ((2 : ℤ) • (w + e)) +ᵥ notched (1 - e)) '' (block d \ {o}))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law one_pos (0 : Cell 1) (one_mem_block 1)).1.1 isTiling_empty
  exact (dissect_nonempty (0 : Cell 1) (one_mem_block 1)).ne_empty h.symm

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 1, fun h => ?_⟩
  have h : double ((0 : Cell 1) +ᵥ notched (0 : Cell 1)) =
    double ((0 : Cell 1) +ᵥ notched (1 : Cell 1)) := h
  rw [zero_vadd, zero_vadd] at h
  have h1 : (0 : Cell 1) ∈ double (notched (0 : Cell 1)) := h ▸ mem_double.2 zero_mem_notched
  exact zero_notMem_notched (mem_double.1 h1)

def source : Registration arena (type_of% @isTiling_double_vadd_notched_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isTiling_double_vadd_notched_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isTiling_double_vadd_notched_iff) (Realization sig) Unit Unit where
  unitName := .str ``isTiling_double_vadd_notched_iff "__information_unit"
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
  readout := some (realize sig (fun _ p o => double (p.2 +ᵥ notched o)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsTilingDoubleVaddNotchedIff

end Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
