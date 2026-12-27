import D5.S3.Combinatorics.Polycubes.KeystoneDissection.ChairAddresses
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the addresses of the three-dimensional chair: one piece is observed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.ChairAddresses

open Set
open scoped Pointwise
open _root_.D5.S3.Combinatorics.Polycubes.KeystoneDissection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open ChairTelescopingAddresses (Digit Point Digits octant step place leafPoint valid decode)

namespace IsTilingCellIff

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, Digit) (fun p => Fin p.1 → Digit) (fun _ => Set (Cell 3))

private def actual : Realization sig :=
  realize sig
    (fun _ q w =>
    {p : Point | ∃ path : Digits q.1,
      valid q.1 q.2 path ∧ Fin.init path = w ∧ decode q.1 q.2 path = p})
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ (n : ℕ) (notch : Digit) {τ : Set (Set (Cell 3))},
    IsTiling τ {p : Point | ChairTelescopingAddresses.cell (2 ^ n) notch p} ↔
      τ = range fun w : Fin n → Digit => r.readout () ⟨n, notch⟩ w

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law 0 fun _ => true).2 rfl
  have h1 : (0 : Cell 3) ∈ {p : Point | ChairTelescopingAddresses.cell (2 ^ 0) (fun _ => true) p} :=
    ⟨fun _ => ⟨le_rfl, by norm_num⟩, fun h => by simpa [octant] using congrFun h 0⟩
  rw [← h.cover] at h1
  obtain ⟨_, ⟨w, rfl⟩, h2⟩ := h1
  exact h2

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, fun _ => true⟩, fun _ _ => false, fun _ _ => true, fun h => ?_⟩
  have h1 : (0 : Cell 3) ∈ {p : Point | ∃ path : Digits 1, valid 1 (fun _ => true) path ∧
      Fin.init path = (fun _ _ => false) ∧ decode 1 (fun _ => true) path = p} := by
    refine ⟨fun _ _ => false, fun h => ?_, rfl, ?_⟩
    · simpa [step, ChairTelescopingAddresses.tail, funext_iff] using congrFun h 0
    · funext i
      simp [decode, place, leafPoint, ChairTelescopingAddresses.tail, funext_iff]
  have h : {p : Point | ∃ path : Digits 1, valid 1 (fun _ => true) path ∧
      Fin.init path = (fun _ _ => false) ∧ decode 1 (fun _ => true) path = p} =
    {p : Point | ∃ path : Digits 1, valid 1 (fun _ => true) path ∧
      Fin.init path = (fun _ _ => true) ∧ decode 1 (fun _ => true) path = p} := h
  rw [h] at h1
  obtain ⟨path, -, h2, h3⟩ := h1
  have h4 : path 0 = fun _ => true := congrFun h2 0
  have h5 := congrFun h3 0
  simp only [decode, place, h4, ite_true, leafPoint] at h5
  split_ifs at h5 <;> norm_num at h5

def source : Registration arena (type_of% @isTiling_cell_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isTiling_cell_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isTiling_cell_iff) (Realization sig) Unit Unit where
  unitName := .str ``isTiling_cell_iff "__information_unit"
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
    (fun _ q w =>
    {p : Point | ∃ path : Digits q.1,
      valid q.1 q.2 path ∧ Fin.init path = w ∧ decode q.1 q.2 path = p})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.ChairAddresses
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsTilingCellIff

namespace IsTilingBareChairIff

private abbrev sig : Signature :=
  signature Unit (fun _ => Fin 8) (fun _ => Set (Cell 3))

private def actual : Realization sig :=
  realize sig
    (fun _ _ i => {p : Cell 3 | ∃ u, BareChair.cell 1 u ∧
    BareChair.place 1 i u = ChairTelescopingAddresses.tuple p})
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {τ : Set (Set (Cell 3))},
    IsTiling τ {p : Cell 3 | BareChair.cell 2 (ChairTelescopingAddresses.tuple p)} ↔
      τ = range fun i : Fin 8 => r.readout () () i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law.2 rfl
  have h1 : (0 : Cell 3) ∈ {p : Cell 3 | BareChair.cell 2 (ChairTelescopingAddresses.tuple p)} := by
    simp [BareChair.cell, ChairTelescopingAddresses.tuple]
  rw [← h.cover] at h1
  obtain ⟨_, ⟨w, rfl⟩, h2⟩ := h1
  exact h2

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 7, fun h => ?_⟩
  have h1 : (0 : Cell 3) ∈ {p : Cell 3 | ∃ u, BareChair.cell 1 u ∧
      BareChair.place 1 0 u = ChairTelescopingAddresses.tuple p} :=
    ⟨0, by simp [BareChair.cell], by simp [BareChair.place, ChairTelescopingAddresses.tuple]⟩
  have h : {p : Cell 3 | ∃ u, BareChair.cell 1 u ∧
      BareChair.place 1 0 u = ChairTelescopingAddresses.tuple p} =
    {p : Cell 3 | ∃ u, BareChair.cell 1 u ∧
      BareChair.place 1 7 u = ChairTelescopingAddresses.tuple p} := h
  rw [h] at h1
  obtain ⟨u, h2, h3⟩ := h1
  have h4 : 1 + u.1 = (0 : ℤ) := congrArg Prod.fst h3
  have h5 := h2.1
  omega

def source : Registration arena (type_of% @isTiling_bareChair_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isTiling_bareChair_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isTiling_bareChair_iff) (Realization sig) Unit Unit where
  unitName := .str ``isTiling_bareChair_iff "__information_unit"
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
    (fun _ _ i => {p : Cell 3 | ∃ u, BareChair.cell 1 u ∧
    BareChair.place 1 i u = ChairTelescopingAddresses.tuple p})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.KeystoneDissection.ChairAddresses
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsTilingBareChairIff

end Reg.D5.S3.Combinatorics.Polycubes.KeystoneDissection.ChairAddresses
