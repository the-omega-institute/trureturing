import D5.S3.ObserverMemory.CellNetworks.SymmetryCounts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The Gray code, and the number of cells of a product of cycles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ObserverMemory.CellNetworks.SymmetryCounts

open Equiv
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.ObserverMemory.CellNetworks.Symmetries
open _root_.D5.S3.ObserverMemory.CellNetworks.DirectionCouplings
open _root_.D5.S3.ObserverMemory.CellNetworks.SymmetryCounts
open _root_.D5.S3.Combinatorics.Graph.CartesianProduct.CycleLineAutomorphisms

universe u

namespace GrayIsomorphism

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, ι → ℕ)
    (fun p => Torus p.2)
    (fun p => Torus (splitLength p.2))

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => gray p.2 a)
    (fun e => nomatch e)

/-- The Gray code is declared to send all points to the origin. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {ι : Type u} [DecidableEq ι] [Finite ι] {L : ι → ℕ} (s : ι → Perm (ZMod 3)),
    (∀ x y : Torus L, (torusGraph (splitLength L)).Adj (F.readout () ⟨ι, L⟩ x) (gray L y) ↔
      (torusGraph L).Adj x y) ∧
    ∀ x y : Torus L, (torusGraph L).Adj x y →
      (directionNetwork (splitLength L) (splitCoupling L s)).label (gray L x) (gray L y) =
        (directionNetwork L s).label x y

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (ι := PUnit) (L := fun _ => 2) 1).1
  let v : Torus fun _ : PUnit.{u + 1} => 2 := unit _ PUnit.unit
  have h1 : (torusGraph fun _ : PUnit.{u + 1} => 2).Adj 0 v := by
    rw [torusGraph, SimpleGraph.addCayley_adj']
    refine ⟨fun h0 => ?_, v, ⟨PUnit.unit, rfl⟩, Or.inl (zero_add v)⟩
    exact absurd (congrFun h0 PUnit.unit : (0 : ZMod 2) = 1) (by decide)
  exact (torusGraph _).loopless.irrefl v ((h v v).1 ((h 0 v).2 h1))

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit, fun _ => 2⟩, 0, 1, fun h => ?_⟩
  have h1 := congrFun ((gray fun _ : PUnit.{u + 1} => 2).injective h) PUnit.unit
  exact absurd (h1 : (0 : ZMod 2) = 1) (by decide)

noncomputable def source : Registration arena.{u} (type_of% @gray_isomorphism.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gray_isomorphism.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gray_isomorphism.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``gray_isomorphism "__information_unit"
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
    (realize signature (fun _ p a => gray p.2 a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.SymmetryCounts
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "fn", "arg",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GrayIsomorphism

namespace CardSymmetries

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type u, Fintype ι)
    (fun p => p.1 → ℕ)
    (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => @Finset.prod p.1 ℕ _ (@Finset.univ p.1 p.2) fun e => a e)
    (fun e => nomatch e)

/-- Every product of cycles is declared to be empty. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {ι : Type u} [DecidableEq ι] [i : Fintype ι] {L : ι → ℕ} (_ : ∀ e, 2 ≤ L e)
    (s : ι → Perm (ZMod 3)) [Decidable (∀ e, Perm.sign (s e) = -1 → Even (L e))],
    Nat.card (directionNetwork L s).symmetries =
      F.readout () ⟨ι, i⟩ L * 2 ^ Nat.card {i // 3 ≤ splitLength L i} *
        Nat.card {P : Perm (ι ⊕ {e : ι // L e = 4}) //
          ∃ δ, IsCompatible (splitLength L) (splitCoupling L s) P δ} *
          if ∀ e, Perm.sign (s e) = -1 → Even (L e) then 3 else 1

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  classical
  have h := law (L := fun _ : PUnit.{u + 1} => 2) (fun _ => le_rfl) 1
  have h0 : Nat.card (directionNetwork (fun _ : PUnit.{u + 1} => 2) 1).symmetries = 0 :=
    h.trans (by change 0 * _ * _ * _ = 0; simp only [zero_mul])
  have : Finite (Relabelling 3 (Torus fun _ : PUnit.{u + 1} => 2)) :=
    have : Finite (Torus fun _ : PUnit.{u + 1} => 2) :=
      inferInstanceAs (Finite (PUnit → ZMod 2))
    Finite.of_injective (fun g => (g.cells, g.axes)) fun g g' h =>
      Relabelling.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Nat.card_pos.ne' h0

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit, inferInstance⟩, fun _ => 1, fun _ => 2, ?_⟩
  change (∏ _ : PUnit.{u + 1}, 1) ≠ ∏ _ : PUnit.{u + 1}, 2
  simp

noncomputable def source : Registration arena.{u} (type_of% @card_symmetries.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_symmetries.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_symmetries.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``card_symmetries "__information_unit"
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
    (realize signature (fun _ p a => @Finset.prod p.1 ℕ _ (@Finset.univ p.1 p.2) fun e => a e)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.SymmetryCounts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn",
        "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CardSymmetries

end Reg.D5.S3.ObserverMemory.CellNetworks.SymmetryCounts
