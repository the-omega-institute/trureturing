import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout

/-! Observe arc counts, vertex weights, and underlying simple graphs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14 DDMOGSparsest24
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private theorem empty_edgeCount : edgeCount (⊥ : Digraph (Fin 24)) = 0 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  simp

namespace three_mul_card_le_two_mul_edgeCount

private abbrev Params := Σ V : Type, Fintype V

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params (fun p => Digraph p.1) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p D => @edgeCount p.1 p.2 D) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type} [Fintype V] (D : Digraph V) (f : V → ℤ),
    Std.Asymm D.Adj → IsDDMLabeling D f →
    (∀ v, 0 < D.toSimpleGraphInclusive.degree v) →
    let m := R.readout () ⟨V, inferInstance⟩ D
    3 * Fintype.card V ≤ 2 * m ∧
      (3 * Fintype.card V = 2 * m ↔ D.toSimpleGraphInclusive.IsRegularOfDegree 3)

private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  obtain ⟨D, f, ha, hc, hl, _⟩ := connectedArcCounts24_isLeast.1
  classical
  have hd (v : Fin 24) : 0 < D.toSimpleGraphInclusive.degree v :=
    (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr (hc.preconnected.exists_adj_of_nontrivial v)
  have hle := (h D f ha hl hd).1
  change 3 * Fintype.card (Fin 24) ≤ 2 * 0 at hle
  simp at hle

private theorem actual_dependence : ObservationalDependence signature actual := by
  obtain ⟨D, _, _, _, _, hD⟩ := connectedArcCounts24_isLeast.1
  intro i
  cases i
  refine ⟨⟨Fin 24, inferInstance⟩, D, ⊥, ?_⟩
  change edgeCount D ≠ edgeCount (⊥ : Digraph (Fin 24))
  change edgeCount D = 36 at hD
  rw [hD, empty_edgeCount]
  decide

def family : Registration arena (type_of% @DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount, zero, zero_rejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p D => @edgeCount p.1 p.2 D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end three_mul_card_le_two_mul_edgeCount

namespace connectedArcCounts24_isLeast

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Digraph (Fin 24)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ D => edgeCount D) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let count := R.readout () ()
    IsLeast {m : ℕ | ∃ (D : Digraph (Fin 24)) (f : Fin 24 → ℤ),
      Std.Asymm D.Adj ∧ D.toSimpleGraphInclusive.Connected ∧
        IsDDMLabeling D f ∧ count D = m} 36

private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  obtain ⟨_, _, _, _, _, hm⟩ := h.1
  exact (by decide : (0 : ℕ) ≠ 36) hm

private theorem actual_dependence : ObservationalDependence signature actual := by
  obtain ⟨D, _, _, _, _, hD⟩ := DDMOGSparsest24.connectedArcCounts24_isLeast.1
  intro i
  cases i
  refine ⟨(), D, ⊥, ?_⟩
  change edgeCount D ≠ edgeCount (⊥ : Digraph (Fin 24))
  change edgeCount D = 36 at hD
  rw [hD, empty_edgeCount]
  decide

def family : Registration arena (type_of% @DDMOGSparsest24.connectedArcCounts24_isLeast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨DDMOGSparsest24.connectedArcCounts24_isLeast, zero, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual zero zero_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@DDMOGSparsest24.connectedArcCounts24_isLeast) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.connectedArcCounts24_isLeast.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.connectedArcCounts24_isLeast.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ D => edgeCount D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end connectedArcCounts24_isLeast

private def singleArc : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

private theorem singleArc_asymm : Std.Asymm singleArc.Adj := by
  apply asymm_def.mpr
  intro u v huv hvu
  exact (by decide : (0 : Fin 2) ≠ 1) (huv.1.symm.trans hvu.2)

namespace weight_eq_zero

private abbrev Params := Σ V : Type, Σ _ : Fintype V, Σ _ : Digraph V, (V → ℤ)

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params (fun p => p.1) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ p v => @weight p.1 p.2.1 p.2.2.1 p.2.2.2 v) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type} [Fintype V] {D : Digraph V} {f : V → ℤ},
    IsDDMLabeling D f → ∀ v : V, R.readout () ⟨V, inferInstance, D, f⟩ v = 0

private theorem one_rejected : ¬ arena.Law one := by
  intro h
  obtain ⟨D, f, _, _, hl, _⟩ := connectedArcCounts24_isLeast.1
  exact (by decide : (1 : ℤ) ≠ 0) (h hl (0 : Fin 24))

open Classical in
private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨Fin 2, inferInstance, singleArc, fun _ => 1⟩, 0, 1, ?_⟩
  change weight singleArc (fun _ => 1) 0 ≠ weight singleArc (fun _ => 1) 1
  simp [weight, singleArc]

def family : Registration arena (type_of% @DDMOGSparsest24.weight_eq_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@DDMOGSparsest24.weight_eq_zero, one, one_rejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual one one_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@DDMOGSparsest24.weight_eq_zero) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.weight_eq_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.weight_eq_zero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => @weight p.1 p.2.1 p.2.2.1 p.2.2.2 v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end weight_eq_zero

namespace underlying_adj_iff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Type Digraph SimpleGraph

private def actual : Realization signature :=
  realize signature (fun _ _ D => D.toSimpleGraphInclusive) (fun e => nomatch e)

private def empty : Realization signature :=
  realize signature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type} {D : Digraph V}, Std.Asymm D.Adj → ∀ u v : V,
    (R.readout () V D).Adj u v ↔ D.Adj u v ∨ D.Adj v u

private theorem empty_rejected : ¬ arena.Law empty := by
  intro h
  have hedge : singleArc.Adj 0 1 := ⟨rfl, rfl⟩
  have hbot : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 :=
    (h singleArc_asymm 0 1).mpr (Or.inl hedge)
  exact hbot

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨Fin 2, singleArc, ⊥, ?_⟩
  change singleArc.toSimpleGraphInclusive ≠ (⊥ : Digraph (Fin 2)).toSimpleGraphInclusive
  intro h
  have hedge : singleArc.Adj 0 1 := ⟨rfl, rfl⟩
  have hadj := (DDMOGSparsest24.underlying_adj_iff singleArc_asymm 0 1).mpr (Or.inl hedge)
  rw [h] at hadj
  have hbot : Std.Asymm (⊥ : Digraph (Fin 2)).Adj :=
    asymm_def.mpr (fun _ _ h => False.elim h)
  exact (DDMOGSparsest24.underlying_adj_iff hbot 0 1).mp hadj |>.elim id id

def family : Registration arena (type_of% @DDMOGSparsest24.underlying_adj_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@DDMOGSparsest24.underlying_adj_iff, empty, empty_rejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual empty empty_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@DDMOGSparsest24.underlying_adj_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.underlying_adj_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.underlying_adj_iff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ D => D.toSimpleGraphInclusive) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end underlying_adj_iff


namespace three_le_degree

private abbrev Params := Σ V : Type, Σ _ : Fintype V, Digraph V

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params (fun p => p.1) (fun _ => ℕ)

open Classical in
private def actual : Realization signature :=
  realize signature (fun _ p v => letI : Fintype p.1 := p.2.1; p.2.2.toSimpleGraphInclusive.degree v) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type} [Fintype V] {D : Digraph V} {f : V → ℤ},
    Std.Asymm D.Adj → (∀ v, 0 < f v) → Function.Injective f →
      ∀ v : V, 0 < D.toSimpleGraphInclusive.degree v → weight D f v = 0 →
        3 ≤ R.readout () ⟨V, inferInstance, D⟩ v

open Classical in
private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  obtain ⟨D, f, ha, hc, hl, _⟩ := connectedArcCounts24_isLeast.1
  have hpos (v : Fin 24) : 0 < f v := by
    have hv := (hl.1.mapsTo (Set.mem_univ v)).1
    omega
  have hinj : Function.Injective f := fun _ _ h => hl.1.injOn (Set.mem_univ _) (Set.mem_univ _) h
  have hd := hc.preconnected.degree_pos_of_nontrivial (0 : Fin 24)
  exact (by decide : ¬ (3 : ℕ) ≤ 0) (h ha hpos hinj 0 hd (DDMOGSparsest24.weight_eq_zero hl 0))

open Classical in
private theorem actual_dependence : ObservationalDependence signature actual := by
  let D : Digraph (Fin 3) := ⟨fun u v => u = 0 ∧ v = 1⟩
  have ha : Std.Asymm D.Adj := by
    apply asymm_def.mpr
    intro u v huv hvu
    exact (by decide : (0 : Fin 3) ≠ 1) (huv.1.symm.trans hvu.2)
  intro i
  cases i
  refine ⟨⟨Fin 3, inferInstance, D⟩, 0, 2, ?_⟩
  change D.toSimpleGraphInclusive.degree 0 ≠ D.toSimpleGraphInclusive.degree 2
  have hpos : 0 < D.toSimpleGraphInclusive.degree 0 :=
    (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr
      ⟨1, (DDMOGSparsest24.underlying_adj_iff ha 0 1).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  have hzero : D.toSimpleGraphInclusive.degree 2 = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨v, hv⟩ := (SimpleGraph.degree_pos_iff_exists_adj _ _).mp h
    rcases (DDMOGSparsest24.underlying_adj_iff ha 2 v).mp hv with h | h
    · exact (by decide : (2 : Fin 3) ≠ 0) h.1
    · exact (by decide : (2 : Fin 3) ≠ 1) h.2
  omega

def family : Registration arena (type_of% @DDMOGSparsest24.three_le_degree) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@DDMOGSparsest24.three_le_degree, zero, zero_rejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_rejected
  dependence := actual_dependence

open Classical in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@DDMOGSparsest24.three_le_degree) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.three_le_degree.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.three_le_degree.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => letI : Fintype p.1 := p.2.1; p.2.2.toSimpleGraphInclusive.degree v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end three_le_degree

namespace edgeCount_eq_card_edgeFinset

private abbrev Params := Σ V : Type, Fintype V

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params (fun p => Digraph p.1) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p D => @edgeCount p.1 p.2 D) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type} [Fintype V] (D : Digraph V), Std.Asymm D.Adj →
    R.readout () ⟨V, inferInstance⟩ D = D.toSimpleGraphInclusive.edgeFinset.card

open Classical in
private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  obtain ⟨D, _, ha, _, _, hcount⟩ := connectedArcCounts24_isLeast.1
  change edgeCount D = 36 at hcount
  have hcard := DDMOGSparsest24.edgeCount_eq_card_edgeFinset D ha
  have hzero := h D ha
  change 0 = D.toSimpleGraphInclusive.edgeFinset.card at hzero
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  exact three_mul_card_le_two_mul_edgeCount.actual_dependence

def family : Registration arena (type_of% @DDMOGSparsest24.edgeCount_eq_card_edgeFinset) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@DDMOGSparsest24.edgeCount_eq_card_edgeFinset, zero, zero_rejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@DDMOGSparsest24.edgeCount_eq_card_edgeFinset) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.edgeCount_eq_card_edgeFinset.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24.edgeCount_eq_card_edgeFinset.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p D => @edgeCount p.1 p.2 D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end edgeCount_eq_card_edgeFinset

end
end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
