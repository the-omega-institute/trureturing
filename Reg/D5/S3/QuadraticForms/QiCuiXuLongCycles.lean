import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.QuadraticForms.QiCuiXuLongCycles

set_option autoImplicit false

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.QiCuiXuLongCycles
open LeanInformationAudit

namespace Reg.D5.S3.QuadraticForms.QiCuiXuLongCycles

noncomputable section

private def empty (m n : ℕ) : Configuration m n := ⟨∅, ∅⟩

private theorem oneRoleSensitivity {A : Arena} (actual bad : Realization A.signature)
    (roles : Subsingleton A.signature.Role) (anchors : IsEmpty A.signature.Anchor)
    (h : ¬ A.Law bad) : Sensitivity A actual := by
  constructor
  · intro i
    refine ⟨bad, fun j hj => (hj (roles.elim j i)).elim, ?_, h⟩
    funext a
    exact (anchors.false a).elim
  · intro a
    exact (anchors.false a).elim

namespace IrreducibleFamily

abbrev signature : Signature where
  Params := Σ _ : ℕ, ℕ
  State p := Configuration p.1 p.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p G => @decide (@irreducible p.1 p.2 G) (Classical.propDecidable _)) (fun a => nomatch a)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ, 3 ≤ k →
    ∃ (m n : ℕ) (G : Configuration m n),
      2 ≤ n ∧ n ≤ m ∧ G.one.Nonempty ∧ simplicity G ∧ W1 G ∧ W2prime G ∧ W3 G ∧
      (∀ e ∈ G.two, ∀ f ∈ G.two, ¬ complementary e f) ∧
      hasDependencyCycle G k ∧ R.readout () ⟨m, n⟩ G = true

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hf⟩ := h 3 le_rfl
  exact Bool.noConfusion hf

private theorem emptyIrreducible : irreducible (empty 2 2) := by
  change hasSOS (form (empty 2 2)) 0 ∧ _
  refine ⟨⟨Fin.elim0, ?_⟩, ?_⟩
  · intro x y
    simp [form, empty]
  · intro r _
    simp [displayedLength, empty]

private def rectangle : Configuration 2 2 := ⟨Finset.univ, ∅⟩

private def coordinateProduct (i j : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x i * y j)
    (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])

private theorem rectangleReducible : ¬ irreducible rectangle := by
  have hTwo : hasSOS (form rectangle) 2 := by
    refine ⟨![coordinateProduct 0 0 - coordinateProduct 1 1,
      coordinateProduct 0 1 + coordinateProduct 1 0], ?_⟩
    intro x y
    simp [form, rectangle, Fintype.sum_prod_type, Fin.sum_univ_two, coordinateProduct,
      LinearMap.mk₂_apply]
    ring
  intro h
  have hle := h.2 2 hTwo
  norm_num [displayedLength, rectangle] at hle

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := by simp only [claim, actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [claim, actual, realize, decide_eq_true_eq]
    using result, rejected, rejectedLaw⟩
  sensitivity := oneRoleSensitivity (A := arena) actual rejected inferInstance inferInstance rejectedLaw
  dependence := by
    classical
    intro role
    refine ⟨⟨2, 2⟩, empty 2 2, rectangle, ?_⟩
    intro eq
    have h : actual.readout role ⟨2, 2⟩ (empty 2 2) = true :=
      decide_eq_true emptyIrreducible
    exact rectangleReducible (of_decide_eq_true (eq.symm.trans h))

def registration : Contract.Registration.{0,0,0,0,0,0,0,0,0,0,0,0}
    (@result) (Realization signature) Unit True where
  unitName := `D5.S3.QuadraticForms.QiCuiXuLongCycles.result.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.QiCuiXuLongCycles.IrreducibleFamily.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p G => @decide (@irreducible p.1 p.2 G) (Classical.propDecidable _)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.QiCuiXuLongCycles
    definition := some {
      owner := `D5.S3.QuadraticForms.QiCuiXuLongCycles
      name := `D5.S3.QuadraticForms.QiCuiXuLongCycles.claim
      path := #[] }
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IrreducibleFamily

namespace ContractedCycleFamily

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def decideCutoff : (k : ℕ) → Decidable (3 ≤ k)
  | 0 => .isFalse (by omega)
  | 1 => .isFalse (by omega)
  | 2 => .isFalse (by omega)
  | k + 3 => .isTrue (by omega)

def actual : Realization signature :=
  realize signature (fun _ _ k => @decide (3 ≤ k) (decideCutoff k)) (fun a => nomatch a)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ}, ¬ W2 (cyclic k) ↔ R.readout () () k = true

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  exact Bool.noConfusion ((h (k := 3)).mp (cyclic_violates_W2.mpr le_rfl))

def family : Registration arena (type_of% (@cyclic_violates_W2)) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [actual, realize, decide_eq_true_eq] using (@cyclic_violates_W2),
    rejected, rejectedLaw⟩
  sensitivity := oneRoleSensitivity (A := arena) actual rejected inferInstance inferInstance rejectedLaw
  dependence := by
    intro role
    refine ⟨(), 0, 3, ?_⟩
    change (@decide (3 ≤ 0) (decideCutoff 0)) ≠ (@decide (3 ≤ 3) (decideCutoff 3))
    decide

def registration : Contract.Registration.{0,0,0,0,0,0,0,0,0,0,0,0}
    (@cyclic_violates_W2) (Realization signature) Unit True where
  unitName := `D5.S3.QuadraticForms.QiCuiXuLongCycles.cyclic_violates_W2.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.QiCuiXuLongCycles.ContractedCycleFamily.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => @decide (3 ≤ k) (decideCutoff k)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.QiCuiXuLongCycles
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContractedCycleFamily

namespace ColumnFamily

abbrev signature : Signature where
  Params := ℕ
  State m := TwoEdge m 2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Fin 2
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ e => e.1.2) (fun a => nomatch a)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} {G : Configuration m 2},
    (∀ e ∈ G.two, e.1.2 ≠ e.2.2 →
      (∃ j : Fin 2, (e.1.1, j) ∈ G.one) ∧ (∃ j : Fin 2, (e.2.1, j) ∈ G.one)) →
    (∀ e ∈ G.two, Disjoint (halves e) G.one) →
    (W2prime G ↔ ∀ e ∈ G.two, R.readout () m e = e.2.2)

private def vertical : TwoEdge 3 2 := ((0, 1), (1, 1))
private def firstColumn : TwoEdge 3 2 := ((0, 0), (1, 0))

private def exampleGraph : Configuration 3 2 :=
  ⟨{(0, 0), (1, 0), (2, 0), (2, 1)}, {vertical}⟩

private local instance (G : Configuration 3 2) : Decidable (W1 G) := by
  unfold W1
  infer_instance

private theorem exampleLimited : limited exampleGraph := by
  refine ⟨by decide, fun G hG => ?_⟩
  have bound : ∀ H ∈ (Finset.univ : Finset (Cell 3 2)).powerset,
      W1 (⟨H, ∅⟩ : Configuration 3 2) → H.card ≤ 4 := by decide
  have hmem : G.one ∈ (Finset.univ : Finset (Cell 3 2)).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hcard : exampleGraph.one.card = 4 := by decide
  exact hcard ▸ bound G.one hmem hG

private theorem exampleSimple : simplicity exampleGraph := by
  unfold simplicity
  simp only [exampleGraph, Finset.mem_singleton]
  exact ⟨fun e he => he ▸ (by decide : vertical.1 ≠ vertical.2 ∧
      Disjoint (halves vertical) exampleGraph.one),
    fun e he f hf hne => (hne (he.trans hf.symm)).elim⟩

private theorem exampleW2prime : W2prime exampleGraph := by
  intro e he hne
  have heq : e = vertical := Finset.mem_singleton.mp he
  exact (hne.2 (congrArg (fun a : TwoEdge 3 2 => a.1.2) heq |>.trans
    ((congrArg (fun a : TwoEdge 3 2 => a.2.2) heq).symm))).elim

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have rows (e : TwoEdge 3 2) (_ : e ∈ exampleGraph.two) (_ : e.1.2 ≠ e.2.2) :=
    And.intro (limited_row_nonempty exampleLimited e.1.1) (limited_row_nonempty exampleLimited e.2.1)
  have hcol := (h rows (fun e he => (exampleSimple.1 e he).2)).mp exampleW2prime
    vertical (by simp [exampleGraph])
  exact (by decide : (0 : Fin 2) ≠ 1) hcol

def family : Registration arena (type_of% (@two_columns_W2prime_iff_same_column)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_columns_W2prime_iff_same_column, rejected, rejectedLaw⟩
  sensitivity := oneRoleSensitivity (A := arena) actual rejected inferInstance inferInstance rejectedLaw
  dependence := by
    intro role
    refine ⟨3, firstColumn, vertical, ?_⟩
    change (0 : Fin 2) ≠ 1
    decide

def registration : Contract.Registration.{0,0,0,0,0,0,0,0,0,0,0,0}
    (@two_columns_W2prime_iff_same_column) (Realization signature) Unit True where
  unitName := `D5.S3.QuadraticForms.QiCuiXuLongCycles.two_columns_W2prime_iff_same_column.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.QiCuiXuLongCycles.ColumnFamily.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ e => e.1.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.QiCuiXuLongCycles
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ColumnFamily

namespace LimitedRowFamily

abbrev signature : Signature where
  Params := ℕ
  State m := Configuration m 2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ m := Finset (Cell m 2)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ G => G.one) (fun a => nomatch a)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} {G : Configuration m 2}, limited G →
    ∀ i : Fin m, ∃ j : Fin 2, (i, j) ∈ R.readout () m G

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  obtain ⟨j, hj⟩ := h ColumnFamily.exampleLimited 0
  exact Finset.notMem_empty _ hj

def family : Registration arena (type_of% (@limited_row_nonempty)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@limited_row_nonempty, rejected, rejectedLaw⟩
  sensitivity := oneRoleSensitivity (A := arena) actual rejected inferInstance inferInstance rejectedLaw
  dependence := by
    intro role
    refine ⟨3, empty 3 2, ColumnFamily.exampleGraph, ?_⟩
    change (∅ : Finset (Cell 3 2)) ≠ ColumnFamily.exampleGraph.one
    decide

def registration : Contract.Registration.{0,0,0,0,0,0,0,0,0,0,0,0}
    (@limited_row_nonempty) (Realization signature) Unit True where
  unitName := `D5.S3.QuadraticForms.QiCuiXuLongCycles.limited_row_nonempty.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.QiCuiXuLongCycles.LimitedRowFamily.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => G.one) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.QiCuiXuLongCycles
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LimitedRowFamily
end
end Reg.D5.S3.QuadraticForms.QiCuiXuLongCycles
