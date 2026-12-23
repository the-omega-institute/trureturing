import D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

noncomputable section

set_option maxRecDepth 2048
universe u_1 u_2

namespace Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph

open LeanInformationAudit Polynomial _root_.Matrix _root_.AdinkraPrismGraph
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace connected

private abbrev signature : Signature where
  Params := Unit
  State := fun _ => Base
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Vertex
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := graph.Connected ∧ (∀ i : Base, a.readout () () i = .inl i)

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ _ i => rootRoute i

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => .inr 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have he : (Sum.inr (0 : Base) : Vertex) = .inl 0 := h.2 0
  exact (by decide : (Sum.inr (0 : Base) : Vertex) ≠ .inl 0) he

def family : Registration arena (type_of% (@_root_.AdinkraPrismGraph.connected)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrismGraph.connected, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    exact ⟨(), 0, 1, (by decide : rootRoute 0 ≠ rootRoute 1)⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrismGraph.connected) (Realization signature) Type Unit where
  unitName := `AdinkraPrismGraph.connected.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph.connected.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ i => rootRoute i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end connected

namespace isAdinkra

private abbrev signature : Signature where
  Params := Unit
  State := fun _ => Vertex
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := IsAdinkra graph step sign (fun v => a.readout () () v)

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ _ v => height v

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have he := h.heightStep 0 (.inl 0)
  change |(0 : ℤ) - 0| = 1 at he
  norm_num at he

def family : Registration arena (type_of% (@_root_.AdinkraPrismGraph.isAdinkra)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrismGraph.isAdinkra, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    exact ⟨(), .inl 0, step 0 (.inl 0), (by decide : height (.inl 0) ≠ height (step 0 (.inl 0)))⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrismGraph.isAdinkra) (Realization signature) Type Unit where
  unitName := `AdinkraPrismGraph.isAdinkra.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph.isAdinkra.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => height v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end isAdinkra

namespace bicolor_reachable_iff

private abbrev signature : Signature where
  Params := Σ _ : Color, Σ _ : Color, Vertex
  State := fun _ => Fin 4
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Vertex
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := ∀ (c d : Color) (v w : Vertex), (bicolorGraph c d).Reachable v w ↔ ∃ i : Fin 4, a.readout () ⟨c, d, v⟩ i = w

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ p i => square p.1 p.2.1 p.2.2 i

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2.2) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have ha : (bicolorGraph 0 1).Adj (.inl 0) (step 0 (.inl 0)) := Or.inl rfl
  obtain ⟨i, hi⟩ := (h 0 1 (.inl 0) (step 0 (.inl 0))).mp ha.reachable
  exact (by decide : (Sum.inl (0 : Base) : Vertex) ≠ step 0 (.inl 0)) hi

def family : Registration arena (type_of% (@_root_.AdinkraPrismGraph.bicolor_reachable_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrismGraph.bicolor_reachable_iff, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    exact ⟨⟨0, 1, .inl 0⟩, 0, 1,
      (by decide : square 0 1 (.inl 0) 0 ≠ square 0 1 (.inl 0) 1)⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrismGraph.bicolor_reachable_iff) (Realization signature) Type Unit where
  unitName := `AdinkraPrismGraph.bicolor_reachable_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph.bicolor_reachable_iff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => square p.1 p.2.1 p.2.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end bicolor_reachable_iff

namespace square_dash_count

private abbrev signature : Signature where
  Params := Σ _ : Color, Color
  State := fun _ => Vertex
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Nat
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := ∀ (c d : Color) (v : Vertex), c ≠ d → a.readout () ⟨c,d⟩ v = 1 ∨ dashCount c d v = 3

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ p v => dashCount p.1 p.2 v

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have h₀ : (0 : Color) ≠ 1 := by decide
  have hr : dashCount 0 1 (.inl 0) ≠ 3 := by decide
  exact (h 0 1 (.inl 0) h₀).elim (by decide) hr

def family : Registration arena (type_of% (@_root_.AdinkraPrismGraph.square_dash_count)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrismGraph.square_dash_count, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    have h : ∃ (c d : Color) (v w : Vertex), dashCount c d v ≠ dashCount c d w := by decide
    obtain ⟨c, d, v, w, h⟩ := h
    exact ⟨⟨c,d⟩, v, w, h⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrismGraph.square_dash_count) (Realization signature) Type Unit where
  unitName := `AdinkraPrismGraph.square_dash_count.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph.square_dash_count.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => dashCount p.1 p.2 v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end square_dash_count

namespace C_eq_sum

private abbrev signature : Signature where
  Params := Unit
  State := fun _ => Color → Matrix Vertex Vertex ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Matrix Vertex Vertex ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := AdinkraPrismGraph.C = a.readout () () colorAdj

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ _ f => ∑ c, f c

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have hc := congrArg (fun m : Matrix Vertex Vertex ℤ => m (.inl 0) (.inr 0)) h
  exact (by decide : (1 : ℤ) ≠ 0) hc

def family : Registration arena (type_of% (@_root_.AdinkraPrismGraph.C_eq_sum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrismGraph.C_eq_sum, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (fun _ => 0), (fun _ => 1), ?_⟩
    intro h
    have he := congrArg (fun m : Matrix Vertex Vertex ℤ => m (.inl 0) (.inl 0)) h
    simp [actual, observe, realize] at he
    exact (by decide : (0 : ℤ) ≠ 5) he

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrismGraph.C_eq_sum) (Realization signature) Type Unit where
  unitName := `AdinkraPrismGraph.C_eq_sum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph.C_eq_sum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => ∑ c, f c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end C_eq_sum

namespace A_eq_blocks

private abbrev signature : Signature where
  Params := Unit
  State := fun _ => Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Matrix Base Base ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := A = a.readout () () (fromBlocks 0 H Hᵀ 0)

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ _ B => Matrix.reindex finSumFinEquiv finSumFinEquiv B

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have hc := congrArg (fun m : Matrix Base Base ℤ => m 0 4) h
  exact (by decide : (1 : ℤ) ≠ 0) hc

def family : Registration arena (type_of% (@_root_.AdinkraPrismGraph.A_eq_blocks)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrismGraph.A_eq_blocks, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have he := congrArg (fun m : Matrix Base Base ℤ => m 0 0) h
    exact (by decide : (0 : ℤ) ≠ 1) he

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrismGraph.A_eq_blocks) (Realization signature) Type Unit where
  unitName := `AdinkraPrismGraph.A_eq_blocks.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph.A_eq_blocks.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => Matrix.reindex finSumFinEquiv finSumFinEquiv B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end A_eq_blocks

namespace L_eq

private abbrev signature : Signature where
  Params := Unit
  State := fun _ => Matrix Vertex Vertex ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Matrix Vertex Vertex ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := L = a.readout () () AdinkraPrismGraph.C

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ _ B => 5 - B

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have he := congrArg (fun m : Matrix Vertex Vertex ℤ => m (.inl 0) (.inl 0)) h
  exact (by decide : (5 : ℤ) ≠ 0) he

def family : Registration arena (type_of% (@_root_.AdinkraPrismGraph.L_eq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrismGraph.L_eq, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have he := congrArg (fun m : Matrix Vertex Vertex ℤ => m (.inl 0) (.inl 0)) h
    exact (by decide : (5 : ℤ) ≠ 4) he

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrismGraph.L_eq) (Realization signature) Type Unit where
  unitName := `AdinkraPrismGraph.L_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph.L_eq.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => 5 - B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end L_eq

namespace integerSmith

private abbrev signature : Signature where
  Params := Unit
  State := fun _ => Matrix Vertex Vertex ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Matrix Vertex Vertex ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := IsUnit U.det ∧ IsUnit V.det ∧ a.readout () () (U * L) = diagonal smithFactors ∧
    ∀ i j : Fin 16, i ≤ j → smithFactors (vertexOrder.symm i) ∣ smithFactors (vertexOrder.symm j)

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ _ B => B * V

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have he := congrArg (fun m : Matrix Vertex Vertex ℤ => m (.inl 0) (.inl 0)) h.2.2.1
  exact (by decide : (0 : ℤ) ≠ 1) he

def family : Registration arena (type_of% (@_root_.AdinkraPrismGraph.integerSmith)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrismGraph.integerSmith, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    intro h
    change (0 : Matrix Vertex Vertex ℤ) * V = 1 * V at h
    rw [Matrix.zero_mul, Matrix.one_mul] at h
    have he := congrArg (fun m : Matrix Vertex Vertex ℤ => m (.inl 0) (.inl 0)) h
    exact (by decide : (0 : ℤ) ≠ 1) he

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrismGraph.integerSmith) (Realization signature) Type Unit where
  unitName := `AdinkraPrismGraph.integerSmith.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph.integerSmith.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B * V) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end integerSmith

namespace M_eq

private abbrev signature : Signature where
  Params := Unit
  State := fun _ => Matrix Vertex Vertex ℤ[X]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Matrix Vertex Vertex ℤ[X]
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law a := M = a.readout () ()
    ((Polynomial.X : ℤ[X]) • (colorAdj prismColor).map Polynomial.C +
      (∑ c : Fin 4, colorAdj c.castSucc).map Polynomial.C)

private def observe : ∀ role p, signature.State p → signature.Output role p :=
  fun _ _ B => (Polynomial.X + 4 : ℤ[X]) • (1 : Matrix Vertex Vertex ℤ[X]) - B

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have he := congrArg (fun m : Matrix Vertex Vertex ℤ[X] => m (.inl 0) (.inl 0)) h
  have h₀ := congrArg (Polynomial.eval 1) he
  have hright : Polynomial.eval 1 ((0 : Matrix Vertex Vertex ℤ[X]) (.inl 0) (.inl 0)) = 0 := by
    simp only [Matrix.zero_apply, Polynomial.eval_zero]
  change Polynomial.eval 1 (M (.inl 0) (.inl 0)) =
    Polynomial.eval 1 ((0 : Matrix Vertex Vertex ℤ[X]) (.inl 0) (.inl 0)) at h₀
  rw [hright] at h₀
  norm_num [M, A, side, Matrix.one_apply] at h₀

def family : Registration arena (type_of% (@_root_.AdinkraPrismGraph.M_eq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨AdinkraPrismGraph.M_eq, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    intro h
    change _ - (0 : Matrix Vertex Vertex ℤ[X]) = _ - (1 : Matrix Vertex Vertex ℤ[X]) at h
    exact zero_ne_one (sub_right_inj.mp h)

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.AdinkraPrismGraph.M_eq) (Realization signature) Type Unit where
  unitName := `AdinkraPrismGraph.M_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph.M_eq.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => (Polynomial.X + 4 : ℤ[X]) • (1 : Matrix Vertex Vertex ℤ[X]) - B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end M_eq

end Reg.D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
