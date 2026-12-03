import D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout


/-! Exact source laws for Haslegrave's paired-grid and index results. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap

open LeanInformationAudit _root_.D5.S3.Combinatorics.EdgeLabeling
open HaslegraveIndexCore HaslegraveTree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace exists_bipartite_tree_gap_gt


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ bound n => @decide (bound < n) (Classical.propDecidable _)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ bound : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsTree ∧ G.IsBipartite ∧ A.readout () bound (diffIndex G - (sumIndex G + 1) / 2) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨V, inst, G, _, _, h⟩ := h 0
  cases h

private theorem law_iff : (type_of% (@HaslegraveGap.exists_bipartite_tree_gap_gt)) ↔ arena.Law actual :=
  by
  constructor
  · intro h bound
    obtain ⟨V, inst, G, ht, hb, hg⟩ := h bound
    exact ⟨V, inst, G, ht, hb, (@decide_eq_true _ (Classical.propDecidable _) hg)⟩
  · intro h bound
    obtain ⟨V, inst, G, ht, hb, hg⟩ := h bound
    exact ⟨V, inst, G, ht, hb, (@of_decide_eq_true _ (Classical.propDecidable _) hg)⟩

def family : Registration arena (type_of% (@HaslegraveGap.exists_bipartite_tree_gap_gt)) where
  actual := actual
  bridge := law_iff
  variation := ⟨(law_iff).mp @HaslegraveGap.exists_bipartite_tree_gap_gt,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨0, 0, 1, by simp [actual, realize]⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveGap.exists_bipartite_tree_gap_gt) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.exists_bipartite_tree_gap_gt.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.exists_bipartite_tree_gap_gt.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ bound n => @decide (bound < n) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end exists_bipartite_tree_gap_gt

namespace exists_bipartite_tree_exact_gap


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ g n => @decide (n = g) (Classical.propDecidable _)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ g : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsTree ∧ G.IsBipartite ∧ A.readout () g (diffIndex G - (sumIndex G + 1) / 2) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨V, inst, G, _, _, h⟩ := h 0
  cases h

private theorem law_iff : (type_of% (@HaslegraveGap.exists_bipartite_tree_exact_gap)) ↔ arena.Law actual :=
  by
  constructor
  · intro h g
    obtain ⟨V, inst, G, ht, hb, hg⟩ := h g
    exact ⟨V, inst, G, ht, hb, (@decide_eq_true _ (Classical.propDecidable _) hg)⟩
  · intro h g
    obtain ⟨V, inst, G, ht, hb, hg⟩ := h g
    exact ⟨V, inst, G, ht, hb, (@of_decide_eq_true _ (Classical.propDecidable _) hg)⟩

def family : Registration arena (type_of% (@HaslegraveGap.exists_bipartite_tree_exact_gap)) where
  actual := actual
  bridge := law_iff
  variation := ⟨(law_iff).mp @HaslegraveGap.exists_bipartite_tree_exact_gap,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨0, 0, 1, by simp [actual, realize]⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveGap.exists_bipartite_tree_exact_gap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.exists_bipartite_tree_exact_gap.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.exists_bipartite_tree_exact_gap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ g n => @decide (n = g) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end exists_bipartite_tree_exact_gap

namespace exists_bipartite_tree_indices


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ k n => @decide (n = k) (Classical.propDecidable _)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ {m k : ℕ}, (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) ∨ (k + 1 ≤ m ∧ m ≤ 2 * k) →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsTree ∧ G.IsBipartite ∧ sumIndex G = m ∧ A.readout () k (diffIndex G) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨V, inst, G, _, _, _, h⟩ := h (m := 0) (k := 0) (Or.inl ⟨rfl, rfl⟩)
  cases h

private theorem law_iff : (type_of% (@HaslegraveGap.exists_bipartite_tree_indices)) ↔ arena.Law actual :=
  by
  constructor
  · intro h m k hk
    obtain ⟨V, inst, G, ht, hb, hs, hd⟩ := h hk
    exact ⟨V, inst, G, ht, hb, hs, (@decide_eq_true _ (Classical.propDecidable _) hd)⟩
  · intro h m k hk
    obtain ⟨V, inst, G, ht, hb, hs, hd⟩ := h hk
    exact ⟨V, inst, G, ht, hb, hs, (@of_decide_eq_true _ (Classical.propDecidable _) hd)⟩

def family : Registration arena (type_of% (@HaslegraveGap.exists_bipartite_tree_indices)) where
  actual := actual
  bridge := law_iff
  variation := ⟨(law_iff).mp @HaslegraveGap.exists_bipartite_tree_indices,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨0, 0, 1, by simp [actual, realize]⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveGap.exists_bipartite_tree_indices) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.exists_bipartite_tree_indices.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.exists_bipartite_tree_indices.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k n => @decide (n = k) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end exists_bipartite_tree_indices

namespace bipartite_indices_attainable_iff


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ k n => @decide (n = k) (Classical.propDecidable _)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ m k : ℕ,
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsBipartite ∧ sumIndex G = m ∧ A.readout () k (diffIndex G) = true) ↔
      (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) ∨ (k + 1 ≤ m ∧ m ≤ 2 * k)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨V, inst, G, _, _, h⟩ := (h 0 0).mpr (Or.inl ⟨rfl, rfl⟩)
  cases h

private theorem law_iff : (type_of% (@HaslegraveGap.bipartite_indices_attainable_iff)) ↔ arena.Law actual :=
  by
  constructor
  · intro h m k
    constructor
    · rintro ⟨V, inst, G, hb, hs, hd⟩
      exact (h m k).mp ⟨V, inst, G, hb, hs, (@of_decide_eq_true _ (Classical.propDecidable _) hd)⟩
    · intro hp
      obtain ⟨V, inst, G, hb, hs, hd⟩ := (h m k).mpr hp
      exact ⟨V, inst, G, hb, hs, (@decide_eq_true _ (Classical.propDecidable _) hd)⟩
  · intro h m k
    constructor
    · rintro ⟨V, inst, G, hb, hs, hd⟩
      exact (h m k).mp ⟨V, inst, G, hb, hs, (@decide_eq_true _ (Classical.propDecidable _) hd)⟩
    · intro hp
      obtain ⟨V, inst, G, hb, hs, hd⟩ := (h m k).mpr hp
      exact ⟨V, inst, G, hb, hs, (@of_decide_eq_true _ (Classical.propDecidable _) hd)⟩

def family : Registration arena (type_of% (@HaslegraveGap.bipartite_indices_attainable_iff)) where
  actual := actual
  bridge := law_iff
  variation := ⟨(law_iff).mp @HaslegraveGap.bipartite_indices_attainable_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨0, 0, 1, by simp [actual, realize]⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveGap.bipartite_indices_attainable_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.bipartite_indices_attainable_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.bipartite_indices_attainable_iff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k n => @decide (n = k) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end bipartite_indices_attainable_iff

namespace pairwise_nonisomorphic_gap_trees


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ g n => @decide (n = g) (Classical.propDecidable _)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ g : ℕ,
    let k := 2 * g + 1
    let r₀ := (4 * k + 1) ^ (2 * g)
    (∀ i : ℕ, (graph k (r₀ + i) 0).IsTree ∧ (graph k (r₀ + i) 0).IsBipartite ∧
      A.readout () g (diffIndex (graph k (r₀ + i) 0) -
        (sumIndex (graph k (r₀ + i) 0) + 1) / 2) = true) ∧
    (∀ i j : ℕ, i ≠ j → ¬ Nonempty (graph k (r₀ + i) 0 ≃g graph k (r₀ + j) 0))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := (h 0).1 0
  exact Bool.false_ne_true he.2.2

private theorem law_iff : (type_of% (@HaslegraveGap.pairwise_nonisomorphic_gap_trees)) ↔ arena.Law actual :=
  by
  constructor
  · intro h g
    obtain ⟨hl, hi⟩ := h g
    refine ⟨fun i => ?_, hi⟩
    exact ⟨(hl i).1, (hl i).2.1, (@decide_eq_true _ (Classical.propDecidable _) (hl i).2.2)⟩
  · intro h g
    obtain ⟨hl, hi⟩ := h g
    refine ⟨fun i => ?_, hi⟩
    exact ⟨(hl i).1, (hl i).2.1, (@of_decide_eq_true _ (Classical.propDecidable _) (hl i).2.2)⟩

def family : Registration arena (type_of% (@HaslegraveGap.pairwise_nonisomorphic_gap_trees)) where
  actual := actual
  bridge := law_iff
  variation := ⟨(law_iff).mp @HaslegraveGap.pairwise_nonisomorphic_gap_trees,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨0, 0, 1, by simp [actual, realize]⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveGap.pairwise_nonisomorphic_gap_trees) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.pairwise_nonisomorphic_gap_trees.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.pairwise_nonisomorphic_gap_trees.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ g n => @decide (n = g) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end pairwise_nonisomorphic_gap_trees

namespace exact_indices


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ k ell => k + 1 + ell) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ {k r ell : ℕ}, 0 < k → (4 * k + 1) ^ (k - 1) ≤ r → ell < k →
      sumIndex (graph k r ell) = A.readout () k ell ∧ diffIndex (graph k r ell) = k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hd := (h (k := 1) (r := 1) (ell := 0) (by decide) (by decide) (by decide)).1
  change sumIndex (graph 1 1 0) = 0 at hd
  have hs := (HaslegraveGap.exact_indices (k := 1) (r := 1) (ell := 0)
    (by decide) (by decide) (by decide)).1
  omega

private theorem law_iff : (type_of% (@HaslegraveGap.exact_indices)) ↔ arena.Law actual :=
  Iff.rfl

def family : Registration arena (type_of% (@HaslegraveGap.exact_indices)) where
  actual := actual
  bridge := law_iff
  variation := ⟨(law_iff).mp @HaslegraveGap.exact_indices,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨2, 0, 1, by change (3 : ℕ) ≠ 4; decide⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveGap.exact_indices) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.exact_indices.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.exact_indices.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k ell => k + 1 + ell) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end exact_indices

namespace gap_of_paired_grid


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ g n => @decide (n = g) (Classical.propDecidable _)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ g r : ℕ, (4 * (2 * g + 1) + 1) ^ (2 * g) ≤ r →
      A.readout () g (diffIndex (graph (2 * g + 1) r 0) -
        (sumIndex (graph (2 * g + 1) r 0) + 1) / 2) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (h 0 1 (by decide))

private theorem law_iff : (type_of% (@HaslegraveGap.gap_of_paired_grid)) ↔ arena.Law actual :=
  by
  constructor
  · intro h g r hr
    exact @decide_eq_true _ (Classical.propDecidable _) (h g r hr)
  · intro h g r hr
    exact @of_decide_eq_true _ (Classical.propDecidable _) (h g r hr)

def family : Registration arena (type_of% (@HaslegraveGap.gap_of_paired_grid)) where
  actual := actual
  bridge := law_iff
  variation := ⟨(law_iff).mp @HaslegraveGap.gap_of_paired_grid,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨0, 0, 1, by simp [actual, realize]⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveGap.gap_of_paired_grid) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.gap_of_paired_grid.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.gap_of_paired_grid.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ g n => @decide (n = g) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end gap_of_paired_grid

end
end Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
