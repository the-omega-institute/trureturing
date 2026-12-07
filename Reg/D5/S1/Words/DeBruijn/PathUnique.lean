import D5.S1.Words.DeBruijn.PathUnique
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound registrations for the strict coloring, its edge count and its density bounds. -/

open _root_.D5.S1.Words.DeBruijn.PathUnique
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout

namespace Reg.D5.S1.Words.DeBruijn.PathUnique

set_option autoImplicit false
noncomputable section

abbrev densitySignature : Signature := signature ℕ (fun _ => ℕ) (fun _ => ℝ)

def actualDensity : Realization densitySignature :=
  realize densitySignature (fun _ d q => density q d) (fun e => nomatch e)

def zeroDensity : Realization densitySignature :=
  realize densitySignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem density_dependence : ObservationalDependence densitySignature actualDensity := by
  intro i
  refine ⟨2, 0, 16, ?_⟩
  change density 0 2 ≠ density 16 2
  have h := threshold_density_lower (q := 16) (d := 2) (a := 12) (by decide)
  have hfirst : powerSum 2 16 = 1240 := by decide
  have hsecond : powerSum 1 12 = 66 := by decide
  rw [hfirst, hsecond] at h
  have hz : density 0 2 = 0 := by simp [density]
  rw [hz]
  norm_num at h
  linarith

abbrev finiteDensityArena : Arena where
  signature := densitySignature
  Law r := ∀ {q d a : ℕ}, 1 ≤ d →
    (↑((d - 1) * powerSum d q + (q - a) * powerSum (d - 1) a) : ℝ) /
      (q : ℝ) ^ (d + 1) ≤ r.readout () d q

private theorem finite_rejected : ¬ finiteDensityArena.Law zeroDensity := by
  intro h
  have hbad := h (q := 2) (d := 2) (a := 0) (by decide)
  have hfirst : powerSum 2 2 = 1 := by decide
  have hsecond : powerSum 1 0 = 0 := by decide
  rw [hfirst, hsecond] at hbad
  norm_num [zeroDensity, realize] at hbad

def finiteEvidence : Registration finiteDensityArena (type_of% @threshold_density_lower) where
  actual := actualDensity
  bridge := Iff.rfl
  variation := ⟨@threshold_density_lower, zeroDensity, finite_rejected⟩
  sensitivity := sensitivity finiteDensityArena.Law actualDensity zeroDensity finite_rejected
  dependence := density_dependence

def finiteAudit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@threshold_density_lower) (Realization densitySignature) Type Unit where
  unitName := `D5.S1.Words.DeBruijn.PathUnique.threshold_density_lower.__information_unit
  realizationName := `Reg.D5.S1.Words.DeBruijn.PathUnique.finiteEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨finiteDensityArena⟩
  objectArena := .source ⟨finiteDensityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source finiteDensityArena ⟨finiteEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize densitySignature (fun _ d q => density q d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.DeBruijn.PathUnique
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev limitArena : Arena where
  signature := densitySignature
  Law r := ∀ (d : ℕ), 1 ≤ d →
    ((d : ℝ) - 1) / (d + 1) + (d : ℝ) ^ (d - 1) / ((d : ℝ) + 1) ^ (d + 1) ≤
      Filter.liminf (fun q : ℕ => r.readout () d q) Filter.atTop

private theorem limit_rejected : ¬ limitArena.Law zeroDensity := by
  intro h
  have hbad := h 3 (by decide)
  change ((3 : ℝ) - 1) / (3 + 1) + (3 : ℝ) ^ (3 - 1 : ℕ) /
      ((3 : ℝ) + 1) ^ (3 + 1 : ℕ) ≤
    Filter.liminf (fun _ : ℕ => (0 : ℝ)) Filter.atTop at hbad
  rw [Filter.liminf_const] at hbad
  norm_num at hbad

def limitEvidence : Registration limitArena (type_of% @result) where
  actual := actualDensity
  bridge := Iff.rfl
  variation := ⟨@result, zeroDensity, limit_rejected⟩
  sensitivity := sensitivity limitArena.Law actualDensity zeroDensity limit_rejected
  dependence := density_dependence

def limitAudit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result) (Realization densitySignature) Type Unit where
  unitName := `D5.S1.Words.DeBruijn.PathUnique.result.__information_unit
  realizationName := `Reg.D5.S1.Words.DeBruijn.PathUnique.limitEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨limitEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize densitySignature (fun _ d q => density q d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.DeBruijn.PathUnique
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev Sizes := Σ _q : ℕ, ℕ

abbrev edgeSignature : Signature :=
  signature Sizes (fun _ => ℕ) (fun p => Finset (Word p.1 (p.2 + 1)))

def actualEdges : Realization edgeSignature :=
  realize edgeSignature (fun _ p a => strictEdges p.1 p.2 a) (fun e => nomatch e)

def fullEdges : Realization edgeSignature :=
  realize edgeSignature (fun _ _ _ => Finset.univ) (fun e => nomatch e)

abbrev uniquenessArena : Arena where
  signature := edgeSignature
  Law r := ∀ (q d a : ℕ), IsPathUnique (r.readout () ⟨q,d⟩ a)

private theorem full_edges_not_path_unique : ¬ uniquenessArena.Law fullEdges := by
  intro h
  have hp : IsPathUnique (q := 2) (d := 1) Finset.univ := h 2 1 0
  let u : Fin 3 → Word 2 1 := fun _ _ => 0
  let v : Fin 3 → Word 2 1 := fun t _ => if t.val = 1 then 1 else 0
  have walk (w : Fin 3 → Word 2 1) : IsWalk Finset.univ w := by
    intro t
    refine ⟨Fin.cons (w t.castSucc 0) (w t.succ), Finset.mem_univ _, ?_, ?_⟩
    · funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      exact Fin.cons_zero _ _
    · rfl
  have huv := hp (k := 2) (by decide) (walk u) (walk v) rfl rfl
  have h01 : (0 : Fin 2) = 1 := congrFun (congrFun huv 1) 0
  exact (by decide : (0 : Fin 2) ≠ 1) h01

private theorem singleton_color (a : ℕ) (w : Word 2 1) :
    thresholdColor a w = if (w 0).val < a then 1 else 0 := by
  classical
  have h : ∃ j, UniqueMaximum w j := ⟨0, fun i hi => (hi (Subsingleton.elim _ _)).elim⟩
  unfold thresholdColor
  rw [dite_eq_left h]
  let j : Fin 1 := h.choose
  have hj : j = 0 := Subsingleton.elim _ _
  change (if j.val = 0 ∧ (w j).val < a then 1 else 1 - 1 - j.val) = _
  simp [hj]

private theorem zero_threshold_empty : strictEdges 2 1 0 = ∅ := by
  classical
  ext e
  simp [strictEdges, singleton_color]

private theorem promoted_threshold_nonempty : (strictEdges 2 1 1).Nonempty := by
  classical
  refine ⟨Fin.cons (1 : Fin 2) (fun _ : Fin 1 => 0), ?_⟩
  unfold strictEdges
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [singleton_color, singleton_color]
  decide

def uniquenessEvidence : Registration uniquenessArena (type_of% @strict_edges_path_unique) where
  actual := actualEdges
  bridge := Iff.rfl
  variation := ⟨strict_edges_path_unique, fullEdges, full_edges_not_path_unique⟩
  sensitivity := sensitivity uniquenessArena.Law actualEdges fullEdges full_edges_not_path_unique
  dependence := fun _ => ⟨⟨2,1⟩, 0, 1, by
    change strictEdges 2 1 0 ≠ strictEdges 2 1 1
    intro h
    have hh := promoted_threshold_nonempty
    rw [← h, zero_threshold_empty] at hh
    exact Finset.not_nonempty_empty hh⟩

def uniquenessAudit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_edges_path_unique) (Realization edgeSignature) Unit Unit where
  unitName := `D5.S1.Words.DeBruijn.PathUnique.strict_edges_path_unique.__information_unit
  realizationName := `Reg.D5.S1.Words.DeBruijn.PathUnique.uniquenessEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨uniquenessArena⟩
  objectArena := .source ⟨uniquenessArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniquenessArena ⟨uniquenessEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature (fun _ p a => strictEdges p.1 p.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.DeBruijn.PathUnique
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev countSignature : Signature := signature Sizes (fun _ => ℕ) (fun _ => ℕ)

def actualCount : Realization countSignature :=
  realize countSignature (fun _ p a => (strictEdges p.1 p.2 a).card) (fun e => nomatch e)

def zeroCount : Realization countSignature :=
  realize countSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev countArena : Arena where
  signature := countSignature
  Law r := ∀ {q d a : ℕ}, 1 ≤ d →
    (d - 1) * powerSum d q + (q - a) * powerSum (d - 1) a ≤ r.readout () ⟨q,d⟩ a

private theorem zero_count_invalid : ¬ countArena.Law zeroCount := by
  intro h
  have hbad := h (q := 2) (d := 2) (a := 0) (by decide)
  change (2 - 1) * powerSum 2 2 + (2 - 0) * powerSum (2 - 1) 0 ≤ 0 at hbad
  exact (by decide : ¬ (2 - 1) * powerSum 2 2 + (2 - 0) * powerSum (2 - 1) 0 ≤ 0) hbad

def countEvidence : Registration countArena (type_of% @strict_edges_card_lower) where
  actual := actualCount
  bridge := Iff.rfl
  variation := ⟨@strict_edges_card_lower, zeroCount, zero_count_invalid⟩
  sensitivity := sensitivity countArena.Law actualCount zeroCount zero_count_invalid
  dependence := fun _ => ⟨⟨2,1⟩, 0, 1, by
    change (strictEdges 2 1 0).card ≠ (strictEdges 2 1 1).card
    rw [zero_threshold_empty, Finset.card_empty]
    exact Ne.symm (Nat.ne_of_gt (Finset.card_pos.mpr promoted_threshold_nonempty))⟩

def countAudit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_edges_card_lower) (Realization countSignature) Unit Unit where
  unitName := `D5.S1.Words.DeBruijn.PathUnique.strict_edges_card_lower.__information_unit
  realizationName := `Reg.D5.S1.Words.DeBruijn.PathUnique.countEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ p a => (strictEdges p.1 p.2 a).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.DeBruijn.PathUnique
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Words.DeBruijn.PathUnique
