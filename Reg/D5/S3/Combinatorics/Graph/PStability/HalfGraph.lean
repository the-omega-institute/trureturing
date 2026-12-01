import D5.S3.Combinatorics.Graph.PStability.HalfGraph
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound observations for the fixed-label perturbation proofs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PStability.HalfGraph

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

open PStableJoin PStableHalfGraph

abbrev halfSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℕ (fun m => Labels m → ℕ) (fun _ => ℕ)

def halfActual : Realization halfSignature :=
  realize halfSignature (fun _ _ d => realizationCount d) (fun e => nomatch e)

private def halfRejected : Realization halfSignature :=
  realize halfSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev halfArena : Arena where
  signature := halfSignature
  Law R := ∀ m, R.readout () m (halfDegree m) = 1

private theorem halfRejectedFails : ¬ halfArena.Law halfRejected :=
  fun h => Nat.zero_ne_one (h 0)

def halfFamily : Registration halfArena (type_of% halfGraph_realizationCount) where
  actual := halfActual
  bridge := Iff.rfl
  variation := ⟨halfGraph_realizationCount, halfRejected, halfRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    halfArena.Law halfActual halfRejected halfRejectedFails
  dependence := by
    intro role
    refine ⟨1, halfDegree 1, fun _ => Fintype.card (Labels 1), ?_⟩
    change realizationCount (halfDegree 1) ≠
      realizationCount (fun _ : Labels 1 => Fintype.card (Labels 1))
    have hzero : realizationCount (fun _ : Labels 1 => Fintype.card (Labels 1)) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨G⟩ := (realizationCount_pos_iff _).1 h
      have hlt := vertexDegree_lt_card G.val (Sum.inl 0)
      rw [G.property] at hlt
      exact (Nat.lt_irrefl _) hlt
    rw [halfGraph_realizationCount, hzero]
    exact Nat.one_ne_zero

private theorem countTooLargeZero {m : ℕ} (v : Labels m) :
    realizationCount (fun _ : Labels m => Fintype.card (Labels m)) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨G⟩ := (realizationCount_pos_iff _).1 h
  have hlt := vertexDegree_lt_card G.val v
  rw [G.property] at hlt
  exact (Nat.lt_irrefl _) hlt

abbrev PerturbationParameters := Nat

abbrev perturbationSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature PerturbationParameters
    (fun k => Labels (k + 2) → ℕ) (fun _ => ℕ)

def perturbationActual : Realization perturbationSignature :=
  realize perturbationSignature (fun _ _ d => realizationCount d) (fun e => nomatch e)

private def perturbationRejected : Realization perturbationSignature :=
  realize perturbationSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev perturbationArena : Arena where
  signature := perturbationSignature
  Law R := ∀ k, 2 ^ k ≤ R.readout () k (raisePair (halfDegree (k + 2)) (increasedPair k))

private theorem perturbationRejectedFails : ¬ perturbationArena.Law perturbationRejected :=
  fun h => Nat.not_succ_le_zero 0 (h 0)

def perturbationFamily : Registration perturbationArena (type_of% perturbation_lower) where
  actual := perturbationActual
  bridge := Iff.rfl
  variation := ⟨perturbation_lower, perturbationRejected, perturbationRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    perturbationArena.Law perturbationActual perturbationRejected perturbationRejectedFails
  dependence := by
    intro role
    refine ⟨0, raisePair (halfDegree 2) (increasedPair 0),
      fun _ => Fintype.card (Labels 2), ?_⟩
    change realizationCount (raisePair (halfDegree 2) (increasedPair 0)) ≠
      realizationCount (fun _ : Labels 2 => Fintype.card (Labels 2))
    rw [countTooLargeZero (Sum.inl 0)]
    exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2 ^ (0 : ℕ)) (perturbation_lower 0))

abbrev ratioSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℕ (fun m => Labels m → ℕ) (fun _ => ℝ)

def ratioActual : Realization ratioSignature :=
  realize ratioSignature (fun _ _ d => (upwardRatio d : ℝ)) (fun e => nomatch e)

private def ratioRejected : Realization ratioSignature :=
  realize ratioSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev ratioArena : Arena where
  signature := ratioSignature
  Law R := ∀ m, 2 ≤ m → (2 : ℝ) ^ (m - 2) ≤ R.readout () m (halfDegree m)

private theorem ratioRejectedFails : ¬ ratioArena.Law ratioRejected := by
  intro h
  have bad := h 2 (by decide)
  norm_num [ratioRejected, realize] at bad

def ratioFamily : Registration ratioArena (type_of% sourceRatio_lower) where
  actual := ratioActual
  bridge := Iff.rfl
  variation := ⟨sourceRatio_lower, ratioRejected, ratioRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    ratioArena.Law ratioActual ratioRejected ratioRejectedFails
  dependence := by
    intro role
    refine ⟨2, halfDegree 2, fun _ => Fintype.card (Labels 2), ?_⟩
    change (upwardRatio (halfDegree 2) : ℝ) ≠
      (upwardRatio (fun _ : Labels 2 => Fintype.card (Labels 2)) : ℝ)
    have hz : upwardRatio (fun _ : Labels 2 => Fintype.card (Labels 2)) = 0 := by
      unfold upwardRatio
      rw [countTooLargeZero (m := 2) (Sum.inl 0)]
      simp
    rw [hz, Rat.cast_zero]
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 ^ (2 - 2 : ℕ))
      (sourceRatio_lower 2 (by decide)))

abbrev DegreeParameters := Σ m : ℕ, Labels m

abbrev degreeSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature DegreeParameters
    (fun p => SimpleGraph (Labels p.1)) (fun _ => ℕ)

def degreeActual : Realization degreeSignature :=
  realize degreeSignature (fun _ p G => vertexDegree G p.2) (fun e => nomatch e)

private def zeroDegree : Realization degreeSignature :=
  realize degreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev degreeArena : Arena where
  signature := degreeSignature
  Law R := ∀ m v, R.readout () ⟨m, v⟩ (halfGraph m) = halfDegree m v

private theorem degreeRejectedFails : ¬ degreeArena.Law zeroDegree := by
  intro h
  have bad := h 1 (Sum.inl 0)
  change 0 = 1 at bad
  exact Nat.zero_ne_one bad

def degreeFamily : Registration degreeArena (type_of% halfGraph_realizes) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨halfGraph_realizes, zeroDegree, degreeRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    degreeArena.Law degreeActual zeroDegree degreeRejectedFails
  dependence := by
    intro role
    refine ⟨⟨1, Sum.inl 0⟩, halfGraph 1, ⊥, ?_⟩
    change vertexDegree (halfGraph 1) (Sum.inl 0) ≠
      vertexDegree (⊥ : SimpleGraph (Labels 1)) (Sum.inl 0)
    rw [halfGraph_realizes]
    simp [halfDegree, vertexDegree]

abbrev forcedSignature := degreeSignature

private def forcedDegree : Realization forcedSignature :=
  realize forcedSignature (fun _ p _ => halfDegree p.1 p.2) (fun e => nomatch e)

abbrev forcedArena : Arena where
  signature := forcedSignature
  Law R := ∀ m (G : SimpleGraph (Labels m)),
    (∀ v, R.readout () ⟨m, v⟩ G = halfDegree m v) → G = halfGraph m

private theorem forcedRejectedFails : ¬ forcedArena.Law forcedDegree := by
  intro h
  have bad := h 1 ⊥ (fun _ => rfl)
  have hdeg := halfGraph_realizes 1 (Sum.inl 0)
  rw [← bad] at hdeg
  simp [vertexDegree, halfDegree] at hdeg

def forcedFamily : Registration forcedArena (type_of% halfGraph_unique) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨halfGraph_unique, forcedDegree, forcedRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    forcedArena.Law degreeActual forcedDegree forcedRejectedFails
  dependence := degreeFamily.dependence

abbrev ChangedParameters := Σ k : ℕ, Labels (k + 2)

abbrev changedSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature ChangedParameters
    (fun p => SimpleGraph (Labels (p.1 + 2))) (fun _ => ℕ)

def changedActual : Realization changedSignature :=
  realize changedSignature (fun _ p G => vertexDegree G p.2) (fun e => nomatch e)

private def changedRejected : Realization changedSignature :=
  realize changedSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev changedArena : Arena where
  signature := changedSignature
  Law R := ∀ {k : ℕ} (S : Finset (Fin k)) (v : Labels (k + 2)),
    R.readout () ⟨k, v⟩ (perturbedGraph S) = raisePair (halfDegree (k + 2)) (increasedPair k) v

private theorem changedRejectedFails : ¬ changedArena.Law changedRejected := by
  intro h
  have bad := h (k := 0) ∅ (Sum.inl 0)
  change 0 = raisePair (halfDegree 2) (increasedPair 0) (Sum.inl 0) at bad
  simp [raisePair, halfDegree] at bad
  split at bad <;> omega

def changedFamily : Registration changedArena (type_of% @perturbedGraph_realizes) where
  actual := changedActual
  bridge := Iff.rfl
  variation := ⟨@perturbedGraph_realizes, changedRejected, changedRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    changedArena.Law changedActual changedRejected changedRejectedFails
  dependence := by
    intro role
    refine ⟨⟨0, Sum.inl 0⟩, perturbedGraph ∅, ⊥, ?_⟩
    change vertexDegree (perturbedGraph (k := 0) ∅) (Sum.inl 0) ≠
      vertexDegree (⊥ : SimpleGraph (Labels 2)) (Sum.inl 0)
    rw [perturbedGraph_realizes]
    simp [raisePair, halfDegree, vertexDegree]

def halfRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halfGraph_realizationCount) (Realization halfSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.HalfGraph "halfGraph_realizationCount")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.HalfGraph.halfFamily
  realizationSource := none
  generated := false
  arena := .source ⟨halfArena⟩
  objectArena := .source ⟨halfArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source halfArena ⟨halfFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize halfSignature
    (fun _ _ d => realizationCount d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.HalfGraph
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def perturbationRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@perturbation_lower) (Realization perturbationSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.HalfGraph "perturbation_lower")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.HalfGraph.perturbationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨perturbationArena⟩
  objectArena := .source ⟨perturbationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source perturbationArena ⟨perturbationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize perturbationSignature
    (fun _ _ d => realizationCount d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.HalfGraph
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def ratioRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sourceRatio_lower) (Realization ratioSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.HalfGraph "sourceRatio_lower")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.HalfGraph.ratioFamily
  realizationSource := none
  generated := false
  arena := .source ⟨ratioArena⟩
  objectArena := .source ⟨ratioArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ratioArena ⟨ratioFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ratioSignature
    (fun _ _ d => (upwardRatio d : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.HalfGraph
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def degreeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halfGraph_realizes) (Realization degreeSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.HalfGraph "halfGraph_realizes")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.HalfGraph.degreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨degreeArena⟩
  objectArena := .source ⟨degreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source degreeArena ⟨degreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature
    (fun _ p G => vertexDegree G p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.HalfGraph
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def forcedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halfGraph_unique) (Realization forcedSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.HalfGraph "halfGraph_unique")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.HalfGraph.forcedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨forcedArena⟩
  objectArena := .source ⟨forcedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source forcedArena ⟨forcedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize forcedSignature
    (fun _ p G => vertexDegree G p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.HalfGraph
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def changedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@perturbedGraph_realizes) (Realization changedSignature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.HalfGraph "perturbedGraph_realizes")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.HalfGraph.changedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨changedArena⟩
  objectArena := .source ⟨changedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source changedArena ⟨changedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize changedSignature
    (fun _ p G => vertexDegree G p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.HalfGraph
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.PStability.HalfGraph
