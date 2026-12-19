import D5.S3.Combinatorics.LymRankThree.Result
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Information escape registration for convergence of the minimum LYM weight. -/

namespace Reg.D5.S3.Combinatorics.LymRankThree.Result

open _root_.D5.S3.Combinatorics.LymRankThree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter
open scoped Classical Topology

noncomputable section

private theorem minimum_zero : minLymWeight (Fin 0) = 1 := by
  let H : Finset (Finset (Fin 0)) := {∅}
  have hweight : lymWeight H = 1 := lymWeight_singleton_empty
  unfold minLymWeight
  apply le_antisymm
  · have hmem : H ∈ (Finset.univ.filter RankThreeMaximal) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, singleton_empty_rankThreeMaximal⟩
    rw [← hweight]
    exact Finset.inf'_le lymWeight hmem
  · apply Finset.le_inf'
    intro F hF
    change F ∈ Finset.univ.filter RankThreeMaximal at hF
    have hMax := (Finset.mem_filter.mp hF).2
    obtain ⟨s, hs, _⟩ := hMax.comparable ∅
    have hEmpty : (∅ : Finset (Fin 0)) ∈ F := Finset.eq_empty_of_isEmpty s ▸ hs
    rw [hMax.eq_singleton_empty hEmpty, lymWeight_singleton_empty]

private theorem minimum_varies : ∃ n : ℕ, minLymWeight (Fin n) ≠ minLymWeight (Fin 0) := by
  by_contra! h
  have hfun : (fun n : ℕ => minLymWeight (Fin n)) = fun _ => (1 : ℝ) :=
    funext fun n => (h n).trans minimum_zero
  have ht := tendsto_minLymWeight_fin
  rw [hfun] at ht
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have heq := tendsto_nhds_unique hconst ht
  norm_num at heq

private abbrev sequenceSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def convergenceArena : Arena where
  signature := sequenceSignature
  Law R := Tendsto (fun n : ℕ => R.readout () () n) atTop (𝓝 (1 / 2 : ℝ))

private def zeroSequence : Realization sequenceSignature :=
  realize sequenceSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem zeroSequence_rejected : ¬ convergenceArena.Law zeroSequence := by
  intro h
  change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) at h
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have heq := tendsto_nhds_unique hzero h
  norm_num at heq

private def limitFamily : Registration convergenceArena (type_of% tendsto_minLymWeight_fin) where
  actual := realize sequenceSignature (fun _ _ n => minLymWeight (Fin n)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨tendsto_minLymWeight_fin, zeroSequence, zeroSequence_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    convergenceArena.Law _ zeroSequence zeroSequence_rejected
  dependence := by
    intro _
    obtain ⟨n, hn⟩ := minimum_varies
    exact ⟨(), n, (0 : ℕ), hn⟩

def limitRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (tendsto_minLymWeight_fin) (Realization sequenceSignature) Unit Unit where
  unitName := Lean.Name.str ``tendsto_minLymWeight_fin "__information_unit"
  realizationName := ``limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨convergenceArena⟩
  objectArena := .source ⟨convergenceArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source convergenceArena ⟨limitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sequenceSignature
    (fun _ _ n => minLymWeight (Fin n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.LymRankThree.Result
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.LymRankThree.Result
