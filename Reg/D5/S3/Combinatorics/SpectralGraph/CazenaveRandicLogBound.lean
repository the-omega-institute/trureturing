import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SpectralGraph.CazenaveRandicLogBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace Reg.D5.S3.Combinatorics.SpectralGraph.CazenaveRandicLogBound

open LeanInformationAudit Finset SimpleGraph
open _root_.D5.S3.Combinatorics.SpectralGraph.CazenaveRandicLogBound
open _root_.D5.S3.Combinatorics.SpectralGraph.CazenaveRandicSpectralBound (adjEig randic)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section
attribute [local instance] Classical.propDecidable

private abbrev signature : Signature where
  Params := ℕ
  State n := SimpleGraph (Fin (n+2))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature
    (fun _ n G => ((univ : Finset (Fin (n+2))).image (score G)).max'
      (univ_nonempty.image _)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature
    (fun _ _ G => adjEig G 1 + edgeSpread G / (8 * (G.maxDegree : ℝ)^3) +
      ((G.maxDegree : ℝ) - 1) / (2 * G.maxDegree)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {n : ℕ} (G : SimpleGraph (Fin (n+2))), G.Connected →
    adjEig G 1 + edgeSpread G / (8 * (G.maxDegree : ℝ)^3) +
      ((G.maxDegree : ℝ) - 1) / (2 * G.maxDegree) < r.readout () n G

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl _) (h (n := 0) ⊤ SimpleGraph.connected_top)

set_option linter.style.haveILetI false in
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  let B : SimpleGraph (Fin (0+2)) := ⊥
  let T : SimpleGraph (Fin (0+2)) := ⊤
  letI : DecidableRel B.Adj := fun _ _ => Classical.propDecidable _
  letI : DecidableRel T.Adj := fun _ _ => Classical.propDecidable _
  refine ⟨0, B, T, ?_⟩
  have hBd (v : Fin (0+2)) : B.degree v = 0 := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    simp [B]
  have hTd (v : Fin (0+2)) : T.degree v = 1 := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    have he : ((univ : Finset (Fin (0+2))).filter fun w => T.Adj v w) =
        univ.erase v := by
      ext w
      simp [T, ne_comm]
    rw [he, card_erase_of_mem (mem_univ v)]
    rfl
  have hb (v : Fin (0+2)) : score B v = 0 := by
    simp [score, randic, hBd]
    exact sum_eq_zero fun e _ => by induction e using Sym2.inductionOn; rfl
  have ht (v : Fin (0+2)) : score T v = randic T := by
    norm_num [score, hTd]
  have hB : actual.readout () 0 B = 0 := by
    simp only [actual, realize]
    apply le_antisymm
    · apply max'_le
      intro x hx
      obtain ⟨v, _, rfl⟩ := mem_image.mp hx
      exact (hb v).le
    · have h := le_max' ((univ : Finset (Fin (0+2))).image (score B))
        (score B 0) (mem_image.mpr ⟨0, mem_univ _, rfl⟩)
      exact (hb 0).ge.trans h
  have hR : 0 < randic T := by
    unfold randic
    apply sum_pos'
    · intro e _
      induction e using Sym2.inductionOn
      change 0 ≤ 1 / Real.sqrt (_ : ℝ)
      exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
    · refine ⟨s(0, 1), ?_, ?_⟩
      · simp [T]
      · change 0 < 1 / Real.sqrt ((T.degree 0 : ℝ) * (T.degree 1 : ℝ))
        norm_num [hTd]
  have hT : 0 < actual.readout () 0 T := by
    have h := le_max' ((univ : Finset (Fin (0+2))).image (score T))
      (score T 0) (mem_image.mpr ⟨0, mem_univ _, rfl⟩)
    simp only [actual, realize]
    exact hR.trans_le ((ht 0).ge.trans h)
  rw [hB]
  exact hT.ne

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact False.elim (h (Subsingleton.elim _ _))
    · intro i
      exact nomatch i
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CazenaveRandicLogBound.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CazenaveRandicLogBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ n G => ((univ : Finset (Fin (n+2))).image (score G)).max'
      (univ_nonempty.image _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CazenaveRandicLogBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

end
end Reg.D5.S3.Combinatorics.SpectralGraph.CazenaveRandicLogBound
