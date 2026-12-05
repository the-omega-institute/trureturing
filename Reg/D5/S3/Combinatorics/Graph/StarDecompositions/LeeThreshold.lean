import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.StarDecompositions.LeeThreshold
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.StarDecompositions.LeeThreshold
open _root_.D5.S3.Combinatorics.Graph.StarDecompositions
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ k => k * k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
      4 ≤ k →
      G.IsCompleteMultipartite →
      (∀ u v, G.Adj u v → R.readout () () k ≤ G.degree u + G.degree v) →
      Nonempty (StarDecomposition G k)

private theorem rejected_not_law : ¬ arena.{u}.Law rejected := by
  intro h
  let parts := Finite.sharpnessParts 4
  let G := Finite.multipartite parts
  have hm : G.IsCompleteMultipartite :=
    SimpleGraph.completeMultipartiteGraph.isCompleteMultipartite _
  obtain ⟨_, _, hno⟩ := Finite.sharpness_tripartite (k := 4) (by decide)
  let V := Σ i, Fin (parts i)
  let e : ULift.{u} V ≃ V := Equiv.ulift
  let H : SimpleGraph (ULift.{u} V) := G.comap e
  let iso : H ≃g G := ⟨e, Iff.rfl⟩
  let : DecidableRel H.Adj := fun x y =>
    inferInstanceAs (Decidable (G.Adj (e x) (e y)))
  have hH : H.IsCompleteMultipartite := hm.comap iso.toEmbedding
  have hd := h (ULift.{u} V) H 4 (by decide) hH (fun _ _ _ => Nat.zero_le _)
  have hinv : ¬ Nonempty (StarDecomposition H 4) := by
    intro hs
    obtain ⟨d⟩ := hs
    apply hno
    let Slots (v : ULift.{u} V) := (Fin (d.small v) × Fin 4) ⊕ (Fin (d.large v) × Fin 5)
    let reindex : (Σ v : V, Slots (e.symm v)) ≃ (Σ v : ULift.{u} V, Slots v) :=
      Equiv.sigmaCongr e.symm fun v => Equiv.refl (Slots (e.symm v))
    refine ⟨⟨d.small ∘ e.symm, d.large ∘ e.symm,
      reindex.trans (d.pack.trans iso.mapEdgeSet), fun slot => ?_⟩⟩
    apply Sym2.mem_map.mpr
    exact ⟨_, d.center_mem (reindex slot), by
      change e (e.symm slot.1) = slot.1
      exact e.apply_symm_apply _⟩
  exact hinv hd

def source : Registration arena.{u} (type_of% @leeQuestion6i.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨leeQuestion6i, rejected, rejected_not_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_not_law⟩
      intro j h
      have hi : (j : Unit) = (i : Unit) := @Subsingleton.elim Unit inferInstance j i
      exact (h hi).elim
    · intro e
      exact nomatch (e : Empty)
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    exact (show (0 : ℕ) * 0 ≠ 1 * 1 by decide)

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@leeQuestion6i.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.StarDecompositions.LeeThreshold.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.StarDecompositions.LeeThreshold.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k * k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.StarDecompositions.LeeThreshold
    definition := some {
      owner := `D5.S3.Combinatorics.Graph.StarDecompositions.LeeThreshold
      name := `D5.S3.Combinatorics.Graph.StarDecompositions.LeeQuestion6i
      path := #[] }
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.StarDecompositions.LeeThreshold
