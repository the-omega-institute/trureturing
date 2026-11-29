import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SpectralGraph.KumarSharmaCentredEnergy

/-! The source energy as a function of the real parameter at each finite graph. -/

noncomputable section

namespace Reg.D5.S3.Combinatorics.SpectralGraph.KumarSharmaCentredEnergy

open _root_.D5.S3.Combinatorics.SpectralGraph.KumarSharmaCentredEnergy
open _root_.D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation (averageDegree)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev Parameters := (V : Type) ×' (_ : Fintype V) ×' (_ : DecidableEq V) ×'
  (G : SimpleGraph V) ×' DecidableRel G.Adj

abbrev signature : Signature where
  Params := Parameters
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def readEnergy (p : Parameters) (α : ℝ) : ℝ :=
  @centredEnergy p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 α

def readTotal (p : Parameters) (α : ℝ) : ℝ :=
  @totalCentredDeletionEnergy p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 α

def actual : Realization signature :=
  realize signature (fun _ => readEnergy) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p α => readTotal p α / 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type} [f : Fintype V] [d : DecidableEq V] (G : SimpleGraph V)
    [j : DecidableRel G.Adj] (α : ℝ), 0 < α → α < 1 → G.Connected →
    ∀ {r : ℕ}, G.IsRegularOfDegree r → 2 ≤ Fintype.card V →
      (totalCentredDeletionEnergy G α = 2 * R.readout () ⟨V, f, d, G, j⟩ α ↔
        Fintype.card V = 2)

abbrev source := type_of% (@result)

theorem source_bridge : source ↔ arena.Law actual := by
  constructor
  · intro h V f d G j α ha hb hc r hreg hn
    exact @h V f d G j α ha hb hc r hreg hn
  · intro h V f d G j α ha hb hc r hreg hn
    exact @h V f d G j α ha hb hc r hreg hn

private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro h
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa only [Fintype.card_fin] using (SimpleGraph.IsRegularOfDegree.top (V := Fin 3))
  have hh := @h (Fin 3) _ _ (⊤ : SimpleGraph (Fin 3)) _ (1 / 2) (by norm_num)
    (by norm_num) SimpleGraph.connected_top 2 hreg (by decide)
  have he : totalCentredDeletionEnergy (⊤ : SimpleGraph (Fin 3)) (1 / 2) =
      2 * rejected.readout () ⟨Fin 3, inferInstance, inferInstance, ⊤, inferInstance⟩ (1 / 2) := by
    change _ = 2 * (totalCentredDeletionEnergy (⊤ : SimpleGraph (Fin 3)) (1 / 2) / 2)
    ring
  have hf := hh.mp he
  simp at hf

private theorem dependence : ObservationalDependence signature actual := by
  classical
  intro i
  let V := Fin 2
  let G : SimpleGraph V := ⊤
  letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  have hc : averageDegree G = 1 := by
    have h := G.sum_degrees_eq_twice_card_edges
    have hdeg (v : V) : G.degree v = 1 := by
      have hu : G.IsUniversal v := fun w hvw => (SimpleGraph.top_adj v w).mpr hvw
      simpa [V] using (G.degree_eq_card_sub_one v).mpr hu
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at h
    change 2 = 2 * G.edgeFinset.card at h
    have hh : G.edgeFinset.card = 1 := by omega
    simp [averageDegree, hh, V]
  refine ⟨⟨V, inferInstance, inferInstance, G, inferInstance⟩, 0, 1, ?_⟩
  change centredEnergy G 0 ≠ centredEnergy G 1
  have h1 : centredMatrix G 1 = (0 : Matrix V V ℝ) := by
    have hD : G.degMatrix ℝ = 1 := by
      have hr : G.IsRegularOfDegree 1 := by
        intro v
        have hu : G.IsUniversal v := fun w hvw => (SimpleGraph.top_adj v w).mpr hvw
        simpa [V] using (G.degree_eq_card_sub_one v).mpr hu
      exact (hr.degMatrix_eq ℝ).trans (Nat.cast_one)
    simp [centredMatrix, hc, hD]
  have h0 : centredMatrix G 0 ≠ (0 : Matrix V V ℝ) := by
    intro hh
    have ha := congrArg (fun A : Matrix V V ℝ => A 0 1) hh
    norm_num [centredMatrix, G, V, SimpleGraph.adjMatrix_apply] at ha
  unfold centredEnergy
  generalize_proofs hz ho
  have hzo : ho.eigenvalues = 0 := ho.eigenvalues_eq_zero_iff.mpr h1
  have hzn : hz.eigenvalues ≠ 0 := hz.eigenvalues_eq_zero_iff.not.mpr h0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hzn
  have hp : 0 < nuclearNorm hz := by
    unfold nuclearNorm
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨j, Finset.mem_univ _, abs_pos.mpr hj⟩
  have he : nuclearNorm ho = 0 := by simp [nuclearNorm, hzo]
  rw [he]
  exact hp.ne'

def family : Registration arena source where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@result), rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim _ _)).elim, rfl, rejected_law⟩
    · intro i
      exact nomatch i
  dependence := dependence

def sourceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.KumarSharmaCentredEnergy.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.KumarSharmaCentredEnergy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (realize signature (fun _ => readEnergy) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.KumarSharmaCentredEnergy
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SpectralGraph.KumarSharmaCentredEnergy
