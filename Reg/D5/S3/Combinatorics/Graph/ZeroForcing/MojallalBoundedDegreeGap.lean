import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.ZeroForcing.MojallalBoundedDegreeGap
import Reg.Support.DependentFamily

/-! # Ordinary zero-forcing readout for the connected degree-bounded fort-packing gap -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ZeroForcing.MojallalBoundedDegreeGap

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (zeroForcingNumber)
open _root_.D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort finiteNeighbors)
open _root_.D5.S3.Combinatorics.Graph.Forts
open _root_.D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61 (fractionalZeroForcing)
open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.MojallalBoundedDegreeGap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace Ordinary

private abbrev signature : Signature where
  Params := Type
  State V := SimpleGraph V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ V G => @zeroForcingNumber V G) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ B : ℝ, ∃ (V : Type) (f : Fintype V) (d : DecidableEq V)
    (G : SimpleGraph V) (a : DecidableRel G.Adj),
    letI : Fintype V := f
    letI : DecidableEq V := d
    letI : DecidableRel G.Adj := a
    G.Connected ∧ (∀ v, G.degree v ≤ 15) ∧
      @fractionalZeroForcing V f d G a = (R.readout () V G : ℝ) ∧
      B < (R.readout () V G : ℝ) - (@fortPackingNumber V f d G a : ℝ)

private def intervention : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected : ¬ arena.Law intervention := by
  intro law
  obtain ⟨V, f, d, G, a, _, _, _, hgap⟩ := law 0
  change (0 : ℝ) < ((0 : ℕ) : ℝ) - (@fortPackingNumber V f d G a : ℝ) at hgap
  rw [Nat.cast_zero] at hgap
  have hp : (0 : ℝ) ≤ (@fortPackingNumber V f d G a : ℝ) := Nat.cast_nonneg _
  exact (not_lt_of_ge (sub_nonpos.mpr hp)) hgap

private theorem edgelessOrdinary (V : Type) [Fintype V] :
    zeroForcingNumber (⊥ : SimpleGraph V) = Fintype.card V := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_minimum_transversal (⊥ : SimpleGraph V)
  have hfull : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    have hfort : IsFort (⊥ : SimpleGraph V) {v} := by
      simp [IsFort, finiteNeighbors, SimpleGraph.bot_adj]
    obtain ⟨x, hx⟩ := hS hfort
    obtain ⟨hxS, hxv⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_singleton.mp hxv) ▸ hxS
  simpa [hfull] using hcard.symm

private theorem boundedReadoutWitnesses :
    (∀ v, (graph 1).degree v ≤ 15) ∧
      (∀ v : Vertex 1, (⊥ : SimpleGraph (Vertex 1)).degree v ≤ 15) ∧
      zeroForcingNumber (graph 1) ≠ zeroForcingNumber (⊥ : SimpleGraph (Vertex 1)) := by
  refine ⟨graph_degree_le 1, ?_, ?_⟩
  · intro v
    simpa only [SimpleGraph.bot_degree] using Nat.zero_le 15
  · have horder : Fintype.card (Vertex 1) = 14 := by
      change Fintype.card (Fin 1 × ApexTwoLeaves.Vertex (Fin 11)) = 14
      simp [ApexTwoLeaves.Vertex, Fintype.card_prod, Fintype.card_sum]
    rw [(graph_values 1).2.2, edgelessOrdinary, horder]
    decide

def evidence :
    Registration arena
      (type_of% unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking, intervention, rejected⟩
  sensitivity :=
    ⟨fun i => ⟨intervention, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩,
      fun e => nomatch e⟩
  dependence := by
    intro _
    exact ⟨Vertex 1, graph 1, ⊥, boundedReadoutWitnesses.2.2⟩

/-- The ordinary readout is shared by the equality and the strict gap. -/
def endpointRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 1, 0, 0, 0, 0, 0}
      (@unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking)
      (Realization signature) Unit Unit where
  unitName :=
    Lean.Name.str ``unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking
      "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ V G => @zeroForcingNumber V G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroForcing.MojallalBoundedDegreeGap
    definition := none
    coordinates := #[1]
    readouts := #[{
      -- Enter the five existentials, then select the ordinary number in the gap minuend.
      -- The local instance bindings are inlined by letI elaboration.
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Ordinary

end

end Reg.D5.S3.Combinatorics.Graph.ZeroForcing.MojallalBoundedDegreeGap
