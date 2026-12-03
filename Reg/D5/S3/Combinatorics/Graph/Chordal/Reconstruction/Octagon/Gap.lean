import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Gap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The size-dependent octagonal deficit appears in both the flow and potential bounds. -/

set_option autoImplicit false

universe u

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Gap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit OctagonReconstruction SimpleGraph SimpleGraph.PinnedFlow

noncomputable section

private abbrev Params := Σ V : Type u, Fintype V

private abbrev sig : Signature where
  Params := Params.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization sig.{u} :=
  realize sig (fun _ p S => by
    letI : Fintype p.1 := p.2
    exact incidenceGap (2 * (Fintype.card p.1 - S.card))) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 4) (fun e => nomatch e)

private abbrev flowLaw (R : Realization sig.{u}) : Prop :=
  ∀ {V : Type u} [inst : Fintype V]
    (G : SimpleGraph V) (_hG : G.IsChordal) (S : Finset V) (_hS : G.IsClique (S : Set V))
    (g : V → V → OctagonPlane)
    (_hrev : ∀ u v, G.Adj u v → g v u = -g u v)
    (_htri : ∀ u v z, G.Adj u v → G.Adj v z → G.Adj u z → ‖g u v + g v z - g u z‖ ≤ 1)
    (_hold : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ‖g u v‖ ≤ 1)
    (φ : V → V → Dual OctagonPlane)
    (_hφrev : SimpleGraph.ChordalResidualExtension.Skew φ) (_hφsupp : Supported G φ)
    (_hφbal : ∀ v ∉ S, divergence φ v = 0),
    pairing φ g ≤ (lambda - R.readout () ⟨V, inst⟩ S) * mass φ

private abbrev potentialLaw (R : Realization sig.{u}) : Prop :=
  ∀ {V : Type u} [inst : Fintype V]
    (G : SimpleGraph V) (_hG : G.IsChordal) (S : Finset V) (_hS : G.IsClique (S : Set V))
    (g : V → V → OctagonPlane)
    (_hrev : ∀ u v, G.Adj u v → g v u = -g u v)
    (_htri : ∀ u v z, G.Adj u v → G.Adj v z → G.Adj u z → ‖g u v + g v z - g u z‖ ≤ 1)
    (_hold : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ‖g u v‖ ≤ 1),
    ∃ f : V → OctagonPlane, (∀ v ∈ S, f v = 0) ∧
      ∀ u v, G.Adj u v → ‖g u v + f u - f v‖ ≤ lambda - R.readout () ⟨V, inst⟩ S / 2

private abbrev flowArena : Arena := ⟨sig.{u}, flowLaw⟩
private abbrev potentialArena : Arena := ⟨sig.{u}, potentialLaw⟩

private theorem lambda_lt_two : lambda < 2 := by
  unfold lambda
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]

private theorem chordal_two : (⊤ : SimpleGraph (ULift.{u} (Fin 2))).IsChordal := by
  intro v c hc hlen
  have hcard := hc.support_nodup.length_le_card
  rw [List.length_tail, c.length_support] at hcard
  simp only [Fintype.card_ulift, Fintype.card_fin] at hcard
  omega

private theorem rejected_flow_law : ¬ flowLaw.{u} rejected := by
  classical
  intro h
  let V := ULift.{u} (Fin 2)
  let a : V := ⟨0⟩
  let b : V := ⟨1⟩
  have hab : a ≠ b := fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)
  let C : Finset V := Finset.univ
  let g : V → V → OctagonPlane := 0
  let φ : V → V → Dual OctagonPlane := elementary a b (signedFacet 0)
  have hcl : (⊤ : SimpleGraph V).IsClique (C : Set V) :=
    fun _ _ _ _ hne => hne
  have hskew : SimpleGraph.ChordalResidualExtension.Skew φ :=
    elementary_skew _ _ _
  have hsupp : Supported (⊤ : SimpleGraph V) φ := by
    intro i j hij
    have he : i = j := by simpa using hij
    subst j
    exact hskew.diagonal i
  have hbal : ∀ v ∉ C, divergence φ v = 0 := by simp [C]
  have hpair : pairing φ g = 0 := by simp [pairing, g]
  have hmass : 0 < mass φ := by
    have ht : ‖φ a b‖ = 1 := by simp [φ, elementary, hab, norm_signedFacet]
    have hm : ‖φ a b‖ ≤ ∑ i : V, ∑ j : V, ‖φ i j‖ := by
      refine (Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖φ a j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans ?_
      exact Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    unfold mass
    linarith
  have hfalse := h ⊤ chordal_two C hcl g (by simp [g]) (by simp [g]) (by simp [g]) φ
    hskew hsupp hbal
  change pairing φ g ≤ (lambda - 4) * mass φ at hfalse
  rw [hpair] at hfalse
  exact (mul_neg_of_neg_of_pos (by linarith [lambda_lt_two] : lambda - 4 < 0) hmass).not_ge hfalse

private theorem rejected_potential_law : ¬ potentialLaw.{u} rejected := by
  classical
  intro h
  let V := ULift.{u} (Fin 2)
  let a : V := ⟨0⟩
  let b : V := ⟨1⟩
  have hab : (⊤ : SimpleGraph V).Adj a b :=
    fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)
  let g : V → V → OctagonPlane := 0
  obtain ⟨f, _, hf⟩ := h (V := V) ⊤ chordal_two ∅ (by simp) g
    (by simp [g]) (by simp [g]) (by simp [g])
  have he := hf a b hab
  change ‖g a b + f a - f b‖ ≤ lambda - 4 / 2 at he
  linarith [norm_nonneg (g a b + f a - f b), lambda_lt_two]

private theorem dependence : ObservationalDependence sig.{u} actual := by
  classical
  intro _
  let V := ULift.{u} PUnit
  refine ⟨⟨V, inferInstance⟩, (Finset.univ : Finset V), ∅, ?_⟩
  change incidenceGap (2 * (Fintype.card V - (Finset.univ : Finset V).card)) ≠
    incidenceGap (2 * (Fintype.card V - (∅ : Finset V).card))
  have h := incidenceGap_pos 0
  simp only [Finset.card_univ, Finset.card_empty, Nat.sub_self, Nat.sub_zero, mul_zero]
  have hcard : Fintype.card V = 1 := by simp [V]
  rw [hcard, mul_one]
  norm_num [incidenceGap] at h ⊢
  linarith

def flowFamily : Registration flowArena.{u} (type_of% (@pinned_flow_pairing_le.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pinned_flow_pairing_le, rejected, rejected_flow_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_flow_law⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def potentialFamily : Registration potentialArena.{u}
    (type_of% (@exists_pinned_octagon_strict_fit.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_pinned_octagon_strict_fit, rejected, rejected_potential_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_potential_law⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence


def flowRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@pinned_flow_pairing_le.{u}) (Realization sig.{u}) Type Unit where
  unitName := `OctagonReconstruction.pinned_flow_pairing_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Gap.flowFamily
  realizationSource := none
  generated := false
  arena := .source ⟨flowArena⟩
  objectArena := .source ⟨flowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source flowArena ⟨flowFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Gap
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def potentialRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@exists_pinned_octagon_strict_fit.{u}) (Realization sig.{u}) Type Unit where
  unitName := `OctagonReconstruction.exists_pinned_octagon_strict_fit.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Gap.potentialFamily
  realizationSource := none
  generated := false
  arena := .source ⟨potentialArena⟩
  objectArena := .source ⟨potentialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source potentialArena ⟨potentialFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Gap
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Gap
