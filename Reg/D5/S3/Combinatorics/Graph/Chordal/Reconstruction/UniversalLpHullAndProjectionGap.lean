import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.UniversalLpHullAndProjectionGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The chordal reconstruction cap retains its power and dimension dependence. -/

set_option autoImplicit false

universe u v

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.UniversalLpHullAndProjectionGap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph SimpleGraph.LpHullGap
open SimpleGraph.ChordalResidualExtension (Skew Triangle holonomy)

noncomputable section

private abbrev sig : Signature where
  Params := ℝ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization sig :=
  realize sig (fun _ p d => 2 * (2 * (d : ℝ) / (d + 1)) ^ (1 / p))
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ p d => -(2 * (2 * (d : ℝ) / (d + 1)) ^ (1 / p)))
    (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ {V : Type u} [Finite V] {G : SimpleGraph V}
    (_hG : G.IsChordal) {d : ℕ} (_hd : 1 ≤ d) {p : ℝ} (_hp : 1 ≤ p) (_hp₂ : p ≤ 2)
    (g : V → V → CoordinateSpace p d) (_hg : ∀ x y, g y x = -g x y)
    (_ht : ∀ x y z, Triangle G x y z → ‖g x y + g y z - g x z‖ ≤ 1),
    ∃ f : V → CoordinateSpace p d, ∀ x y, G.Adj x y →
      ‖g x y + f x - f y‖ ≤ R.readout () p d

private abbrev arena : Arena := ⟨sig, law.{u}⟩

private theorem chordal_two : (⊤ : SimpleGraph (ULift.{u} (Fin 2))).IsChordal := by
  intro v c hc hlen
  have hcard := hc.support_nodup.length_le_card
  rw [List.length_tail, c.length_support] at hcard
  simp only [Fintype.card_ulift, Fintype.card_fin] at hcard
  omega

private theorem rejected_law : ¬ law.{u} rejected := by
  letI : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by norm_num⟩
  intro h
  let V := ULift.{u} (Fin 2)
  let g : V → V → CoordinateSpace 1 1 := fun _ _ => 0
  obtain ⟨f, hf⟩ := h (V := V) (G := ⊤) chordal_two (d := 1) (by norm_num)
    (p := 1) (by norm_num) (by norm_num) g (by simp [g]) (by simp [g])
  have hab : (⊤ : SimpleGraph V).Adj ⟨0⟩ ⟨1⟩ := by
    change (⟨0⟩ : V) ≠ ⟨1⟩
    decide
  have he := hf ⟨0⟩ ⟨1⟩ hab
  norm_num [rejected, realize] at he
  linarith [norm_nonneg (g ⟨0⟩ ⟨1⟩ + f ⟨0⟩ - f ⟨1⟩)]

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨1, 1, 2, ?_⟩
  norm_num [actual, realize]

def lpFamily : Registration arena.{u} (type_of% (@lp_chordal_reconstruction_le.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lp_chordal_reconstruction_le.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro other hne
      exact (hne (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence


private abbrev hullSig : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def hullActual : Realization hullSig :=
  realize hullSig (fun _ _ r => 4 * r) (fun e => nomatch e)

private def hullRejected : Realization hullSig :=
  realize hullSig (fun _ _ r => -(4 * r)) (fun e => nomatch e)

private abbrev hullLaw (R : Realization hullSig) : Prop :=
  ∀ {V : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite V] {G : SimpleGraph V} (_hG : G.IsChordal)
    (g : V → V → E) (_hg : Skew g)
    (_ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1)
    (r : ℝ) (_hr : 1 / 2 ≤ r)
    (_hcenter : ∀ s : Finset E, s.Nonempty →
      (∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 2) →
      ∃ c ∈ convexHull ℝ (s : Set E), ∀ y ∈ s, ‖y - c‖ ≤ 2 * r),
    ∃ f : V → E, ∀ x y, G.Adj x y →
      ‖g x y + f x - f y‖ ≤ R.readout () () r

private abbrev hullArena : Arena := ⟨hullSig, hullLaw.{u, v}⟩

private theorem hull_rejected_law : ¬ hullLaw.{u, v} hullRejected := by
  classical
  intro h
  let V := ULift.{u} (Fin 2)
  let E := ULift.{v} (Fin 0 → ℝ)
  let g : V → V → E := fun _ _ => 0
  have hcenter : ∀ s : Finset E, s.Nonempty →
      (∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 2) →
      ∃ c ∈ convexHull ℝ (s : Set E), ∀ y ∈ s, ‖y - c‖ ≤ 2 * (1 : ℝ) := by
    intro s hs _
    obtain ⟨c, hc⟩ := hs
    refine ⟨c, subset_convexHull ℝ (s : Set E) hc, fun y _ => ?_⟩
    rw [Subsingleton.elim y c, sub_self, norm_zero]
    norm_num
  obtain ⟨f, hf⟩ := h (V := V) (E := E) (G := ⊤) chordal_two g
    (by simp [g, Skew]) (by simp [g, holonomy]) 1 (by norm_num) hcenter
  have hab : (⊤ : SimpleGraph V).Adj ⟨0⟩ ⟨1⟩ := by
    change (⟨0⟩ : V) ≠ ⟨1⟩
    decide
  have he := hf ⟨0⟩ ⟨1⟩ hab
  change ‖g ⟨0⟩ ⟨1⟩ + f ⟨0⟩ - f ⟨1⟩‖ ≤ -(4 * (1 : ℝ)) at he
  linarith [norm_nonneg (g ⟨0⟩ ⟨1⟩ + f ⟨0⟩ - f ⟨1⟩)]

def hullFamily : Registration hullArena.{u, v}
    (type_of% (@chordal_reconstruction_le_four_mul_hull_radius.{u, v})) where
  actual := hullActual
  bridge := Iff.rfl
  variation := ⟨@chordal_reconstruction_le_four_mul_hull_radius.{u, v},
    hullRejected, hull_rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨hullRejected, ?_, rfl, hull_rejected_law⟩
      intro other hne
      exact (hne (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨(), 1, 2, ?_⟩
    change 4 * (1 : ℝ) ≠ 4 * (2 : ℝ)
    norm_num

def hullRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@chordal_reconstruction_le_four_mul_hull_radius.{u, v})
    (Realization hullSig) Unit Unit where
  unitName := `SimpleGraph.chordal_reconstruction_le_four_mul_hull_radius.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.UniversalLpHullAndProjectionGap.hullFamily
  realizationSource := none
  generated := false
  arena := .source ⟨hullArena⟩
  objectArena := .source ⟨hullArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source hullArena ⟨hullFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize hullSig hullActual.readout hullActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.UniversalLpHullAndProjectionGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body", "body", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.UniversalLpHullAndProjectionGap
