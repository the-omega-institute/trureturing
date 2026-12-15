import Reg.D5.S3.Quantum.Recovery.Repetition.OddRound
import D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction

/-! Source-bound readout for exact reconstruction from measured parity. -/

namespace Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction

open scoped BigOperators
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction
open _root_.Reg.D5.S3.Quantum.Recovery.Repetition.OddRound
  (readoutSignature oneRoleSensitivity)

set_option autoImplicit false

noncomputable section

private abbrev sineSignature := readoutSignature Unit (fun _ => ℝ) (fun _ => ℝ)

private def sineActual : Realization sineSignature :=
  realize sineSignature (fun _ _ x => Real.sin x) (fun e => nomatch e)

private def sineRejected : Realization sineSignature :=
  realize sineSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev reconstructIffArena : Arena where
  signature := sineSignature
  Law R := ∀ {m : ℕ} (_h : Even (m + 1)) (_hn : 4 ≤ m + 1)
    (θ : Fin (m + 1) → ℝ),
    CanReconstruct θ ↔ (∏ j, R.readout () () (θ j)) = 0 ∨
      ∀ i j, i ≠ j → Real.cos (θ i) * Real.cos (θ j) = 0

private theorem sineRejected_law : ¬ reconstructIffArena.Law sineRejected := by
  intro law
  have h : Even (3 + 1) := by decide
  have hn : 4 ≤ 3 + 1 := by decide
  let θ : Fin (3 + 1) → ℝ := fun _ => 0
  have hR : CanReconstruct θ := (reconstruct_iff h hn θ).mpr <| Or.inl <| by
    simp [θ]
  rcases (law h hn θ).mp hR with hz | hc
  · change (∏ _ : Fin 4, (1 : ℝ)) = 0 at hz
    simp at hz
  · have hij : (0 : Fin 4) ≠ 1 := by decide
    have hz := hc 0 1 hij
    norm_num [θ, Real.cos_zero] at hz

private theorem sineDependence : ObservationalDependence sineSignature sineActual := by
  intro _
  refine ⟨(), 0, Real.pi / 2, ?_⟩
  change Real.sin 0 ≠ Real.sin (Real.pi / 2)
  rw [Real.sin_zero, Real.sin_pi_div_two]
  exact zero_ne_one

def reconstructIffEvidence : Registration reconstructIffArena (type_of% (@reconstruct_iff)) where
  actual := sineActual
  bridge := Iff.rfl
  variation := ⟨@reconstruct_iff, sineRejected, sineRejected_law⟩
  sensitivity := oneRoleSensitivity (law := reconstructIffArena.Law)
    sineActual sineRejected sineRejected_law
  dependence := sineDependence

def reconstructIffRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@reconstruct_iff) (Realization sineSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction.reconstruct_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction.reconstructIffEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨reconstructIffArena⟩
  objectArena := .source ⟨reconstructIffArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source reconstructIffArena ⟨reconstructIffEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sineSignature (fun _ _ x => Real.sin x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

namespace Minimax
open scoped Matrix ComplexOrder

open _root_.D5.S3.Quantum.Recovery.Repetition.SyndromeContrast (Syndrome bornLaw chiLaw)
open _root_.D5.S3.Estimation.DecisionRisk.DescentDefectBounds (IsRowStochastic)
open _root_.D5.S3.Divergence.ClassicalDPI (channelOutput)
open _root_.D5.S3.TotalVariation.Pinsker (totalVariation)

private abbrev signature := readoutSignature ℕ (fun m => Fin (m + 1) → ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ m θ => parityRecoveryDeficiency (m := m) θ) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (_h : Even (m + 1)) (θ : Fin (m + 1) → ℝ) (err : ℝ),
    (∃ K : Bool → Syndrome m → ℝ, IsRowStochastic K ∧
      ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
        totalVariation (bornLaw θ ρ) (channelOutput K (chiLaw (bornLaw θ ρ))) ≤ err) ↔
    R.readout () m θ ≤ err

private theorem tv_nonneg {A : Type*} [Fintype A] (p q : A → ℝ) :
    0 ≤ totalVariation p q := by
  unfold totalVariation
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem tv_separates {A : Type*} [Fintype A] (p q : A → ℝ)
    (h : totalVariation p q ≤ 0) (s : A) : q s = p s := by
  have hsum : (∑ i, |p i - q i|) ≤ 0 := by
    unfold totalVariation at h
    linarith
  have hs : |p s - q s| ≤ ∑ i, |p i - q i| :=
    Finset.single_le_sum (f := fun i => |p i - q i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ s)
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hs.trans hsum) (abs_nonneg _)))).symm

private theorem zero_deficiency_nonpos : parityRecoveryDeficiency (m := 3) (fun _ => 0) ≤ 0 := by
  let θ : Fin 4 → ℝ := fun _ => 0
  have hev : Even (3 + 1) := by decide
  have hfour : 4 ≤ 3 + 1 := by decide
  have h : CanReconstruct (m := 3) θ := (reconstruct_iff hev hfour θ).mpr <| Or.inl (by simp [θ])
  rcases h with ⟨K, hK, hrows⟩
  apply (parityRecoveryBudget_iff hev θ 0).mp
  refine ⟨K,hK,?_⟩
  intro ρ hρ htr
  unfold totalVariation
  simp [hrows ρ hρ htr]

private theorem quarter_deficiency_pos :
    0 < parityRecoveryDeficiency (m := 3) (fun _ => Real.pi / 4) := by
  let θ : Fin 4 → ℝ := fun _ => Real.pi / 4
  have hev : Even (3 + 1) := by decide
  have hfour : 4 ≤ 3 + 1 := by decide
  have hp : 0 < Real.sqrt (2 : ℝ) / 2 := by positivity
  have hs : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; exact hp
  have hc : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; exact hp
  apply lt_of_not_ge
  intro h
  obtain ⟨K, hK, herr⟩ := (parityRecoveryBudget_iff hev θ 0).mpr h
  have hexact : CanReconstruct (m := 3) θ := ⟨K, hK,
    fun ρ hρ htr s => tv_separates _ _ (herr ρ hρ htr) s⟩
  rcases (reconstruct_iff hev hfour θ).mp hexact with hsin | hcos
  · have hsin' : 0 < ∏ j, Real.sin (θ j) := Finset.prod_pos (fun _ _ => hs)
    exact (ne_of_gt hsin') hsin
  · have hij : (0 : Fin 4) ≠ 1 := by decide
    exact (ne_of_gt (mul_pos hc hc)) (hcos 0 1 hij)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hev : Even (3 + 1) := by decide
  obtain ⟨K, hK, hb⟩ := (law hev (fun _ => 0) (-1)).mpr le_rfl
  let v : Fin 2 → ℂ := ![1, 1]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • Matrix.vecMulVec v (star v)
  have hs : ρ.PosSemidef := (Matrix.posSemidef_vecMulVec_self_star _).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have ht : ρ.trace = 1 := by norm_num [ρ, v, Matrix.trace, Fin.sum_univ_two, Matrix.vecMulVec]
  have hc := hb ρ hs ht
  have hn := tv_nonneg (bornLaw (m := 3) (fun _ => 0) ρ)
    (channelOutput K (chiLaw (bornLaw (m := 3) (fun _ => 0) ρ)))
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨3, (fun _ => 0), (fun _ => Real.pi / 4), ?_⟩
  change parityRecoveryDeficiency (m := 3) (fun _ => 0) ≠
    parityRecoveryDeficiency (m := 3) (fun _ => Real.pi / 4)
  exact ne_of_lt (lt_of_le_of_lt zero_deficiency_nonpos quarter_deficiency_pos)

noncomputable def evidence : Registration arena (type_of% (@parityRecoveryBudget_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@parityRecoveryBudget_iff, rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dependence

noncomputable def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@parityRecoveryBudget_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction.parityRecoveryBudget_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction.Minimax.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ m θ => parityRecoveryDeficiency (m := m) θ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Minimax

end Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction
