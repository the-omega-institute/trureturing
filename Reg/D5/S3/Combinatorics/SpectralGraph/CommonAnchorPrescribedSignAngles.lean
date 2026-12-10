import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles

/-! Spectrum observations for prescribed common-anchor signs. -/

namespace Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles
open _root_.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
open _root_.D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid
open Reg.Support.SingleDependentReadout (sensitivity)
open scoped BigOperators Matrix

noncomputable section

namespace ExactAngle

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (fun _ => Set ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {n : ℕ} (T : Finset (Fin (n + 1))) (_hT : Fin.last n ∉ T)
    (shift ret : Fin (n + 1) → ℝ) (_hs : ∀ k, IsEdgeSign (shift k))
    (_ht : ∀ k, IsEdgeSign (ret k)) (θ r : ℝ) (_hr : 0 < r),
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, SignedSupport T shift ret A ∧
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ readout.readout () n
        (A.map (fun x => (x : ℂ)))) ↔ AngleCriterion T shift ret θ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs : ∀ k : Fin 1, IsEdgeSign (1 : ℝ) := fun _ => Or.inl rfl
  have hcrit : AngleCriterion (∅ : Finset (Fin 1)) (fun _ => 1) (fun _ => 1) 0 := by
    simp [AngleCriterion, signedAngleCriterion, cycleSign]
  obtain ⟨A, _, hmem⟩ := (h (n := 0) ∅ (by simp) _ _ hs hs 0 1 zero_lt_one).2 hcrit
  exact hmem

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change spectrum ℂ (0 : Matrix (Fin 1) (Fin 1) ℂ) ≠ spectrum ℂ 1
  rw [spectrum.zero_eq, spectrum.one_eq]
  intro h
  exact zero_ne_one (Set.singleton_injective h)

def family : Registration arena (type_of% (@signed_spectral_angle)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_spectral_angle, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@signed_spectral_angle) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles.signed_spectral_angle.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles.ExactAngle.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles
    definition := none
    coordinates := #[0]
    readouts := #[{ path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExactAngle

namespace CycleProducts

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (fun _ => Set ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {n : ℕ} (T : Finset (Fin (n + 1))) (_hT : Fin.last n ∉ T)
    (shift ret : Fin (n + 1) → ℝ) (_hs : ∀ k, IsEdgeSign (shift k))
    (_ht : ∀ k, IsEdgeSign (ret k)) (z : ℂ),
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, SignedSupport T shift ret A ∧
      z ∈ readout.readout () n (A.map (fun x => (x : ℂ)))) ↔
    ∃ (x : T → ℝ) (y : ℝ), (∀ j, 0 < x j) ∧ 0 < y ∧
      z ^ (n + 1) =
        (∑ j : T, (↑(cycleSign shift ret j * x j) : ℂ) * z ^ (n - j.val.val)) +
          (↑(cycleSign shift ret (Fin.last n) * y) : ℂ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs : ∀ k : Fin 1, IsEdgeSign (1 : ℝ) := fun _ => Or.inl rfl
  obtain ⟨A, _, hmem⟩ := (h (n := 0) ∅ (by simp) _ _ hs hs 1).2
    ⟨fun _ => 1, 1, fun _ => zero_lt_one, zero_lt_one, by simp [cycleSign]⟩
  exact hmem

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change spectrum ℂ (0 : Matrix (Fin 1) (Fin 1) ℂ) ≠ spectrum ℂ 1
  rw [spectrum.zero_eq, spectrum.one_eq]
  intro h
  exact zero_ne_one (Set.singleton_injective h)

def family : Registration arena (type_of% (@signed_spectrum_iff_cycle_products)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_spectrum_iff_cycle_products, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@signed_spectrum_iff_cycle_products) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles.signed_spectrum_iff_cycle_products.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles.CycleProducts.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles
    definition := none
    coordinates := #[0]
    readouts := #[{ path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CycleProducts

namespace GridCell

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (fun _ => Set ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ {n : ℕ} (T : Finset (Fin (n + 1))) (_hT : Fin.last n ∉ T)
    (shift ret : Fin (n + 1) → ℝ) (_hs : ∀ k, IsEdgeSign (shift k))
    (_ht : ∀ k, IsEdgeSign (ret k)) {U : Set ℝ} (_hU : IsPreconnected U)
    (_hinside : U ⊆ Set.Ioo (0 : ℝ) Real.pi) (_hgrid : Disjoint U (angleGrid (n + 1)))
    {θ φ : ℝ} (_hθ : θ ∈ U) (_hφ : φ ∈ U) (r t : ℝ) (_hr : 0 < r) (_ht' : 0 < t),
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, SignedSupport T shift ret A ∧
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ readout.readout () n
        (A.map (fun x => (x : ℂ)))) ↔
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, SignedSupport T shift ret A ∧
      (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ spectrum ℂ
        (A.map (fun x => (x : ℂ))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs : ∀ k : Fin 1, IsEdgeSign (1 : ℝ) := fun _ => Or.inl rfl
  let U : Set ℝ := {Real.pi / 2}
  have hinside : U ⊆ Set.Ioo (0 : ℝ) Real.pi := by
    intro x hx
    have hx' : x = Real.pi / 2 := hx
    rw [hx']
    constructor <;> linarith [Real.pi_pos]
  have hgrid : Disjoint U (angleGrid 1) := by
    apply Set.disjoint_left.mpr
    intro x hx hg
    have hx' : x = Real.pi / 2 := hx
    obtain ⟨d, hd, hd', k, hk, hval⟩ := hg
    have hd1 : d = 1 := by omega
    subst d
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> norm_num at hval <;> linarith [Real.pi_pos]
  have hA : SignedSupport (∅ : Finset (Fin 1)) (fun _ => 1) (fun _ => 1) 1 := by
    simp [SignedSupport, ExactSupport, AllowedArc, Fin.forall_fin_succ, Matrix.one_apply]
  have hg := (h (n := 0) ∅ (by simp) _ _ hs hs (U := U)
    (isPreconnected_singleton) hinside hgrid (θ := Real.pi / 2) (φ := Real.pi / 2)
    (by simp [U]) (by simp [U]) 1 1 zero_lt_one zero_lt_one).1
    ⟨1, hA, by trivial⟩
  have hc := (signed_spectral_angle (n := 0) ∅ (by simp) _ _ hs hs
    (Real.pi / 2) 1 zero_lt_one).1 hg
  simp [AngleCriterion, signedAngleCriterion, cycleSign, Real.sin_pi_div_two] at hc

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change spectrum ℂ (0 : Matrix (Fin 1) (Fin 1) ℂ) ≠ spectrum ℂ 1
  rw [spectrum.zero_eq, spectrum.one_eq]
  intro h
  exact zero_ne_one (Set.singleton_injective h)

def family : Registration arena (type_of% (@signed_spectral_angle_iff_on_grid_cell)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_spectral_angle_iff_on_grid_cell, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@signed_spectral_angle_iff_on_grid_cell) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles.signed_spectral_angle_iff_on_grid_cell.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles.GridCell.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => spectrum ℂ A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles
    definition := none
    coordinates := #[0]
    readouts := #[{ path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GridCell

end
end Reg.D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles
