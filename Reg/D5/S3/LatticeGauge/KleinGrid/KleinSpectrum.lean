import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.KleinSpectrum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the row holonomy in the spectrum and of the operator on the double cover. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.KleinSpectrum

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open _root_.D5.S3.LatticeGauge.KleinGrid.GaugeForm
open _root_.D5.S3.LatticeGauge.KleinGrid.WeightClasses
open _root_.D5.S3.LatticeGauge.KleinGrid.TwistedModes
open _root_.D5.S3.LatticeGauge.KleinGrid.KleinSpectrum
open private exists_klein_weight from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open Finset
open scoped Real

/-- The weight with the constant real value `c` on all edges of `K_{n,m}`. -/
private def constWeight (n m : ℕ) (c : ℝ) : KleinWeight n m where
  hor _ _ := c
  ver _ _ := c
  hor_t _ _ := rfl
  ver_t _ _ := rfl
  hor_g _ _ := (Complex.conj_ofReal c).symm
  ver_g _ _ := rfl

/-- The constant function `1` on `K_{n,m}`. -/
private def constOne (n m : ℕ) : kleinSpace n m 1 1 :=
  ⟨fun _ _ => 1, fun _ _ => (one_mul 1).symm, fun _ _ => (one_mul 1).symm⟩

namespace KleinSpectrumLaw

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, ℕ) (fun p => KleinFluxWeight p.1 p.2) (fun _ => ℂ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨n, _⟩ s => rowHol n s.hor 0) (fun e => nomatch e)

/-- The row holonomy that selects the angles of the eigenvalues of `D²` is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (_ : Even (n * m))
    {α : ℝ} (_ : colHol m s.ver = Complex.exp (α * Complex.I)),
    ((s.D ^ 2).charpoly.roots =
      (range (2 * m)).val.bind fun k => (theta n (R.readout () ⟨n, m⟩ s) k).val.map fun θ =>
        ((4 * Real.cos θ ^ 2 + 4 * Real.cos (phi m α k) ^ 2 : ℝ) : ℂ)) ∧
    (Even n → s.D.charpoly.roots =
      ((range (2 * m)).val.bind fun k =>
        ((theta n (rowHol n s.hor 0) k).filter fun θ => θ < π / 2).val.bind fun θ =>
          {((2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2) : ℝ) : ℂ),
            ((-(2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2)) : ℝ) : ℂ)}) +
      ((range (2 * m)).filter fun k => π / 2 ∈ theta n (rowHol n s.hor 0) k).val.map fun k =>
        (((-1) ^ k * (2 * Real.cos (phi m α k)) : ℝ) : ℂ)) ∧
    (Odd n → s.D.charpoly.roots =
      (range m).val.bind fun k => (theta n (rowHol n s.hor 0) k).val.bind fun θ =>
          {((2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2) : ℝ) : ℂ),
            ((-(2 * √(Real.cos θ ^ 2 + Real.cos (phi m α k) ^ 2)) : ℝ) : ℂ)})

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law (refWeight 2 2 (by decide)) (by decide) (α := 0)
    (by simp [colHol, refWeight, refVer])).1
  have h0 : ∀ k, theta 2 0 k = ∅ := fun k => by simp [theta, Complex.exp_ne_zero]
  have h1 : ((refWeight 2 2 (by decide)).D ^ 2).charpoly.roots = 0 := by
    rw [h]
    simp [rejected, realize, h0]
  have h2 := (IsAlgClosed.splits ((refWeight 2 2 (by decide)).D ^
    2).charpoly).natDegree_eq_card_roots
  rw [h1, LinearMap.charpoly_natDegree,
    (klein_mode_basis 2 2 (h := 1) (κ := 1) (Or.inl rfl) (α := 0) (by simp)).2] at h2
  norm_num at h2

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨s, h1, -⟩ := exists_klein_weight (n := 2) (m := 2) (S := signs) inferInstance
    (h := 1) (κ := 1) (Or.inl rfl) (by norm_num) (Or.inl rfl)
  obtain ⟨t, h2, -⟩ := exists_klein_weight (n := 2) (m := 2) (S := signs) inferInstance
    (h := -1) (κ := 1) (Or.inr rfl) (by norm_num) (Or.inl rfl)
  refine ⟨⟨2, 2⟩, s, t, ?_⟩
  change rowHol 2 s.hor 0 ≠ rowHol 2 t.hor 0
  rw [h1, h2]
  norm_num

noncomputable def source : Registration arena (type_of% @klein_spectrum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_spectrum, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_spectrum)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_spectrum "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨n, _⟩ s => rowHol n s.hor 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.KleinSpectrum
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinSpectrumLaw

namespace KleinDoubleCover

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℂ,
        ℂ) (fun p => KleinWeight p.1 p.2.1) (fun p => Module.End ℂ (torusSpace p.1 (2 *
          p.2.1) p.2.2.1 (p.2.2.2 ^ 2)))

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨_, _, h, κ⟩ s => (cover s).op h (κ ^ 2)) (fun e => nomatch e)

/-- The operator on the double cover is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} (s : KleinWeight n m) {h κ : ℂ} (_ : h = 1 ∨ h = -1),
    (∃ Ψ : (kleinSpace n m h κ × kleinSpace n m h (-κ)) ≃ₗ[ℂ] torusSpace n (2 * m) h (κ ^ 2),
      (∀ f g, (Ψ (f, g) : ℤ → ℤ → ℂ) = (f : ℤ → ℤ → ℂ) + (g : ℤ → ℤ → ℂ)) ∧
      ∀ f g, R.readout () ⟨n, m, h, κ⟩ s (Ψ (f, g)) = Ψ (s.op h κ f, s.op h (-κ) g)) ∧
    ∀ F : ℤ → ℤ → ℂ, F ∈ kleinSpace n m h κ ↔
      F ∈ torusSpace n (2 * m) h (κ ^ 2) ∧ ∀ u v, F (-u) (v + m) = κ * F u v

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨Ψ, -, h⟩ :=
    (law (n := 1) (m := 1) (constWeight 1 1 1) (h := 1) (κ := 1) (Or.inl rfl)).1
  have h1 := Ψ.map_eq_zero_iff.mp ((h (constOne 1 1) 0).symm.trans (LinearMap.zero_apply _))
  have h2 := congrFun (congrFun (congrArg Subtype.val (congrArg Prod.fst h1)) 0) 0
  norm_num [constWeight, constOne, KleinWeight.op, hop] at h2

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, 1, 1⟩, constWeight 1 1 1, constWeight 1 1 0, fun h => ?_⟩
  have h1 := congrFun (congrFun (congrArg Subtype.val (LinearMap.congr_fun h
    ⟨fun _ _ => 1, fun _ _ => (one_mul 1).symm, fun _ _ => by norm_num⟩)) 0) 0
  norm_num [actual, realize, constWeight, cover, TorusWeight.op, hop] at h1

noncomputable def source : Registration arena (type_of% @klein_double_cover) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_double_cover, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_double_cover)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_double_cover "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨_, _, h, κ⟩ s => (cover s).op h (κ ^ 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.KleinSpectrum
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinDoubleCover

end Reg.D5.S3.LatticeGauge.KleinGrid.KleinSpectrum
