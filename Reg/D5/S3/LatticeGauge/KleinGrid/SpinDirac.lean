import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.SpinDirac
import D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of a flux operator and of the pin type in the lattice Dirac operator. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.SpinDirac

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open _root_.D5.S3.LatticeGauge.KleinGrid.GaugeForm
open _root_.D5.S3.LatticeGauge.KleinGrid.WeightClasses
open _root_.D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
open _root_.D5.S3.LatticeGauge.KleinGrid.PinStructures
open _root_.D5.S3.LatticeGauge.KleinGrid.SpinDirac
open private exists_klein_weight from D5.S3.LatticeGauge.KleinGrid.WeightClasses

private abbrev sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private abbrev sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private theorem pauli : IsCliffordPair sigmaZ sigmaX := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigmaZ, sigmaX, Matrix.mul_apply]

/-- The constant function `1` on `K_{n,m}`. -/
private def constOne (n m : ℕ) : kleinSpace n m 1 1 :=
  ⟨fun _ _ => 1, fun _ _ => (one_mul 1).symm, fun _ _ => (one_mul 1).symm⟩

namespace DiracEquiv

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, ℕ) (fun p => KleinFluxWeight p.1 p.2) (fun p => Module.End ℂ (kleinSpace p.1 p.2 1 1))

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ s => s.D) (fun e => nomatch e)

/-- The operator of the first flux weight is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℂ} (hγ : IsCliffordPair γ₁ γ₂) (_ : Even n)
    {ε c : ℂ} (s s' : KleinFluxWeight n m)
    (_ : rowHol n s.hor 0 = ε * (-1) ^ (n / 2)) (_ : rowHol n s'.hor 0 = ε * (-1) ^ (n / 2))
    (_ : colHol m s.ver = c * Complex.I ^ (-(m : ℤ)))
    (_ : colHol m s'.ver = -(-1) ^ m * (c * Complex.I ^ (-(m : ℤ)))),
    ∃ Φ : (kleinSpace n m 1 1 × kleinSpace n m 1 1) ≃ₗ[ℂ] spinorSpace n m γ₂ ε c,
      (∀ f u v, ∑ i, ‖(Φ f : ℤ → ℤ → Fin 2 → ℂ) u v i‖ ^ 2 =
        ‖(f.1 : ℤ → ℤ → ℂ) u v‖ ^ 2 + ‖(f.2 : ℤ → ℤ → ℂ) u v‖ ^ 2) ∧
      ∀ f, dirac hγ n m ε c (Φ f) = Φ (R.readout () ⟨n, m⟩ s f.1, s'.D f.2)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨s, h1, h2, -⟩ := exists_klein_weight (n := 2) (m := 2) (S := signs) inferInstance
    (h := 1) (κ := -1) (Or.inl rfl) (by norm_num) (Or.inr rfl)
  obtain ⟨t, h3, h4, -⟩ := exists_klein_weight (n := 2) (m := 2) (S := signs) inferInstance
    (h := 1) (κ := 1) (Or.inl rfl) (by norm_num) (Or.inl rfl)
  have hI : Complex.I ^ (-((2 : ℕ) : ℤ)) = -1 := by
    rw [zpow_neg, zpow_natCast, Complex.I_sq]
    norm_num
  obtain ⟨Φ, -, h⟩ := law pauli (by decide) (ε := -1) (c := 1) s t (by rw [h1]; norm_num)
    (by rw [h3]; norm_num) (by rw [h2, hI]; norm_num) (by rw [h4, hI]; norm_num)
  have h5 := h (constOne 2 2, 0)
  have h6 : (rejected.readout () ⟨2, 2⟩ s (constOne 2 2), t.D 0) = 0 := by
    rw [map_zero]
    rfl
  have h7 := dirac_zero_modes (n := 2) (m := 2) pauli (by decide) (ε := -1) (c := 1) (by simp)
  have : Module.Finite ℂ (spinorSpace 2 2 sigmaX (-1) 1) := Module.Finite.equiv Φ
  rw [ite_eq_right (by norm_num), Submodule.finrank_eq_zero] at h7
  have h8 : Φ (constOne 2 2, 0) ∈ LinearMap.ker (dirac pauli 2 2 (-1) 1) := by
    rw [LinearMap.mem_ker, h5]
    exact (congrArg Φ h6).trans (map_zero Φ)
  rw [h7, Submodule.mem_bot, Φ.map_eq_zero_iff] at h8
  have h9 := congrFun (congrFun (congrArg Subtype.val (congrArg Prod.fst h8)) 0) 0
  norm_num [constOne] at h9

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨s, h1, h2, -⟩ := exists_klein_weight (n := 2) (m := 2) (S := signs) inferInstance
    (h := -1) (κ := 1) (Or.inr rfl) (by norm_num) (Or.inl rfl)
  obtain ⟨t, h3, -⟩ := exists_klein_weight (n := 2) (m := 2) (S := signs) inferInstance
    (h := 1) (κ := 1) (Or.inl rfl) (by norm_num) (Or.inl rfl)
  refine ⟨⟨2, 2⟩, s, t, fun h => ?_⟩
  have h4 : Module.finrank ℂ (LinearMap.ker s.D) = Module.finrank ℂ (LinearMap.ker t.D) :=
    congrArg (fun T : Module.End ℂ (kleinSpace 2 2 1 1) =>
      Module.finrank ℂ (LinearMap.ker T)) h
  rw [(klein_nullity s (by decide)).1, (klein_nullity t (by decide)).1, h1, h2, h3] at h4
  norm_num at h4

noncomputable def source : Registration arena (type_of% @dirac_equiv) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dirac_equiv, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dirac_equiv)
    (Realization signature) Unit Unit where
  unitName := .str ``dirac_equiv "__information_unit"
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
    (realize signature (fun _ _ s => s.D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.SpinDirac
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg",
          "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DiracEquiv

namespace DiracZeroModes

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℂ) (fun _ => ℂ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ c => c ^ 2) (fun e => nomatch e)

/-- The square of the scalar `c` is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℂ} [NeZero n] [NeZero m]
    (hγ : IsCliffordPair γ₁ γ₂) (_ : Even n) {ε c : ℂ} (_ : ‖c‖ = 1),
    Module.finrank ℂ (LinearMap.ker (dirac hγ n m ε c)) =
      if ε = 1 ∧ R.readout () () c = 1 then 4 else 0

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := law (n := 2) (m := 2) pauli (by decide) (ε := 1) (c := 1) (by simp)
  rw [dirac_zero_modes (n := 2) (m := 2) pauli (by decide) (by simp)] at h
  norm_num [rejected, realize] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (0 : ℂ), (1 : ℂ), ?_⟩
  norm_num [actual, realize]

noncomputable def source : Registration arena (type_of% @dirac_zero_modes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dirac_zero_modes, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dirac_zero_modes)
    (Realization signature) Unit Unit where
  unitName := .str ``dirac_zero_modes "__information_unit"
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
    (realize signature (fun _ _ c => c ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.SpinDirac
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "fn", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DiracZeroModes

end Reg.D5.S3.LatticeGauge.KleinGrid.SpinDirac
