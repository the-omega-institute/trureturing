import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of kernels, nullities and zero modes on the Klein-bottle grid. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.KleinZeroModes

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open _root_.D5.S3.LatticeGauge.KleinGrid.GaugeForm
open _root_.D5.S3.LatticeGauge.KleinGrid.WeightClasses
open _root_.D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
open private exists_klein_weight from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open scoped Real

/-- The constant function `1` on `K_{n,m}`. -/
private def constOne (n m : ℕ) : kleinSpace n m 1 1 :=
  ⟨fun _ _ => 1, fun _ _ => (one_mul 1).symm, fun _ _ => (one_mul 1).symm⟩

private theorem exists_weight (h κ : ℂ) (hh : h ∈ signs) (hκ : κ ∈ signs) :
    ∃ s : KleinFluxWeight 2 2, rowHol 2 s.hor 0 = h ∧ colHol 2 s.ver = κ := by
  obtain ⟨s, h1, h2, -⟩ := exists_klein_weight (n := 2) (m := 2) (S := signs) inferInstance
    hh (by rcases hh with rfl | rfl <;> norm_num) hκ
  exact ⟨s, h1, h2⟩

namespace KleinKernel

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℤ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ u => Real.cos (π * u / 2)) (fun e => nomatch e)

/-- The first occurrence of the factor `cos (πu/2)` is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ) [NeZero n] [NeZero m] (hn : Even n),
    (Even m →
      (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2)) ((-1) ^ (m / 2)))).map
          (kleinSpace n m _ _).subtype =
        Submodule.span ℂ
          {fun u v : ℤ => (R.readout () () u : ℂ) * (Real.cos (π * v / 2) : ℂ),
            fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * (Real.sin (π * v / 2) : ℂ)} ∧
      (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2)) (-(-1) ^ (m / 2)))).map
          (kleinSpace n m _ _).subtype =
        Submodule.span ℂ
          {fun u v : ℤ => (Real.sin (π * u / 2) : ℂ) * (Real.sin (π * v / 2) : ℂ),
            fun u v : ℤ => (Real.sin (π * u / 2) : ℂ) * (Real.cos (π * v / 2) : ℂ)}) ∧
    (Odd m → ∀ s : ℝ, s = 1 ∨ s = -1 →
      (LinearMap.ker ((refWeight n m (hn.mul_right m)).op ((-1) ^ (n / 2))
          (Complex.I * s * (-1) ^ ((m - 1) / 2)))).map (kleinSpace n m _ _).subtype =
        Submodule.span ℂ
          {fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * Complex.exp (Complex.I * s * π * v / 2),
            fun u v : ℤ =>
              (Real.sin (π * u / 2) : ℂ) * Complex.exp (-(Complex.I * s * π * v / 2))})

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := ((law 2 2 (by decide)).1 (by decide)).1
  rw [((klein_kernel 2 2 (by decide)).1 (by decide)).1] at h
  have h1 : (fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * (Real.cos (π * v / 2) : ℂ)) ∈
      Submodule.span ℂ
        {fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * (Real.cos (π * v / 2) : ℂ),
          fun u v : ℤ => (Real.cos (π * u / 2) : ℂ) * (Real.sin (π * v / 2) : ℂ)} :=
    Submodule.subset_span (Set.mem_insert _ _)
  rw [h, Submodule.mem_span_pair] at h1
  obtain ⟨a, b, h2⟩ := h1
  have h3 := congrFun (congrFun h2 0) 0
  norm_num [rejected, realize] at h3

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (0 : ℤ), (1 : ℤ), ?_⟩
  norm_num [actual, realize]

noncomputable def source : Registration arena (type_of% @klein_kernel) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_kernel, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_kernel)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_kernel "__information_unit"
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
    (realize signature (fun _ _ u => Real.cos (π * u / 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "arg",
        "arg", "fn", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinKernel

namespace KleinNullity

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, ℕ) (fun p => KleinFluxWeight p.1 p.2) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ s => Module.finrank ℂ (LinearMap.ker s.D)) (fun e => nomatch e)

/-- The dimension of the kernel is replaced by one. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (_ : Even (n * m)),
    R.readout () ⟨n, m⟩ s =
      (if Even n ∧ rowHol n s.hor 0 = (-1) ^ (n / 2) ∧ colHol m s.ver ^ 2 = (-1) ^ m
        then 2 else 0) ∧
    (IsRealSign s.hor s.ver → Module.finrank ℂ (LinearMap.ker s.D) =
      if Even n ∧ Even m ∧ rowHol n s.hor 0 = (-1) ^ (n / 2) then 2 else 0)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law (refWeight 2 2 (by decide)) (by decide)).1
  simp only [rejected, realize] at h
  split_ifs at h
  exact absurd h (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨s, h1, h2⟩ := exists_weight (-1) 1 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨t, h3, -⟩ := exists_weight 1 1 (Or.inl rfl) (Or.inl rfl)
  refine ⟨⟨2, 2⟩, s, t, ?_⟩
  change Module.finrank ℂ (LinearMap.ker s.D) ≠ Module.finrank ℂ (LinearMap.ker t.D)
  rw [(klein_nullity s (by decide)).1, (klein_nullity t (by decide)).1, h1, h2, h3]
  norm_num

noncomputable def source : Registration arena (type_of% @klein_nullity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_nullity, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_nullity)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_nullity "__information_unit"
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
    (realize signature (fun _ _ s => Module.finrank ℂ (LinearMap.ker s.D)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinNullity

namespace KleinZeroModesLaw

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℤ, ℤ) (fun p => kleinSpace p.1 p.2.1 1 1) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨_, _, u, v⟩ ψ₀ => ‖(ψ₀ : ℤ → ℤ → ℂ) u v‖) (fun e => nomatch e)

/-- The absolute value of the first zero mode is replaced by two. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (_ : Even n)
    (_ : rowHol n s.hor 0 = (-1) ^ (n / 2)),
    (Even m → colHol m s.ver = (-1) ^ (m / 2) → ∃ ψ₀ ψ₁ : kleinSpace n m 1 1,
      LinearMap.ker s.D = Submodule.span ℂ {ψ₀, ψ₁} ∧
      (∀ u v, R.readout () ⟨n, m, u, v⟩ ψ₀ = if Even u ∧ Even v then 1 else 0) ∧
      ∀ u v, ‖(ψ₁ : ℤ → ℤ → ℂ) u v‖ = if Even u ∧ Odd v then 1 else 0) ∧
    (Even m → colHol m s.ver = -(-1) ^ (m / 2) → ∃ ψ₀ ψ₁ : kleinSpace n m 1 1,
      LinearMap.ker s.D = Submodule.span ℂ {ψ₀, ψ₁} ∧
      (∀ u v, ‖(ψ₀ : ℤ → ℤ → ℂ) u v‖ = if Odd u ∧ Odd v then 1 else 0) ∧
      ∀ u v, ‖(ψ₁ : ℤ → ℤ → ℂ) u v‖ = if Odd u ∧ Even v then 1 else 0) ∧
    (Odd m → colHol m s.ver ^ 2 = -1 → ∃ ψ₀ ψ₁ : kleinSpace n m 1 1,
      LinearMap.ker s.D = Submodule.span ℂ {ψ₀, ψ₁} ∧
      (∀ u v, ‖(ψ₀ : ℤ → ℤ → ℂ) u v‖ = if Even u then 1 else 0) ∧
      ∀ u v, ‖(ψ₁ : ℤ → ℤ → ℂ) u v‖ = if Odd u then 1 else 0)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨s, h1, h2⟩ := exists_weight (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨ψ₀, ψ₁, -, h, -⟩ := (law s (by decide) (by rw [h1]; norm_num)).1 (by decide)
    (by rw [h2]; norm_num)
  have h3 := h 0 0
  norm_num [rejected, realize] at h3

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, 0, 0⟩, constOne 1 1, 0, ?_⟩
  norm_num [actual, realize, constOne]

noncomputable def source : Registration arena (type_of% @klein_zero_modes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_zero_modes, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_zero_modes)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_zero_modes "__information_unit"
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
    (realize signature (fun _ ⟨_, _, u, v⟩ ψ₀ => ‖(ψ₀ : ℤ → ℤ → ℂ) u v‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
    definition := none
    coordinates := #[0, 1, 11, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinZeroModesLaw

end Reg.D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
