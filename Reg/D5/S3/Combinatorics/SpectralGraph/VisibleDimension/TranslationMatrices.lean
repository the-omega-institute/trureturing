import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices
import Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of multiplicities and Walsh transforms of translation-invariant matrices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices
open _root_.Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

universe u v

/-- A basis of the space of functions from one point to `F_2`. -/
private noncomputable def lineBasis : Basis PUnit.{v + 1} (ZMod 2) (PUnit.{u + 1} → ZMod 2) :=
  (Pi.basisFun (ZMod 2) PUnit.{u + 1}).reindex (Equiv.ofUnique PUnit.{u + 1} PUnit.{v + 1})

/-- The indicator function of the basis vector. -/
private noncomputable def lineWeight (t : PUnit.{u + 1} → ZMod 2) : ℝ :=
  open scoped Classical in if t = lineBasis.{u, 0} PUnit.unit then 1 else 0

private theorem lineBasis_eq : lineBasis.{u, v} PUnit.unit = lineBasis.{u, 0} PUnit.unit := by
  simp [lineBasis]

private theorem lineWeight_support (t : PUnit.{u + 1} → ZMod 2) (_ : t ≠ 0)
    (ht : t ∉ Set.range lineBasis.{u, v}) : lineWeight t = 0 :=
  ite_eq_right fun h => ht ⟨PUnit.unit, lineBasis_eq.trans h.symm⟩

private theorem line_relation (e : PUnit.{v + 1} → ℤ) (_ : ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1)
    (h : ∑ i, e i * lineWeight (lineBasis.{u, v} i) = 0) : e = 0 := by
  funext i
  have h1 : lineWeight (lineBasis.{u, v} PUnit.unit) = 1 := ite_eq_left lineBasis_eq
  rw [Fintype.sum_unique] at h
  change (e PUnit.unit : ℝ) * lineWeight (lineBasis.{u, v} PUnit.unit) = 0 at h
  rw [h1, mul_one] at h
  exact_mod_cast h

private theorem walsh_line_injective : Function.Injective (walsh lineWeight.{u}) :=
  (walsh_injective_iff_of_support_basis lineBasis.{u, 0} lineWeight_support).2 line_relation

private theorem exists_functional_ne_zero : ∃ ξ : Dual (ZMod 2) (PUnit.{u + 1} → ZMod 2), ξ ≠ 0 :=
  ⟨LinearMap.proj PUnit.unit, fun h => by
    have h1 := LinearMap.congr_fun h fun _ => 1
    exact absurd h1 (by decide)⟩

namespace TranslationMatrixSpectrum

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ C : Type u, Σ _ : AddCommGroup C, Σ _ : Fintype C, Σ _ : DecidableEq C, C → ℝ)
    (fun _ => ℝ) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _, _, k⟩ μ => mult (translationMatrix k) μ) (fun e => nomatch e)

/-- Every multiplicity is replaced by zero. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {C : Type u} [cC : AddCommGroup C] [fC : Fintype C] [dC : DecidableEq C]
    {k : C → ℝ} (_ : ∀ z, k (-z) = k z),
    (∀ μ, R.readout () ⟨C, cC, fC, dC, k⟩ μ =
      Nat.card {ψ : AddChar C ℂ // fourierR k ψ = μ}) ∧
      ∀ x, visibleDim (translationMatrix k) x = (Set.range (fourierR k)).ncard

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (C := PUnit.{u + 1}) (k := 0) fun _ => rfl).1 0
  rw [← (translationMatrix_spectrum (C := PUnit.{u + 1}) (k := 0) fun _ => rfl).1 0] at h
  exact zero_ne_one (h.trans mult_point_zero)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, 0⟩, (0 : ℝ), (1 : ℝ),
    fun h => ?_⟩
  exact one_ne_zero (mult_point_zero.symm.trans (h.trans mult_point_one))

noncomputable def source : Registration arena.{u} (type_of% @translationMatrix_spectrum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@translationMatrix_spectrum.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@translationMatrix_spectrum.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``translationMatrix_spectrum "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨_, _, _, _, k⟩ μ =>
      mult (translationMatrix k) μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TranslationMatrixSpectrum

namespace XorMatrixSpectrum

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ V : Type u, Σ _ : AddCommGroup V, Σ _ : Fintype V, Σ _ : DecidableEq V, V → ℝ)
    (fun _ => ℝ) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _, _, w⟩ μ => mult (xorMatrix w) μ) (fun e => nomatch e)

/-- Every multiplicity is replaced by zero. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [cV : AddCommGroup V] [Module (ZMod 2) V] [fV : Fintype V]
    [dV : DecidableEq V] (w : V → ℝ),
    (∀ μ, R.readout () ⟨V, cV, fV, dV, w⟩ μ = Nat.card {ξ // walsh w ξ = μ}) ∧
      ∀ x, visibleDim (xorMatrix w) x = (Set.range (walsh w)).ncard ∧
        (visibleDim (xorMatrix w) x = Fintype.card V ↔ Function.Injective (walsh w))

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (V := PUnit.{u + 1}) 0).1 0
  rw [← (xorMatrix_spectrum (V := PUnit.{u + 1}) 0).1 0] at h
  exact zero_ne_one (h.trans mult_point_zero)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, 0⟩, (0 : ℝ), (1 : ℝ),
    fun h => ?_⟩
  exact one_ne_zero (mult_point_zero.symm.trans (h.trans mult_point_one))

noncomputable def source : Registration arena.{u} (type_of% @xorMatrix_spectrum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@xorMatrix_spectrum.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@xorMatrix_spectrum.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``xorMatrix_spectrum "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨_, _, _, _, w⟩ μ => mult (xorMatrix w) μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end XorMatrixSpectrum

namespace SpanSupportEqTop

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ V : Type u, Σ _ : AddCommGroup V, Σ _ : Module (ZMod 2) V,
      Σ _ : Fintype V, V → ℝ)
    (fun p => letI := p.2.1; letI := p.2.2.1; Dual (ZMod 2) p.1) (fun _ => ℝ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _, _, w⟩ ξ => walsh w ξ) (fun e => nomatch e)

/-- Every value of the Walsh transform is replaced by one. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [cV : AddCommGroup V] [mV : Module (ZMod 2) V] [fV : Fintype V]
    {w : V → ℝ} (_ : ∀ ξ ≠ 0, R.readout () ⟨V, cV, mV, fV, w⟩ ξ ≠ walsh w 0),
    Submodule.span (ZMod 2) {t | t ≠ 0 ∧ w t ≠ 0} = ⊤

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := law (V := PUnit.{u + 1} → ZMod 2) (w := 0) fun ξ _ => by
    simp [rejected, realize, walsh]
  simp at h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  obtain ⟨ξ, hξ⟩ := exists_functional_ne_zero.{u}
  exact ⟨⟨PUnit.{u + 1} → ZMod 2, inferInstance, inferInstance, inferInstance, lineWeight⟩, ξ,
    (0 : Dual (ZMod 2) (PUnit.{u + 1} → ZMod 2)), fun h => hξ (walsh_line_injective h)⟩

noncomputable def source : Registration arena.{u} (type_of% @span_support_eq_top.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@span_support_eq_top.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@span_support_eq_top.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``span_support_eq_top "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨_, _, _, _, w⟩ ξ => walsh w ξ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SpanSupportEqTop

namespace WalshInjectiveIffOfSupportBasis

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ V : Type u, Σ _ : AddCommGroup V, Σ _ : Module (ZMod 2) V, Fintype V)
    (fun p => p.1 → ℝ) (fun p => (letI := p.2.1; letI := p.2.2.1; Dual (ZMod 2) p.1) → ℝ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _, _⟩ w => walsh w) (fun e => nomatch e)

/-- Every Walsh transform is replaced by zero. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [cV : AddCommGroup V] [mV : Module (ZMod 2) V] [fV : Fintype V]
    {ι : Type v} [Fintype ι] (b : Basis ι (ZMod 2) V) {w : V → ℝ}
    (_ : ∀ t, t ≠ 0 → t ∉ Set.range b → w t = 0),
    Function.Injective (R.readout () ⟨V, cV, mV, fV⟩ w) ↔
      ∀ e : ι → ℤ, (∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1) → ∑ i, e i * w (b i) = 0 → e = 0

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  obtain ⟨ξ, hξ⟩ := exists_functional_ne_zero.{u}
  exact hξ ((law lineBasis.{u, v} lineWeight_support).2 line_relation
    (rfl : (0 : ℝ) = 0))

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1} → ZMod 2, inferInstance, inferInstance, inferInstance⟩,
    lineWeight.{u}, (0 : (PUnit.{u + 1} → ZMod 2) → ℝ), fun h => ?_⟩
  obtain ⟨ξ, hξ⟩ := exists_functional_ne_zero.{u}
  refine hξ (walsh_line_injective ((congrFun h ξ).trans (Eq.trans ?_ (congrFun h 0).symm)))
  change walsh (0 : (PUnit.{u + 1} → ZMod 2) → ℝ) ξ =
    walsh (0 : (PUnit.{u + 1} → ZMod 2) → ℝ) 0
  simp [walsh]

noncomputable def source :
    Registration arena.{u, v} (type_of% @walsh_injective_iff_of_support_basis.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@walsh_injective_iff_of_support_basis.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@walsh_injective_iff_of_support_basis.{u, v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``walsh_injective_iff_of_support_basis "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨_, _, _, _⟩ w => walsh w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WalshInjectiveIffOfSupportBasis

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices
