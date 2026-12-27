import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.AttainedValues
import Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the entries of an extremal weight and of invariant matrices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.AttainedValues

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.AttainedValues
open _root_.Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

universe u

namespace ExtremalWeightAttains

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, ℕ)
    (fun p => (Fin p.1 → ZMod 2) × ZMod p.2) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨r, m⟩ z => extremalWeight r m z) (fun e => nomatch e)

/-- Every weight is replaced by one. -/
private noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r : ℕ) {m : ℕ} [NeZero m] (_ : Odd m),
    ((∀ i : Fin r, extremalWeight r m (Pi.single i 1, 0) = 3 * 2 ^ (i : ℕ)) ∧
      (3 ≤ m → extremalWeight r m (0, 1) = 1 ∧ extremalWeight r m (0, -1) = 1) ∧
      ∀ z, (∀ i : Fin r, z ≠ (Pi.single i 1, 0)) → (3 ≤ m → z ≠ (0, 1) ∧ z ≠ (0, -1)) →
        R.readout () ⟨r, m⟩ z = 0) ∧
    ∀ x, 2 * visibleDim (translationMatrix (extremalWeight r m)) x = 2 ^ r * (m + 1)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  exact one_ne_zero (α := ℝ) ((law 0 (m := 1) odd_one).1.2.2 0 (fun i => i.elim0)
    fun h => absurd h (by decide))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1⟩, ((Pi.single 0 1, 0) : (Fin 1 → ZMod 2) × ZMod 1),
    (0 : (Fin 1 → ZMod 2) × ZMod 1), ?_⟩
  change extremalWeight 1 1 _ ≠ extremalWeight 1 1 _
  have h := (extremalWeight_attains 1 (m := 1) odd_one).1
  rw [h.1 0, h.2.2 0 (fun i hi => ?_) fun h => absurd h (by decide)]
  · norm_num
  · have h1 : (0 : ZMod 2) = 1 := by simpa using congrFun (congrArg Prod.fst hi) i
    exact absurd h1 (by decide)

noncomputable def source : Registration arena (type_of% @extremalWeight_attains) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@extremalWeight_attains, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extremalWeight_attains)
    (Realization signature) Unit Unit where
  unitName := .str ``extremalWeight_attains "__information_unit"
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
    (realize signature (fun _ ⟨r, m⟩ z => extremalWeight r m z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.AttainedValues
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExtremalWeightAttains

namespace ExistsVisibleDimEqIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ r : ℕ, Σ m : ℕ, Σ _ : Matrix ((Fin r → ZMod 2) × ZMod m)
      ((Fin r → ZMod 2) × ZMod m) ℝ, (Fin r → ZMod 2) × ZMod m)
    (fun p => (Fin p.1 → ZMod 2) × ZMod p.2.1) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨_, _, K, x⟩ y => K x y) (fun e => nomatch e)

/-- Every entry of the matrix is replaced by zero. -/
private noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r : ℕ) {m : ℕ} [NeZero m] (_ : Odd m) (v : ℕ),
    (∃ K : Matrix ((Fin r → ZMod 2) × ZMod m) ((Fin r → ZMod 2) × ZMod m) ℝ, K.IsSymm ∧
      (∀ g x y, K (g + x) (g + y) = R.readout () ⟨r, m, K, x⟩ y) ∧ ∀ x, visibleDim K x = v) ↔
    1 ≤ v ∧ 2 * v ≤ 2 ^ r * (m + 1)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨K, -, h, hv⟩ := (law 1 (m := 1) odd_one 2).2 (by decide)
  have h1 : K = 0 := by
    ext x y
    have h2 := h 0 x y
    rwa [zero_add, zero_add] at h2
  have h3 := visibleDim_le_one (K := K) (x := 0) (by rw [h1, Matrix.zero_mulVec])
  rw [hv 0] at h3
  exact absurd h3 (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, Matrix.of fun _ y => ((y.1 0).val : ℝ), 0⟩,
    ((1, 0) : (Fin 1 → ZMod 2) × ZMod 1), (0 : (Fin 1 → ZMod 2) × ZMod 1), ?_⟩
  change (((1 : ZMod 2).val : ℕ) : ℝ) ≠ (((0 : ZMod 2).val : ℕ) : ℝ)
  exact_mod_cast (by decide : (1 : ZMod 2).val ≠ (0 : ZMod 2).val)

noncomputable def source : Registration arena (type_of% @exists_visibleDim_eq_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_visibleDim_eq_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_visibleDim_eq_iff)
    (Realization signature) Unit Unit where
  unitName := .str ``exists_visibleDim_eq_iff "__information_unit"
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
    (realize signature (fun _ ⟨_, _, K, x⟩ y => K x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.AttainedValues
    definition := none
    coordinates := #[0, 1, 5, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn",
        "arg", "body", "body", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsVisibleDimEqIff

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.AttainedValues
