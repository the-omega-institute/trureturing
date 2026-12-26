import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters
import Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the sizes of orbits and of the simple eigenvalues. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters
open _root_.Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

universe u v

/-- The group of units of the integers acts on itself by multiplication. -/
private abbrev regular : MulAction (ULift.{u} ℤˣ) (ULift.{v} ℤˣ) where
  smul g y := ⟨g.down * y.down⟩
  one_smul y := ULift.ext (one_mul y.down)
  mul_smul g h y := ULift.ext (mul_assoc g.down h.down y.down)

/-- The group of units of the integers acts on the integers by multiplication. -/
private abbrev signs : MulAction (ULift.{u} ℤˣ) (ULift.{v} ℤ) where
  smul g y := ⟨(g.down : ℤ) * y.down⟩
  one_smul y := ULift.ext (one_mul y.down)
  mul_smul g h y := ULift.ext (mul_assoc (g.down : ℤ) h.down y.down)

private theorem mult_identity : mult (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) 0 = 0 := by
  have h : eigSpace (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) 0 = ⊥ := by
    ext f
    simp [eigSpace]
  rw [mult, h, finrank_bot]

namespace CardSignChars

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ G : Type u, Σ _ : Group G, Σ Y : Type v, MulAction G Y)
    (fun p => p.2.2.1) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u, v} :=
  realize signature (fun _ ⟨G, _, _, _⟩ y => (MulAction.orbit G y).ncard) (fun e => nomatch e)

/-- The size of every orbit is replaced by one. -/
private noncomputable def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ (G : Type u) [gG : Group G] (Y : Type v) [aY : MulAction G Y]
    [(signKernel G Y).FiniteIndex],
    Nat.card (signChars G Y) = (signKernel G Y).index ∧
      (∃ k, Nat.card (signChars G Y) = 2 ^ k) ∧
      ∀ y : Y, Nat.card (signChars G Y) ∣ R.readout () ⟨G, gG, Y, aY⟩ y

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := @law (ULift.{u} ℤˣ) _ (ULift.{v} ℤˣ) regular inferInstance
  have h1 := h.1.symm.trans (Nat.dvd_one.1 (h.2.2 ⟨1⟩))
  have h2 : (⟨-1⟩ : ULift.{u} ℤˣ) ∈ @signKernel (ULift.{u} ℤˣ) _ (ULift.{v} ℤˣ) regular := by
    rw [Subgroup.index_eq_one.1 h1]
    exact Subgroup.mem_top _
  have h3 := h2 MulEquiv.ulift.toMonoidHom fun y g hg => by
    have h4 : g.down * y.down = y.down := congrArg ULift.down hg
    exact mul_eq_right.1 h4
  exact absurd h3 (by decide)

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℤˣ, inferInstance, ULift.{v} ℤ, signs⟩, (⟨0⟩ : ULift.{v} ℤ),
    (⟨1⟩ : ULift.{v} ℤ), fun h => ?_⟩
  let _ := signs.{u, v}
  have h0 : (MulAction.orbit (ULift.{u} ℤˣ) (⟨0⟩ : ULift.{v} ℤ)).ncard =
      (MulAction.orbit (ULift.{u} ℤˣ) (⟨1⟩ : ULift.{v} ℤ)).ncard := h
  have h1 : MulAction.orbit (ULift.{u} ℤˣ) (⟨0⟩ : ULift.{v} ℤ) = {⟨0⟩} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact ULift.ext (mul_zero _)
  rw [h1, Set.ncard_singleton] at h0
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h0.symm
  have h2 : (⟨1⟩ : ULift.{v} ℤ) ∈ MulAction.orbit (ULift.{u} ℤˣ) (⟨1⟩ : ULift.{v} ℤ) :=
    MulAction.mem_orbit_self _
  have h3 : (⟨-1⟩ : ULift.{v} ℤ) ∈ MulAction.orbit (ULift.{u} ℤˣ) (⟨1⟩ : ULift.{v} ℤ) :=
    ⟨⟨-1⟩, rfl⟩
  rw [ha] at h2 h3
  exact absurd (congrArg ULift.down (h2.trans h3.symm)) (by decide)

noncomputable def source : Registration arena.{u, v} (type_of% @card_signChars.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_signChars.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_signChars.{u, v})
    (Realization signature.{u, v}) Unit Unit where
  unitName := .str ``card_signChars "__information_unit"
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
    (realize signature (fun _ ⟨G, _, _, _⟩ y => (MulAction.orbit G y).ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CardSignChars

namespace VisibleDimBound

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ _ : Fintype X, DecidableEq X)
    (fun p => Matrix p.1 p.1 ℝ) (fun _ => Set ℝ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _⟩ K => simpleEigenvalues K) (fun e => nomatch e)

/-- The set of simple eigenvalues is replaced by a set with two elements. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => {0, 1}) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} [fX : Fintype X] [dX : DecidableEq X] {G : Type v} [Group G]
    [MulAction G X] [MulAction.IsPretransitive G X] {K : Matrix X X ℝ} (_ : K.IsSymm)
    (_ : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) {r m : ℕ} (_ : Odd m)
    (_ : Fintype.card X = 2 ^ r * m) (x : X),
    ∃ k, k ≤ r ∧ Nat.card (signChars G X) = 2 ^ k ∧ 2 ^ k ∣ Fintype.card X ∧
      (R.readout () ⟨X, fX, dX⟩ K).ncard ≤ 2 ^ k ∧
      2 * visibleDim K x ≤ Fintype.card X + 2 ^ k ∧
      2 * visibleDim K x ≤ 2 ^ r * (m + 1)

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  obtain ⟨k, hk, -, -, h, -⟩ := law (X := PUnit.{u + 1}) (G := PUnit.{v + 1}) (K := 0)
    Matrix.isSymm_zero (fun _ _ _ => rfl) (r := 0) (m := 1) odd_one (by simp) PUnit.unit
  obtain rfl := Nat.le_zero.1 hk
  have h1 : ({0, 1} : Set ℝ).ncard ≤ 2 ^ 0 := h
  rw [Set.ncard_pair zero_ne_one] at h1
  exact absurd h1 (by decide)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, inferInstance⟩,
    (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ), (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ),
    fun h => ?_⟩
  have h1 : (0 : ℝ) ∈ simpleEigenvalues (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) :=
    mult_point_zero
  have h0 : simpleEigenvalues (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) =
      simpleEigenvalues (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) := h
  have h2 : (0 : ℝ) ∈ simpleEigenvalues (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) := by
    rw [← h0]
    exact h1
  exact zero_ne_one (mult_identity.symm.trans h2)

noncomputable def source : Registration arena.{u, v} (type_of% @visibleDim_bound.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@visibleDim_bound.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@visibleDim_bound.{u, v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``visibleDim_bound "__information_unit"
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
    (realize signature (fun _ ⟨_, _, _⟩ K => simpleEigenvalues K) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg",
        "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VisibleDimBound

namespace VisibleDimEqMaxIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ _ : Fintype X, DecidableEq X)
    (fun p => Matrix p.1 p.1 ℝ) (fun _ => Set ℝ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _⟩ K => simpleEigenvalues K) (fun e => nomatch e)

/-- The set of simple eigenvalues is replaced by the empty set. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} [fX : Fintype X] [dX : DecidableEq X] {G : Type v} [Group G]
    [MulAction G X] [MulAction.IsPretransitive G X] {K : Matrix X X ℝ} (_ : K.IsSymm)
    (_ : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) {r m : ℕ} (_ : Odd m)
    (_ : Fintype.card X = 2 ^ r * m) (x : X),
    2 * visibleDim K x = 2 ^ r * (m + 1) ↔
      (R.readout () ⟨X, fX, dX⟩ K).ncard = 2 ^ r ∧
        ∀ μ ∈ spectrum ℝ K, mult K μ = 1 ∨ mult K μ = 2

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := ((law (X := PUnit.{u + 1}) (G := PUnit.{v + 1}) (K := 0) Matrix.isSymm_zero
    (fun _ _ _ => rfl) (r := 0) (m := 1) odd_one (by simp) PUnit.unit).1
      (by rw [visibleDim_point]; rfl)).1
  simp [rejected, realize] at h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, inferInstance⟩,
    (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ), (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ),
    fun h => ?_⟩
  have h1 : (0 : ℝ) ∈ simpleEigenvalues (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) :=
    mult_point_zero
  have h0 : simpleEigenvalues (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) =
      simpleEigenvalues (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) := h
  have h2 : (0 : ℝ) ∈ simpleEigenvalues (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) := by
    rw [← h0]
    exact h1
  exact zero_ne_one (mult_identity.symm.trans h2)

noncomputable def source : Registration arena.{u, v} (type_of% @visibleDim_eq_max_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@visibleDim_eq_max_iff.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@visibleDim_eq_max_iff.{u, v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``visibleDim_eq_max_iff "__information_unit"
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
    (realize signature (fun _ ⟨_, _, _⟩ K => simpleEigenvalues K) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VisibleDimEqMaxIff

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SignCharacters
