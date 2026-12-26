import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of eigenspace projections, multiplicities and spectra of symmetric matrices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

universe u v

/-- The eigenvalue `0` of the zero matrix on one vertex has the whole line as eigenspace. -/
theorem eigSpace_point_zero :
    eigSpace (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) 0 = ⊤ := by
  ext f
  simp [eigSpace]

/-- The number `1` is not an eigenvalue of the zero matrix on one vertex. -/
theorem eigSpace_point_one :
    eigSpace (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) 1 = ⊥ := by
  ext f
  simp [eigSpace, eq_comm]

/-- The multiplicity of `0` in the zero matrix on one vertex is one. -/
theorem mult_point_zero : mult (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) 0 = 1 := by
  rw [mult, eigSpace_point_zero, finrank_top, finrank_euclideanSpace, Fintype.card_punit]

/-- The multiplicity of `1` in the zero matrix on one vertex is zero. -/
theorem mult_point_one : mult (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) 1 = 0 := by
  rw [mult, eigSpace_point_one, finrank_bot]

/-- The visible dimension of the zero matrix on one vertex is one. -/
theorem visibleDim_point (x : PUnit.{u + 1}) :
    visibleDim (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) x = 1 := by
  rw [visibleDim_eq_card_spectrum (G := PUnit.{u + 1}) Matrix.isSymm_zero fun _ _ _ => rfl,
    spectrum.zero_eq, Set.ncard_singleton]

/-- A vertex that a matrix sends to zero sees at most one dimension. -/
theorem visibleDim_le_one {X : Type u} [Fintype X] [DecidableEq X] {K : Matrix X X ℝ} {x : X}
    (h : K.mulVec (Pi.single x 1) = 0) : visibleDim K x ≤ 1 := by
  have h1 : Submodule.span ℝ (Set.range fun j : ℕ => (K ^ j).mulVec (Pi.single x (1 : ℝ))) ≤
      Submodule.span ℝ {(Pi.single x 1 : X → ℝ)} := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with _ | j
    · simp only [pow_zero, Matrix.one_mulVec]
      exact Submodule.mem_span_singleton_self _
    · have h2 : (K ^ (j + 1)).mulVec (Pi.single x (1 : ℝ)) = 0 := by
        rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
      simp only [h2]
      exact zero_mem _
  exact (Submodule.finrank_mono h1).trans
    (finrank_span_singleton (Pi.single_ne_zero_iff.2 one_ne_zero)).le

/-- For the matrix with the single entry `1` that sends `a` to `b`, the vertex `a` sees more
dimensions than the vertex `b`. -/
theorem visibleDim_single {X : Type u} [Fintype X] [DecidableEq X] {a b : X} (hab : a ≠ b) :
    visibleDim (Matrix.single b a 1) b ≤ 1 ∧ 2 ≤ visibleDim (Matrix.single b a 1) a := by
  constructor
  · exact visibleDim_le_one (by ext i; simp [hab])
  · have h1 : LinearIndependent ℝ ![(Pi.single a 1 : X → ℝ), Pi.single b 1] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      exact ⟨by simpa [hab, hab.symm] using congrFun h a,
        by simpa [hab, hab.symm] using congrFun h b⟩
    have h2 := finrank_span_eq_card h1
    rw [Fintype.card_fin] at h2
    refine h2.symm.le.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨(i : ℕ), ?_⟩
    fin_cases i
    · change (Matrix.single b a (1 : ℝ) ^ 0).mulVec (Pi.single a 1) = Pi.single a 1
      rw [pow_zero, Matrix.one_mulVec]
    · change (Matrix.single b a (1 : ℝ) ^ 1).mulVec (Pi.single a 1) = Pi.single b 1
      ext j
      by_cases h : b = j
      · subst h
        simp
      · simp [h, Ne.symm h]

namespace VisibleDimEqNcard

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ _ : Fintype X, Σ _ : DecidableEq X, Σ _ : Matrix X X ℝ, X)
    (fun _ => ℝ) (fun p => EuclideanSpace ℝ p.1)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _, K, x⟩ μ =>
    (eigSpace K μ).starProjection (EuclideanSpace.single x (1 : ℝ))) (fun e => nomatch e)

/-- The component of the coordinate vector in every eigenspace is replaced by zero. -/
private noncomputable def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} [fX : Fintype X] [dX : DecidableEq X] {K : Matrix X X ℝ} (_ : K.IsSymm)
    (x : X), visibleDim K x = {μ | R.readout () ⟨X, fX, dX, K, x⟩ μ ≠ 0}.ncard

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := law (X := PUnit.{u + 1}) Matrix.isSymm_zero PUnit.unit
  rw [visibleDim_point] at h
  simp [rejected, realize] at h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, inferInstance, 0, PUnit.unit⟩, (0 : ℝ), (1 : ℝ),
    fun h => ?_⟩
  let v : EuclideanSpace ℝ PUnit.{u + 1} := EuclideanSpace.single PUnit.unit (1 : ℝ)
  have h0 : (eigSpace (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) 0).starProjection v = v :=
    Submodule.starProjection_eq_self_iff.2 (eigSpace_point_zero.ge Submodule.mem_top)
  have h1 : (eigSpace (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ) 1).starProjection v = 0 :=
    (Submodule.mem_bot ℝ).1 (eigSpace_point_one.le (Submodule.starProjection_apply_mem _ v))
  have h2 : v = 0 := h0.symm.trans (h.trans h1)
  have h3 : v PUnit.unit = 0 := by rw [h2]; rfl
  simp [v] at h3

noncomputable def source : Registration arena.{u} (type_of% @visibleDim_eq_ncard.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@visibleDim_eq_ncard.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@visibleDim_eq_ncard.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``visibleDim_eq_ncard "__information_unit"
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
    (realize signature (fun _ ⟨_, _, _, K, x⟩ μ =>
      (eigSpace K μ).starProjection (EuclideanSpace.single x (1 : ℝ))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
    definition := none
    coordinates := #[0, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "body",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VisibleDimEqNcard

namespace NormSqProj

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ _ : Fintype X, Σ _ : DecidableEq X, Matrix X X ℝ)
    (fun _ => ℝ) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _, K⟩ μ => mult K μ) (fun e => nomatch e)

/-- Every multiplicity is replaced by zero. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} [fX : Fintype X] [dX : DecidableEq X] {G : Type v} [Group G]
    [MulAction G X] [MulAction.IsPretransitive G X] {K : Matrix X X ℝ}
    (_ : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) (μ : ℝ) (x : X),
    ‖(eigSpace K μ).starProjection (EuclideanSpace.single x (1 : ℝ))‖ ^ 2 =
      (R.readout () ⟨X, fX, dX, K⟩ μ : ℕ) / Fintype.card X

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := law (G := PUnit.{v + 1}) (K := 0) (fun _ _ _ => rfl) 0 PUnit.unit.{u + 1}
  rw [norm_sq_proj (G := PUnit.{v + 1}) (fun _ _ _ => rfl), mult_point_zero] at h
  simp [rejected, realize] at h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, inferInstance, 0⟩, (0 : ℝ), (1 : ℝ), ?_⟩
  change mult 0 0 ≠ mult 0 1
  rw [mult_point_zero, mult_point_one]
  exact one_ne_zero

noncomputable def source : Registration arena.{u, v} (type_of% @norm_sq_proj.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_sq_proj.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_sq_proj.{u, v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``norm_sq_proj "__information_unit"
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
    (realize signature (fun _ ⟨_, _, _, K⟩ μ => mult K μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormSqProj

namespace VisibleDimEqCardSpectrum

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ X : Type u, Σ _ : Fintype X, DecidableEq X)
    (fun p => Matrix p.1 p.1 ℝ) (fun _ => Set ℝ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _, _⟩ K => spectrum ℝ K) (fun e => nomatch e)

/-- Every spectrum is replaced by the empty set. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} [fX : Fintype X] [dX : DecidableEq X] {G : Type v} [Group G]
    [MulAction G X] [MulAction.IsPretransitive G X] {K : Matrix X X ℝ}
    (_ : K.IsSymm) (_ : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) (x : X),
    visibleDim K x = (R.readout () ⟨X, fX, dX⟩ K).ncard

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := law (G := PUnit.{v + 1}) (K := 0) Matrix.isSymm_zero (fun _ _ _ => rfl)
    PUnit.unit.{u + 1}
  rw [visibleDim_point] at h
  simp [rejected, realize] at h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, inferInstance⟩,
    (0 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ), (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℝ), ?_⟩
  change spectrum ℝ 0 ≠ spectrum ℝ 1
  rw [spectrum.zero_eq, spectrum.one_eq]
  simp

noncomputable def source :
    Registration arena.{u, v} (type_of% @visibleDim_eq_card_spectrum.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@visibleDim_eq_card_spectrum.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@visibleDim_eq_card_spectrum.{u, v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``visibleDim_eq_card_spectrum "__information_unit"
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
    (realize signature (fun _ ⟨_, _, _⟩ K => spectrum ℝ K) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VisibleDimEqCardSpectrum

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
