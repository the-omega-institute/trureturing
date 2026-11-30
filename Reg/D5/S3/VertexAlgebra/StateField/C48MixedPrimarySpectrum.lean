import D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
import Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The mixed commutator premise rules out independent signs on orthogonal summands.
The dimension premises distinguish the fourth trace readouts from those on zero spaces. -/

namespace Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
open _root_.Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
  (ModuleParams WedgeMapAt equalitySignature equalityReadout)
open scoped BigOperators TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v w

private abbrev Index := ULift.{u} (Fin 2 × Fin 3)
private abbrev Space := Index.{u} → ℂ
private abbrev ZeroSpace := ULift.{v} (Fin 0) → ℂ

private def form : LinearMap.BilinForm ℂ Space.{u} := dotProductBilin ℂ ℂ

private theorem form_symm : form.{u}.IsSymm := ⟨dotProduct_comm⟩

private theorem form_nondegenerate : form.{u}.Nondegenerate :=
  ⟨dotProduct_eq_zero, fun x h => dotProduct_eq_zero x fun y => (dotProduct_comm x y).trans (h y)⟩

private def unit (i : Fin 2) (j : Fin 3) : Space.{u} := Pi.single (ULift.up (i, j)) 1

/-- The adjoint of a direct sum of two scaled cross products. -/
private def adjoint (c : Fin 2 → ℂ) : Space.{u} →ₗ[ℂ] (⋀[ℂ]^2 Space.{u}) :=
  (Pi.basisFun ℂ Index.{u}).constr ℂ fun i =>
    c i.down.1 • wedge (unit i.down.1 (i.down.2 + 1)) (unit i.down.1 (i.down.2 + 2))

private def bracket (c : Fin 2 → ℂ) : (⋀[ℂ]^2 Space.{u}) →ₗ[ℂ] Space.{u} :=
  (form.toDual form_nondegenerate).symm.toLinearMap.comp
    ((LinearMap.comp (form.exteriorPower 2) (adjoint c)).flip)

private theorem bracket_pair (c : Fin 2 → ℂ) (p : Space.{u}) (z : ⋀[ℂ]^2 Space.{u}) :
    form (bracket c z) p = form.exteriorPower 2 (adjoint c p) z := by
  simp only [bracket, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.BilinForm.apply_toDual_symm_apply, LinearMap.flip_apply]

private theorem adjoint_eq (c : Fin 2 → ℂ) :
    exteriorAdjoint form_nondegenerate form (bracket c) = adjoint c := by
  apply LinearMap.ext
  intro p
  let e := LinearEquiv.ofBijective _ (form.bijective_exteriorPower 2
    (form.toDual form_nondegenerate).bijective)
  apply e.injective
  apply LinearMap.ext
  intro z
  change e (e.symm ((bracket c).dualMap (form p))) z = e (adjoint c p) z
  rw [e.apply_symm_apply]
  change form p (bracket c z) = form.exteriorPower 2 (adjoint c p) z
  rw [form_symm.eq, bracket_pair]

private theorem bracket_coordinate (c : Fin 2 → ℂ) (a b : Space.{u})
    (i : Fin 2) (j : Fin 3) :
    bracket c (wedge a b) (ULift.up (i, j)) =
      c i * (a (ULift.up (i, j + 1)) * b (ULift.up (i, j + 2)) -
        a (ULift.up (i, j + 2)) * b (ULift.up (i, j + 1))) := by
  have coord (x : Space.{u}) (k : Fin 3) : form x (unit i k) = x (ULift.up (i, k)) := by
    change dotProduct x (Pi.single (ULift.up (i, k)) 1) = _
    exact dotProduct_single_one _ _
  rw [← coord (bracket c (wedge a b)) j, bracket_pair]
  have hadj : adjoint c (unit i j : Space.{u}) =
      c i • wedge (unit i (j + 1)) (unit i (j + 2)) := by
    change adjoint c (Pi.single (ULift.up (i, j)) 1) = _
    rw [← Pi.basisFun_apply, adjoint, Module.Basis.constr_basis]
  rw [hadj, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply congrArg (fun z : ℂ => c i * z)
  rw [← neg_inj, ← W_pairing, W_wedge_apply]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, coord,
    form_symm.eq (unit i _),
    smul_eq_mul]
  ring

private theorem bracket_cyclic (c : Fin 2 → ℂ) (a x y : Space.{u}) :
    form (bracket c (wedge a x)) y = form a (bracket c (wedge x y)) := by
  have sumLift (f : Index.{u} → ℂ) :
      (∑ j, f j) = ∑ j : Fin 2 × Fin 3, f (ULift.up j) :=
    (Equiv.ulift.symm.sum_comp f).symm
  change (∑ i, bracket c (wedge a x) i * y i) = ∑ i, a i * bracket c (wedge x y) i
  simp only [sumLift, Fintype.sum_prod_type, bracket_coordinate, Fin.sum_univ_three,
    Fin.sum_univ_two, zero_add, show (1 : Fin 3) + 1 = 2 by decide,
    show (1 : Fin 3) + 2 = 0 by decide, show (2 : Fin 3) + 1 = 0 by decide,
    show (2 : Fin 3) + 2 = 1 by decide]
  ring

private theorem bracket_adjoint (c : Fin 2 → ℂ) (h : ∀ i, c i * c i = (104725 / 8 : ℂ)) :
    (bracket c : (⋀[ℂ]^2 Space.{u}) →ₗ[ℂ] Space.{u}).comp (adjoint c) =
      (104725 / 8 : ℂ) • LinearMap.id := by
  apply (Pi.basisFun ℂ Index.{u}).ext
  intro ⟨⟨i, j⟩⟩
  funext k
  rcases k with ⟨⟨k, l⟩⟩
  simp only [LinearMap.comp_apply, adjoint, Module.Basis.constr_basis, map_smul,
    LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  rw [bracket_coordinate, Pi.basisFun_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [unit, h]

private theorem gram_eq (c d : Fin 2 → ℂ) (h : ∀ i, c i * c i = d i * d i) :
    (adjoint c : Space.{u} →ₗ[ℂ] (⋀[ℂ]^2 Space.{u})).comp (bracket c) =
      (adjoint d).comp (bracket d) := by
  apply wedge_ext
  intro x y
  simp only [LinearMap.comp_apply, adjoint, Module.Basis.constr_apply_fintype,
    Pi.basisFun_equivFun, LinearEquiv.refl_apply]
  apply Finset.sum_congr rfl
  rintro ⟨⟨i, j⟩⟩ _
  simp only [bracket_coordinate, smul_smul]
  rw [mul_right_comm, h, mul_right_comm (d i)]

private theorem unit_bracket (c : Fin 2 → ℂ) (i : Fin 2) :
    bracket c (wedge (unit i 1 : Space.{u}) (unit i 2)) (ULift.up (i, 0)) = c i := by
  rw [bracket_coordinate]
  simp [unit]

private abbrev signature := equalitySignature WedgeMapAt.{u}

private def withoutCommutator : Realization signature.{u} :=
  realize _ (fun _ _ _ _ => True) (fun e => nomatch e)

private def signLaw (r : Realization signature.{u}) : Prop :=
  ∀ {P : Type u} {R : Type v}
    [group : AddCommGroup P] [scalars : Module ℂ P] [AddCommGroup R] [Module ℂ R]
    [FiniteDimensional ℂ P] {s : LinearMap.BilinForm ℂ P} {hn : s.Nondegenerate}
    {R₂ : Type w} [AddCommGroup R₂] [Module ℂ R₂]
    {B₁ B₂ : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D₁ : (⋀[ℂ]^2 P) →ₗ[ℂ] R} {D₂ : (⋀[ℂ]^2 P) →ₗ[ℂ] R₂}
    {t₁ : LinearMap.BilinForm ℂ R} {t₂ : LinearMap.BilinForm ℂ R₂}
    (_hs : s.IsSymm) (_hd : 3 ≤ Module.finrank ℂ P)
    (_w₁ : WardContractions B₁ D₁ hn t₁) (_w₂ : WardContractions B₂ D₂ hn t₂)
    (_cyc₁ : ∀ a x y, s (B₁ (wedge a x)) y = s a (B₁ (wedge x y)))
    (_cyc₂ : ∀ a x y, s (B₂ (wedge a x)) y = s a (B₂ (wedge x y)))
    (_hfact : r.readout () ⟨P, group, scalars⟩
      (commutator ((-W s).comp (exteriorAdjoint hn s B₁)))
      ((-W s).comp (mixedOperator hn t₁ B₁ D₁)))
    (_hJ : jacobiOperator hn t₁ B₁ D₁ = jacobiOperator hn t₂ B₂ D₂),
    B₂ = B₁ ∨ B₂ = -B₁

private abbrev signArena : Arena where
  signature := signature.{u}
  Law := signLaw.{u,v,w}

private theorem ward (c : Fin 2 → ℂ) (h : ∀ i, c i * c i = (104725 / 8 : ℂ)) :
    WardContractions (bracket c : (⋀[ℂ]^2 Space.{u}) →ₗ[ℂ] Space.{u})
      (0 : _ →ₗ[ℂ] ZeroSpace.{v}) form_nondegenerate 0 := by
  constructor
  · rw [adjoint_eq]
    exact bracket_adjoint c h
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

private theorem withoutCommutator_rejected : ¬ signArena.{u,v,w}.Law withoutCommutator := by
  intro h
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (104725 / 8 : ℂ) (by decide : 0 < 2)
  rw [pow_two] at ha
  have hne : a ≠ 0 := by
    intro hz
    rw [hz] at ha
    norm_num at ha
  let c : Fin 2 → ℂ := fun _ => a
  let d : Fin 2 → ℂ := fun i => if i = 0 then a else -a
  have hc (i) : c i * c i = (104725 / 8 : ℂ) := ha
  have hd (i) : d i * d i = (104725 / 8 : ℂ) := by fin_cases i <;> simp [d, ha]
  have dim : 3 ≤ Module.finrank ℂ Space.{u} := by simp [Space, Index]
  have hJ : jacobiOperator form_nondegenerate (0 : LinearMap.BilinForm ℂ ZeroSpace.{v})
        (bracket c : (⋀[ℂ]^2 Space.{u}) →ₗ[ℂ] Space.{u}) 0 =
      jacobiOperator form_nondegenerate (0 : LinearMap.BilinForm ℂ ZeroSpace.{w})
        (bracket d) 0 := by
    change (-23 / 25 : ℂ) • (exteriorAdjoint form_nondegenerate form (bracket c)).comp (bracket c) +
          (exteriorAdjoint form_nondegenerate (0 : LinearMap.BilinForm ℂ ZeroSpace.{v}) 0).comp 0 +
          (-3 / 8 : ℂ) • LinearMap.id =
      (-23 / 25 : ℂ) • (exteriorAdjoint form_nondegenerate form (bracket d)).comp (bracket d) +
          (exteriorAdjoint form_nondegenerate (0 : LinearMap.BilinForm ℂ ZeroSpace.{w}) 0).comp 0 +
          (-3 / 8 : ℂ) • LinearMap.id
    simp only [LinearMap.comp_zero, add_zero, adjoint_eq]
    rw [gram_eq c d fun i => (hc i).trans (hd i).symm]
  rcases h form_symm dim (ward c hc) (ward d hd) (bracket_cyclic c) (bracket_cyclic d)
    True.intro hJ with heq | heq
  · have he := congrArg
      (fun B : (⋀[ℂ]^2 Space.{u}) →ₗ[ℂ] Space.{u} =>
        B (wedge (unit 1 1) (unit 1 2)) (ULift.up (1, 0))) heq
    simp only [unit_bracket] at he
    change -a = a at he
    exact hne (by linear_combination -he / 2)
  · have he := congrArg
      (fun B : (⋀[ℂ]^2 Space.{u}) →ₗ[ℂ] Space.{u} =>
        B (wedge (unit 0 1) (unit 0 2)) (ULift.up (0, 0))) heq
    simp only [LinearMap.neg_apply, Pi.neg_apply, unit_bracket] at he
    change a = -a at he
    exact hne (by linear_combination he / 2)

private theorem commutator_readout_dependence :
    ObservationalDependence _ (equalityReadout WedgeMapAt.{u}) := by
  intro role
  let p : ModuleParams.{u} := ⟨Space.{u}, inferInstance, inferInstance⟩
  refine ⟨p, 0, W form, ?_⟩
  intro h
  have hz : (W form : WedgeMapAt p) = 0 := Eq.mp (congrFun h 0) rfl
  have he := LinearMap.congr_fun
    (LinearMap.congr_fun hz (wedge (unit 0 0) (unit 0 1))) (unit 0 1)
  have hcoord := congrFun he (ULift.up (0, 0))
  change W form (wedge (unit 0 0) (unit 0 1)) (unit 0 1) (ULift.up (0, 0)) = 0 at hcoord
  rw [W_wedge_apply] at hcoord
  have hu (i j : Fin 3) : form (unit 0 i : Space.{u}) (unit 0 j) =
      unit 0 i (ULift.up (0, j)) := by
    change dotProduct (unit 0 i) (Pi.single (ULift.up (0, j)) 1) = _
    exact dotProduct_single_one _ _
  simp only [hu] at hcoord
  norm_num [unit, Pi.single_apply] at hcoord

private abbrev signStatement : Prop :=
  type_of% @bracket_eq_or_eq_neg_of_jacobiOperator_eq.{u,v,w}

private def signFamily : Registration signArena.{u,v,w} signStatement.{u,v,w} where
  actual := equalityReadout WedgeMapAt
  bridge := Iff.rfl
  variation := ⟨@bracket_eq_or_eq_neg_of_jacobiOperator_eq, withoutCommutator,
    withoutCommutator_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ withoutCommutator_rejected
  dependence := commutator_readout_dependence

def signAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@bracket_eq_or_eq_neg_of_jacobiOperator_eq.{u,v,w}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum.signUnit
  realizationName := ``signFamily
  realizationSource := none
  generated := false
  arena := .source ⟨signArena⟩
  objectArena := .source ⟨signArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signArena ⟨signFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev dimensionSignature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ × ℕ)
    (fun _ => (ℕ × ℕ) → Prop)

private def dimensions : Realization dimensionSignature :=
  realize _ (fun _ _ actual expected => actual = expected) (fun e => nomatch e)

private def withoutDimensions : Realization dimensionSignature :=
  realize _ (fun _ _ _ _ => True) (fun e => nomatch e)

private theorem dimensionDependence : ObservationalDependence _ dimensions := by
  intro role
  refine ⟨(), (0, 0), (1, 0), ?_⟩
  intro h
  have bad := Eq.mp (congrFun h (0, 0)) rfl
  exact Nat.one_ne_zero (congrArg Prod.fst bad)

private theorem zeroForm_nondegenerate : (0 : LinearMap.BilinForm ℂ ZeroSpace.{u}).Nondegenerate :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

private theorem zeroWard :
    WardContractions (0 : (⋀[ℂ]^2 ZeroSpace.{u}) →ₗ[ℂ] ZeroSpace.{u})
      (0 : _ →ₗ[ℂ] ZeroSpace.{v}) zeroForm_nondegenerate 0 := by
  constructor <;> exact Subsingleton.elim _ _

private theorem trace_eq_zero_of_finrank_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (h : Module.finrank ℂ V = 0) (L : Module.End ℂ V) :
    LinearMap.trace ℂ V L = 0 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp h
  rw [Subsingleton.elim L (0 : Module.End ℂ V), map_zero]

private abbrev fourthTraceArena : Arena where
  signature := dimensionSignature
  Law readout :=
    ∀ {P : Type u} {R : Type v}
      [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ P]
      {s : LinearMap.BilinForm ℂ P} {hn : s.Nondegenerate} {t : LinearMap.BilinForm ℂ R}
      {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R} [FiniteDimensional ℂ R]
      (_hs : s.IsSymm) (_w : WardContractions B D hn t)
      (_hDim : readout.readout () () (Module.finrank ℂ P, Module.finrank ℂ R)
        (42987519, 8463511703277)),
      LinearMap.trace ℂ (⋀[ℂ]^2 P) (mixedOperator hn t B D ^ 4) =
        305910442629721163390625 / 4096

private theorem fourthTrace_rejected : ¬ fourthTraceArena.{u,v}.Law withoutDimensions := by
  intro h
  have e := h (show (0 : LinearMap.BilinForm ℂ ZeroSpace.{u}).IsSymm from ⟨fun _ _ => rfl⟩)
    zeroWard.{u,v} True.intro
  rw [trace_eq_zero_of_finrank_zero (by simp [exteriorPower.finrank_eq, ZeroSpace])] at e
  norm_num at e

private def fourthTraceFamily :
    Registration fourthTraceArena.{u,v} (type_of% @mixedOperator_fourth_trace.{u,v}) where
  actual := dimensions
  bridge := Iff.rfl
  variation := ⟨@mixedOperator_fourth_trace, withoutDimensions, fourthTrace_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fourthTrace_rejected
  dependence := dimensionDependence

def fourthTraceAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mixedOperator_fourth_trace.{u,v}) (Realization dimensionSignature) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum.fourthTraceUnit
  realizationName := ``fourthTraceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fourthTraceArena⟩
  objectArena := .source ⟨fourthTraceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fourthTraceArena ⟨fourthTraceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def cubeTraceLaw (readout : Realization dimensionSignature) : Prop :=
  ∀ {P : Type u} {R : Type v}
    [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ P]
    {s : LinearMap.BilinForm ℂ P} {hn : s.Nondegenerate} {t : LinearMap.BilinForm ℂ R}
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R} [FiniteDimensional ℂ R]
    {ι : Type w} [Fintype ι] (basis : Module.Basis ι ℂ P)
    (_hs : s.IsSymm) (_w : WardContractions B D hn t)
    (_hDim : readout.readout () () (Module.finrank ℂ P, Module.finrank ℂ R)
      (42987519, 8463511703277))
    (_cyc : ∀ a x y, s (B (wedge a x)) y = s a (B (wedge x y)))
    (_hfact : commutator ((-W s).comp (exteriorAdjoint hn s B)) =
      (-W s).comp (mixedOperator hn t B D)),
    cubeTraceDifference (cubeTransfer (hn := hn) basis B) = 305910442629721163390625 / 2048

private abbrev cubeTraceArena : Arena where
  signature := dimensionSignature
  Law := cubeTraceLaw.{u,v,w}

private theorem cubeTrace_rejected : ¬ cubeTraceArena.{u,v,w}.Law withoutDimensions := by
  intro h
  let b : Module.Basis (ULift.{w} (Fin 0)) ℂ ZeroSpace.{u} :=
    Module.Basis.empty _
  have e := h b (show (0 : LinearMap.BilinForm ℂ ZeroSpace.{u}).IsSymm from ⟨fun _ _ => rfl⟩)
    zeroWard.{u,v} True.intro (fun _ _ _ => rfl) (Subsingleton.elim _ _)
  have hd : Module.finrank ℂ (ZeroSpace.{u} ⊗[ℂ] ZeroSpace.{u}) = 0 := by
    simp [Module.finrank_tensorProduct, ZeroSpace]
  rw [cubeTraceDifference, trace_eq_zero_of_finrank_zero hd, trace_eq_zero_of_finrank_zero hd] at e
  norm_num at e

private def cubeTraceFamily :
    Registration cubeTraceArena.{u,v,w} (type_of% @cubeTrace_sub_twistedCubeTrace.{u,v,w}) where
  actual := dimensions
  bridge := Iff.rfl
  variation := ⟨@cubeTrace_sub_twistedCubeTrace, withoutDimensions, cubeTrace_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ cubeTrace_rejected
  dependence := dimensionDependence

def cubeTraceAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@cubeTrace_sub_twistedCubeTrace.{u,v,w}) (Realization dimensionSignature) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum.cubeTraceUnit
  realizationName := ``cubeTraceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cubeTraceArena⟩
  objectArena := .source ⟨cubeTraceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeTraceArena ⟨cubeTraceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
