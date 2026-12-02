/- GID: D5/S3/VertexAlgebra/StateField/C48MixedRungTrace
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48MixedRungTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fourth trace of the weight-four rung operator from two-point Ward contractions. -/

module

public import D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
import all D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The ordered tensor square carries the symmetric Casimir and primary channels
together with the alternating commutator and bracket channels. -/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE

open LinearMap (BilinForm)
open scoped TensorProduct BigOperators

noncomputable section

local notation "a₀" => (3 / 8 : ℂ)
local notation "a₁" => (-3 / 8 : ℂ)

section TensorOperators

variable {P Q R : Type*}
  [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
  [AddCommGroup Q] [Module ℂ Q]
  [AddCommGroup R] [Module ℂ R]
  {s : BilinForm ℂ P} (hn : s.Nondegenerate)

local notation "T" => P ⊗[ℂ] P
local notation "E" => (⋀[ℂ]^2 P)
local notation "Fₜ" => LinearEquiv.toLinearMap (TensorProduct.comm ℂ P P)
local notation "πₐ" => (wedgeProjection : T →ₗ[ℂ] E)
local notation "iₐ" => (alternatingSection : E →ₗ[ℂ] T)

private def tensorDual : T ≃ₗ[ℂ] Module.Dual ℂ T :=
  TensorProduct.congr (s.toDual hn) (s.toDual hn) ≪≫ₗ
    TensorProduct.dualDistribEquiv ℂ P P

private theorem tensorDual_pairing (u v : T) :
    tensorDual hn u v = s.tmul s u v := by
  have h : (tensorDual hn).toLinearMap = s.tmul s := by
    apply TensorProduct.ext'
    intro a b
    apply TensorProduct.ext'
    intro c d
    simp only [tensorDual, LinearEquiv.trans_apply, LinearEquiv.coe_coe,
      TensorProduct.congr_tmul, TensorProduct.dualDistribEquiv_tmul_tmul,
      LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

/-- The coevaluation tensor for the inverse primary pairing. -/
@[expose] def rungCoevaluation : T :=
  let b := Module.finBasis ℂ P
  ∑ j, b j ⊗ₜ[ℂ] (s.toDual hn).symm (b.coord j)

private abbrev evaluation (s : BilinForm ℂ P) : T →ₗ[ℂ] ℂ := TensorProduct.lift s

private theorem coevaluation_pairing (hs : s.IsSymm) :
    tensorDual hn (rungCoevaluation hn) = evaluation s := by
  apply TensorProduct.ext'
  intro x y
  let b := Module.finBasis ℂ P
  change tensorDual hn (∑ j, b j ⊗ₜ[ℂ] (s.toDual hn).symm (b.coord j))
    (x ⊗ₜ[ℂ] y) = s x y
  rw [map_sum, LinearMap.sum_apply]
  simp only [tensorDual_pairing, LinearMap.BilinForm.tensorDistrib_tmul,
    LinearMap.BilinForm.apply_toDual_symm_apply, Module.Basis.coord_apply]
  change (∑ j, (b.repr y j) • s.flip x (b j)) = s x y
  simp only [← map_smul (s.flip x), ← map_sum (s.flip x), b.sum_repr]
  exact hs.eq y x

private theorem evaluation_coevaluation (hs : s.IsSymm) :
    evaluation s (rungCoevaluation hn) = (Module.finrank ℂ P : ℂ) := by
  rw [rungCoevaluation, map_sum]
  simp only [TensorProduct.lift.tmul]
  simp_rw [hs.eq (Module.finBasis ℂ P _) _, LinearMap.BilinForm.apply_toDual_symm_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  simp

/-- The transpose of the weight-four product for the tensor pairing and the
weight-four primary form. -/
def rungAdjoint (s₄ : BilinForm ℂ Q) (C : T →ₗ[ℂ] Q) : Q →ₗ[ℂ] T :=
  (tensorDual hn).symm.toLinearMap ∘ₗ C.dualMap ∘ₗ s₄

private theorem rungAdjoint_pairing (s₄ : BilinForm ℂ Q) (C : T →ₗ[ℂ] Q) (q : Q) (u : T) :
    tensorDual hn (rungAdjoint hn s₄ C q) u = s₄ q (C u) := by
  change tensorDual hn ((tensorDual hn).symm (C.dualMap (s₄ q))) u = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem flip_pairing (u v : T) :
    tensorDual hn (Fₜ u) v = tensorDual hn u (Fₜ v) := by
  have h : (tensorDual hn).toLinearMap.comp Fₜ = (Fₜ).dualMap.comp (tensorDual hn).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    apply TensorProduct.ext'
    intro c d
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.dualMap_apply', tensorDual_pairing, LinearMap.BilinForm.tensorDistrib_tmul,
      smul_eq_mul]
    ring
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

omit [FiniteDimensional ℂ P] in
private theorem wedge_section (u : E) : πₐ (iₐ u) = u := by
  have h : (πₐ).comp iₐ = LinearMap.id := by
    apply wedge_ext
    intro x y
    change wedgeProjection (alternatingSection (wedge x y)) = wedge x y
    rw [alternatingSection_wedge, map_smul, map_sub, wedgeProjection_tmul,
      wedgeProjection_tmul, LocalOPE.wedge_swap x y]
    module
  exact LinearMap.congr_fun h u

omit [FiniteDimensional ℂ P] in
private theorem section_wedge (u : T) :
    iₐ (πₐ u) = (1 / 2 : ℂ) • (u - Fₜ u) := by
  have h : (iₐ).comp πₐ = (1 / 2 : ℂ) • (LinearMap.id - Fₜ) := by
    apply TensorProduct.ext'
    intro x y
    simp [wedgeProjection_tmul, alternatingSection_wedge]
  exact LinearMap.congr_fun h u

omit [FiniteDimensional ℂ P] in
private theorem wedge_of_flip_fixed {u : T} (h : Fₜ u = u) : πₐ u = 0 := by
  have hz : iₐ (πₐ u) = 0 := by simp [section_wedge, h]
  simpa only [wedge_section, map_zero] using congrArg πₐ hz

omit [FiniteDimensional ℂ P] in
private theorem evaluation_section (hs : s.IsSymm) (u : E) : evaluation s (iₐ u) = 0 := by
  have h : (evaluation s).comp iₐ = 0 := by
    apply wedge_ext
    intro x y
    simp [alternatingSection_wedge, hs.eq x y]
  exact LinearMap.congr_fun h u

private theorem wedge_coevaluation (hs : s.IsSymm) : πₐ (rungCoevaluation hn) = 0 := by
  apply wedge_of_flip_fixed
  apply (tensorDual hn).injective
  apply TensorProduct.ext'
  intro x y
  rw [flip_pairing, coevaluation_pairing hn hs, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  exact hs.eq y x

private theorem wedge_adjoint (s₄ : BilinForm ℂ Q) {C : T →ₗ[ℂ] Q}
    (hC : C.comp Fₜ = C) (q : Q) : πₐ (rungAdjoint hn s₄ C q) = 0 := by
  apply wedge_of_flip_fixed
  apply (tensorDual hn).injective
  apply LinearMap.ext
  intro u
  rw [flip_pairing, rungAdjoint_pairing, rungAdjoint_pairing]
  exact congrArg (s₄ q) (LinearMap.congr_fun hC u)

omit [FiniteDimensional ℂ P] in
private theorem product_section {C : T →ₗ[ℂ] Q} (hC : C.comp Fₜ = C) (u : E) :
    C (iₐ u) = 0 := by
  have h : C.comp iₐ = 0 := by
    apply wedge_ext
    intro x y
    have hxy : C (y ⊗ₜ[ℂ] x) = C (x ⊗ₜ[ℂ] y) := LinearMap.congr_fun hC (x ⊗ₜ[ℂ] y)
    simp [alternatingSection_wedge, hxy]
  exact LinearMap.congr_fun h u

private theorem evaluation_adjoint (hs : s.IsSymm) (s₄ : BilinForm ℂ Q)
    {C : T →ₗ[ℂ] Q} (hC : C (rungCoevaluation hn) = 0) (q : Q) :
    evaluation s (rungAdjoint hn s₄ C q) = 0 := by
  rw [← coevaluation_pairing hn hs]
  change tensorDual hn (rungCoevaluation hn) (rungAdjoint hn s₄ C q) = _
  have hs' : LinearMap.IsSymm s := ⟨fun x y => hs.eq x y⟩
  have hsym : (s.tmul s).IsSymm := LinearMap.IsSymm.tmul hs' hs'
  calc
    _ = s.tmul s (rungCoevaluation hn) (rungAdjoint hn s₄ C q) := tensorDual_pairing hn _ _
    _ = s.tmul s (rungAdjoint hn s₄ C q) (rungCoevaluation hn) := hsym.eq _ _
    _ = tensorDual hn (rungAdjoint hn s₄ C q) (rungCoevaluation hn) :=
      (tensorDual_pairing hn _ _).symm
    _ = 0 := by rw [rungAdjoint_pairing, hC, map_zero]

private abbrev coevaluationMap : ℂ →ₗ[ℂ] T :=
  LinearMap.toSpanSingleton ℂ T (rungCoevaluation hn)

private abbrev alternatingBase : Module.End ℂ T :=
  a₀ • 1 + (a₁ - a₀) • (iₐ).comp πₐ

private abbrev liftedGram {S : Type*} [AddCommGroup S] [Module ℂ S]
    (f : E →ₗ[ℂ] S) (g : S →ₗ[ℂ] E) : Module.End ℂ T :=
  ((iₐ).comp g).comp (f.comp πₐ)

/-- The Ward expression for the weight-four rung Gram on the ordered tensor
square, using the determinant form on the exterior square. -/
def mixedRungOperator (s₄ : BilinForm ℂ Q) (t : BilinForm ℂ R)
    (B : E →ₗ[ℂ] P) (D : E →ₗ[ℂ] R) (C : T →ₗ[ℂ] Q) : Module.End ℂ T :=
  alternatingBase + (29 / 25 : ℂ) • liftedGram B (exteriorAdjoint hn s B) +
    (2 : ℂ) • liftedGram D (exteriorAdjoint hn t D) + (rungAdjoint hn s₄ C).comp C +
    (75 / 2096 : ℂ) • (coevaluationMap hn).comp (evaluation s)

private theorem trace_fourth_add {U Z : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    (X : Module.End ℂ U) (f : U →ₗ[ℂ] Z) (g : Z →ₗ[ℂ] U) (a c k : ℂ)
    (hk : k ≠ 0) (hfg : f.comp g = k • LinearMap.id)
    (hXg : X.comp g = a • g) (hfX : f.comp X = a • f) :
    LinearMap.trace ℂ U ((X + c • g.comp f) ^ 4) =
      LinearMap.trace ℂ U (X ^ 4) +
        ((a + c * k) ^ 4 - a ^ 4) * (Module.finrank ℂ Z : ℂ) := by
  let J : Module.End ℂ U := k⁻¹ • g.comp f
  have hJ : J * J = J := by
    simp only [J, smul_mul_assoc, mul_smul_comm, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, ← LinearMap.comp_assoc f g f, hfg,
      LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, smul_smul]
    rw [inv_mul_cancel₀ hk, mul_one]
  have hXJ : X * J = a • J := by
    simp only [J, mul_smul_comm, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hXg, LinearMap.smul_comp, smul_smul, mul_comm k⁻¹ a]
  have hJX : J * X = a • J := by
    simp only [J, smul_mul_assoc, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      hfX, LinearMap.comp_smul, smul_smul, mul_comm k⁻¹ a]
  have hpow (n : ℕ) : X ^ n * J = a ^ n • J := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hXJ, mul_smul_comm, ih, smul_smul, pow_succ, mul_comm]
  have hshift (n : ℕ) :
      (X + (c * k) • J) ^ n = X ^ n + ((a + c * k) ^ n - a ^ n) • J := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ, ih, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, hpow, hJX, hJ,
        smul_smul, add_assoc, ← add_smul]
      congr 1
      apply congrArg (fun z : ℂ => z • J)
      ring
  have hc : (c * k) • J = c • g.comp f := by
    simp [J, smul_smul, hk]
  have htr : LinearMap.trace ℂ U J = (Module.finrank ℂ Z : ℂ) := by
    rw [show LinearMap.trace ℂ U J = k⁻¹ * LinearMap.trace ℂ U (g.comp f) by
      simp [J, smul_eq_mul]]
    rw [LinearMap.trace_comp_comm' f g, hfg, map_smul, LinearMap.trace_id, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rw [← hc, hshift, map_add, map_smul, htr, smul_eq_mul]

end TensorOperators

set_option maxHeartbeats 1000000 in
-- The trace calculation elaborates five updates on the tensor endomorphism algebra.
/-- The fourth trace follows from the Ward contractions, the vanishing
weight-four primary Casimir, and the three primary dimensions. -/
public theorem mixedRungOperator_fourth_trace
    {P Q R : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {s : BilinForm ℂ P} {hn : s.Nondegenerate}
    [FiniteDimensional ℂ Q] [FiniteDimensional ℂ R]
    {s₄ : BilinForm ℂ Q} {t : BilinForm ℂ R}
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R} {C : (P ⊗[ℂ] P) →ₗ[ℂ] Q}
    (hs : s.IsSymm) (w : WardContractions B D hn t)
    (hSym : C.comp (TensorProduct.comm ℂ P P).toLinearMap = C)
    (hSquare : C.comp (rungAdjoint hn s₄ C) = (1593 : ℂ) • LinearMap.id)
    (hCasimir : C (rungCoevaluation hn) = 0)
    (hDim : (Module.finrank ℂ P, Module.finrank ℂ Q, Module.finrank ℂ R) =
      (42987519, 40448921875, 8463511703277)) :
    LinearMap.trace ℂ (P ⊗[ℂ] P) (mixedRungOperator hn s₄ t B D C ^ 4) =
      533775910978904951167998037281 / 65536 := by
  have hp : Module.finrank ℂ P = 42987519 := congrArg Prod.fst hDim
  have hq : Module.finrank ℂ Q = 40448921875 := congrArg (fun d => d.2.1) hDim
  have hr : Module.finrank ℂ R = 8463511703277 := congrArg (fun d => d.2.2) hDim
  let π : (P ⊗[ℂ] P) →ₗ[ℂ] (⋀[ℂ]^2 P) := wedgeProjection
  let i : (⋀[ℂ]^2 P) →ₗ[ℂ] (P ⊗[ℂ] P) := alternatingSection
  let X₀ : Module.End ℂ (P ⊗[ℂ] P) := a₀ • 1
  let X₁ : Module.End ℂ (P ⊗[ℂ] P) := alternatingBase
  let b := exteriorAdjoint hn s B
  let d := exteriorAdjoint hn t D
  let X₂ := X₁ + (29 / 25 : ℂ) • liftedGram B b
  let X₃ := X₂ + (2 : ℂ) • liftedGram D d
  let X₄ := X₃ + (rungAdjoint hn s₄ C).comp C
  have h₁ : LinearMap.trace ℂ (P ⊗[ℂ] P) (X₁ ^ 4) = LinearMap.trace ℂ (P ⊗[ℂ] P) (X₀ ^ 4) := by
    have e := trace_fourth_add X₀ π i a₀ (a₁ - a₀) 1 (by norm_num)
      (LinearMap.ext fun u => by simpa [π, i] using wedge_section u)
      (LinearMap.ext fun u => by simp [X₀, i])
      (LinearMap.ext fun u => by simp [X₀, π])
    rw [show (a₀ + (a₁ - a₀) * 1) ^ 4 - a₀ ^ 4 = 0 by norm_num, zero_mul, add_zero] at e
    exact e
  have h₂ := trace_fourth_add X₁ (B.comp π) (i.comp b) a₁ (29 / 25) (104725 / 8)
    (by norm_num)
    (LinearMap.ext fun p => by simp [b, π, i, wedge_section, bracket_adjoint w])
    (LinearMap.ext fun p => by
      simp only [i, X₁, alternatingBase, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, wedge_section]
      module)
    (LinearMap.ext fun u => by
      simp only [π, X₁, alternatingBase, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul, wedge_section]
      module)
  have h₃ := trace_fourth_add X₂ (D.comp π) (i.comp d) a₁ 2 41 (by norm_num)
    (LinearMap.ext fun r => by simp [d, π, i, wedge_section, weightFive_adjoint w])
    (LinearMap.ext fun r => by
      simp only [i, X₂, X₁, alternatingBase, liftedGram, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, wedge_section, d, reverse_mixed_adjoint hs w,
        map_zero, smul_zero, add_zero]
      module)
    (LinearMap.ext fun u => by
      simp only [π, X₂, X₁, alternatingBase, liftedGram, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul, wedge_section,
        b, mixed_adjoint w, smul_zero, add_zero]
      module)
  have h₄ := trace_fourth_add X₃ C (rungAdjoint hn s₄ C) a₀ 1 1593 (by norm_num) hSquare
    (LinearMap.ext fun q => by
      simp [X₃, X₂, X₁, alternatingBase, liftedGram, wedge_adjoint hn s₄ hSym q])
    (LinearMap.ext fun u => by
      simp [X₃, X₂, X₁, alternatingBase, liftedGram, product_section hSym])
  have h₅ := trace_fourth_add X₄ (evaluation s) (coevaluationMap hn) a₀ (75 / 2096)
    (Module.finrank ℂ P : ℂ) (by rw [hp]; norm_num)
    (LinearMap.ext fun c => by
      simp [LinearMap.toSpanSingleton_apply, evaluation_coevaluation hn hs, mul_comm])
    (LinearMap.ext fun c => by
      simp [X₄, X₃, X₂, X₁, alternatingBase, liftedGram, LinearMap.toSpanSingleton_apply,
        wedge_coevaluation hn hs, hCasimir])
    (LinearMap.ext fun u => by
      simp [X₄, X₃, X₂, X₁, alternatingBase, liftedGram, evaluation_section hs,
        evaluation_adjoint hn hs s₄ hCasimir])
  rw [show mixedRungOperator hn s₄ t B D C =
    X₄ + (75 / 2096 : ℂ) • (coevaluationMap hn).comp (evaluation s) by simp [mixedRungOperator, X₄,
      X₃, X₂, X₁, b, d]]
  rw [h₅, show X₄ = X₃ + (1 : ℂ) • (rungAdjoint hn s₄ C).comp C by simp [X₄],
    h₄, h₃, h₂, h₁]
  simp only [X₀, smul_pow, one_pow, map_smul, LinearMap.trace_one,
    Module.finrank_tensorProduct, Module.finrank_self, hp, hq, hr, smul_eq_mul]
  norm_num

section GramPairing

variable {P Q R : Type*}
  [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
  {s : BilinForm ℂ P} {hn : s.Nondegenerate}
  {s₄ : BilinForm ℂ Q} {t : BilinForm ℂ R}
  {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R} {C : (P ⊗[ℂ] P) →ₗ[ℂ] Q}

local notation "E" => (⋀[ℂ]^2 P)
local notation "iₐ" => (alternatingSection : E →ₗ[ℂ] (P ⊗[ℂ] P))

omit [FiniteDimensional ℂ P] in
private theorem section_pairing (u : E) (c d : P) :
    s.tmul s (iₐ u) (c ⊗ₜ[ℂ] d) = (1 / 2 : ℂ) * s.exteriorPower 2 u (wedge c d) := by
  have h : ((s.tmul s).flip (c ⊗ₜ[ℂ] d)).comp iₐ =
      (1 / 2 : ℂ) • (s.exteriorPower 2).flip (wedge c d) := by
    apply wedge_ext
    intro a b
    change s.tmul s (iₐ (wedge a b)) (c ⊗ₜ[ℂ] d) =
      (1 / 2 : ℂ) • s.exteriorPower 2 (wedge a b) (wedge c d)
    rw [alternatingSection_wedge, ← neg_neg (s.exteriorPower 2 (wedge a b) (wedge c d)),
      ← W_pairing, W_wedge_apply]
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]
    ring
  exact LinearMap.congr_fun h u

private theorem mixedRungOperator_pairing
    (hs : s.IsSymm) (A : P →ₗ[ℂ] Module.End ℂ P)
    (hfact : commutator A = (-W s).comp (mixedOperator hn t B D)) (a b c d : P) :
    s.tmul s (mixedRungOperator hn s₄ t B D C (a ⊗ₜ[ℂ] b)) (c ⊗ₜ[ℂ] d) =
      -s c ((A a * A b - A b * A a) d) +
      s₄ (C (a ⊗ₜ[ℂ] b)) (C (c ⊗ₜ[ℂ] d)) +
      (1 / 2 : ℂ) * s (B (wedge a b)) (B (wedge c d)) +
      (75 / 2096 : ℂ) * s a b * s c d + (3 / 8 : ℂ) * s a c * s b d := by
  have hcomm := LinearMap.congr_fun (LinearMap.congr_fun hfact (wedge a b)) d
  simp only [commutator_wedge, LinearMap.comp_apply, LinearMap.neg_apply] at hcomm
  have hcommPair :
      -s c ((A a * A b - A b * A a) d) =
        s.exteriorPower 2 (mixedOperator hn t B D (wedge a b)) (wedge c d) := by
    rw [hcomm, map_neg, neg_neg, hs.eq c _, W_pairing, LocalOPE.wedge_swap c d, map_neg, neg_neg]
  have hAdj (q : Q) :
      s.tmul s (rungAdjoint hn s₄ C q) (c ⊗ₜ[ℂ] d) = s₄ q (C (c ⊗ₜ[ℂ] d)) :=
    (tensorDual_pairing hn _ _).symm.trans (rungAdjoint_pairing hn s₄ C q _)
  have hCov : s.tmul s (rungCoevaluation hn) (c ⊗ₜ[ℂ] d) = s c d := by
    rw [← tensorDual_pairing hn, coevaluation_pairing hn hs, TensorProduct.lift.tmul]
  rw [hcommPair]
  simp only [mixedRungOperator, alternatingBase, liftedGram, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, Module.End.one_apply, map_add, map_smul,
    wedgeProjection_tmul, section_pairing, hAdj, hCov, LinearMap.toSpanSingleton_apply,
    TensorProduct.lift.tmul, LinearMap.BilinForm.tensorDistrib_tmul,
    mixedOperator, LinearMap.id_apply, exteriorAdjoint_pairing, smul_eq_mul]
  ring

end GramPairing

/-- An operator realizing the pointwise mixed rung pairing has the Ward fourth trace
when the projected commutator factors through the alternating Ward operator. -/
theorem mixedRungGram_fourth_trace
    {P Q R : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {s : BilinForm ℂ P} {hn : s.Nondegenerate}
    [FiniteDimensional ℂ Q] [FiniteDimensional ℂ R]
    {s₄ : BilinForm ℂ Q} {t : BilinForm ℂ R}
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R} {C : (P ⊗[ℂ] P) →ₗ[ℂ] Q}
    (hs : s.IsSymm) (w : WardContractions B D hn t)
    (hSym : C.comp (TensorProduct.comm ℂ P P).toLinearMap = C)
    (hSquare : C.comp (rungAdjoint hn s₄ C) = (1593 : ℂ) • LinearMap.id)
    (hCasimir : C (rungCoevaluation hn) = 0)
    (hDim : (Module.finrank ℂ P, Module.finrank ℂ Q, Module.finrank ℂ R) =
      (42987519, 40448921875, 8463511703277))
    (M : Module.End ℂ (P ⊗[ℂ] P)) (A : P →ₗ[ℂ] Module.End ℂ P)
    (hfact : commutator A = (-W s).comp (mixedOperator hn t B D))
    (hGram : ∀ a b c d : P, s.tmul s (M (a ⊗ₜ[ℂ] b)) (c ⊗ₜ[ℂ] d) =
      -s c ((A a * A b - A b * A a) d) +
      s₄ (C (a ⊗ₜ[ℂ] b)) (C (c ⊗ₜ[ℂ] d)) +
      (1 / 2 : ℂ) * s (B (wedge a b)) (B (wedge c d)) +
      (75 / 2096 : ℂ) * s a b * s c d + (3 / 8 : ℂ) * s a c * s b d) :
    M = mixedRungOperator hn s₄ t B D C ∧
      LinearMap.trace ℂ (P ⊗[ℂ] P) (M ^ 4) = 533775910978904951167998037281 / 65536 := by
  have hm : M = mixedRungOperator hn s₄ t B D C := by
    apply TensorProduct.ext'
    intro a b
    apply (tensorDual hn).injective
    apply TensorProduct.ext'
    intro c d
    rw [tensorDual_pairing, tensorDual_pairing, hGram,
      mixedRungOperator_pairing hs A hfact]
  refine ⟨hm, ?_⟩
  rw [hm]
  exact mixedRungOperator_fourth_trace hs w hSym hSquare hCasimir hDim


run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``mixedRungOperator_fourth_trace, ``mixedRungGram_fourth_trace] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Unexpected axiom closure for {name}: {axioms}"


end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
