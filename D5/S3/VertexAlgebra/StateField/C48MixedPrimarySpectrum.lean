/- GID: D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reconstruct the c=48 primary bracket up to sign from the Jacobi operator. -/

module

public import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryExterior
import all D5.S3.VertexAlgebra.StateField.C48MixedPrimaryExterior
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Center
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The Ward contractions recover the bracket Gram from the Jacobi operator.
The cyclic pairings and the mixed commutator identity then recover the bracket up to sign. -/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE

open LinearMap (BilinForm)
open scoped TensorProduct

noncomputable section

variable {P R : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]

local notation "E" => (⋀[ℂ]^2 P)

section Pairing

variable [FiniteDimensional ℂ P] {s : BilinForm ℂ P}

/-- The transpose of a map out of the exterior square with respect to the
determinant form and the target pairing. -/
@[expose] def exteriorAdjoint (hn : s.Nondegenerate) (t : BilinForm ℂ R)
    (f : E →ₗ[ℂ] R) : R →ₗ[ℂ] E :=
  (LinearEquiv.ofBijective _ (s.bijective_exteriorPower 2 (s.toDual hn).bijective)).symm.toLinearMap
    ∘ₗ f.dualMap ∘ₗ t

@[simp] private theorem exteriorAdjoint_pairing (hn : s.Nondegenerate) (t : BilinForm ℂ R)
    (f : E →ₗ[ℂ] R) (r : R) (u : E) :
    s.exteriorPower 2 (exteriorAdjoint hn t f r) u = t r (f u) := by
  let e := LinearEquiv.ofBijective _ (s.bijective_exteriorPower 2 (s.toDual hn).bijective)
  exact LinearMap.congr_fun (e.apply_symm_apply (f.dualMap (t r))) u

omit [FiniteDimensional ℂ P] in
private theorem exteriorPairing_symm (hs : s.IsSymm) (u v : E) :
    s.exteriorPower 2 u v = s.exteriorPower 2 v u := by
  have h : s.exteriorPower 2 = (s.exteriorPower 2).flip := by
    apply wedge_ext
    intro a b
    change s.exteriorPower 2 (wedge a b) = (s.exteriorPower 2).flip (wedge a b)
    apply wedge_ext
    intro x y
    change s.exteriorPower 2 (wedge a b) (wedge x y) =
      s.exteriorPower 2 (wedge x y) (wedge a b)
    rw [← neg_inj, ← W_pairing, ← W_pairing, W_wedge_apply, W_wedge_apply]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hs.eq x a, hs.eq y b, hs.eq x b, hs.eq y a]
    ring
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

variable (hn : s.Nondegenerate) (t : BilinForm ℂ R)

/-- The reviewed two-point Ward contractions of the weight-three and weight-five maps. -/
structure WardContractions (B : E →ₗ[ℂ] P) (D : E →ₗ[ℂ] R)
    (hn : s.Nondegenerate) (t : BilinForm ℂ R) : Prop where
  bracket : B.comp (exteriorAdjoint hn s B) = (104725 / 8 : ℂ) • LinearMap.id
  weightFive : D.comp (exteriorAdjoint hn t D) = (41 : ℂ) • LinearMap.id
  mixed : D.comp (exteriorAdjoint hn s B) = 0

/-- The Gram operator of the alternating bracket. -/
private def bracketGram (B : E →ₗ[ℂ] P) : Module.End ℂ E := (exteriorAdjoint hn s B).comp B

/-- The Gram operator of the projected weight-five product. -/
private def weightFiveGram (D : E →ₗ[ℂ] R) : Module.End ℂ E := (exteriorAdjoint hn t D).comp D

/-- The exterior-square operator representing the commutator of the weight-three modes. -/
@[expose] def mixedOperator (B : E →ₗ[ℂ] P) (D : E →ₗ[ℂ] R) : Module.End ℂ E :=
  (2 / 25 : ℂ) • (exteriorAdjoint hn s B).comp B + (exteriorAdjoint hn t D).comp D +
    (-3 / 8 : ℂ) • LinearMap.id

/-- The exterior-square operator representing the Jacobi defect. -/
@[expose] def jacobiOperator (B : E →ₗ[ℂ] P) (D : E →ₗ[ℂ] R) : Module.End ℂ E :=
  (-23 / 25 : ℂ) • (exteriorAdjoint hn s B).comp B + (exteriorAdjoint hn t D).comp D +
    (-3 / 8 : ℂ) • LinearMap.id

variable {hn t}
variable {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}

/-- The common kernel of the two alternating products. -/
private abbrev commonKernel (B : E →ₗ[ℂ] P) (D : E →ₗ[ℂ] R) : Submodule ℂ E :=
  LinearMap.ker B ⊓ LinearMap.ker D
local notation "τ" => (104725 / 8 : ℂ)

private theorem bracket_adjoint (w : WardContractions B D hn t)
    (p : P) : B ((exteriorAdjoint hn s B) p) = τ • p :=
  LinearMap.congr_fun w.bracket p

private theorem weightFive_adjoint (w : WardContractions B D hn t)
    (r : R) : D ((exteriorAdjoint hn t D) r) = (41 : ℂ) • r :=
  LinearMap.congr_fun w.weightFive r

private theorem mixed_adjoint (w : WardContractions B D hn t)
    (p : P) : D ((exteriorAdjoint hn s B) p) = 0 :=
  LinearMap.congr_fun w.mixed p

private theorem reverse_mixed_adjoint
    (hs : s.IsSymm) (w : WardContractions B D hn t) (r : R) : B ((exteriorAdjoint hn t D) r) = 0 := by
  apply (s.toDual hn).injective
  ext p
  change s (B ((exteriorAdjoint hn t D) r)) p = s 0 p
  rw [hs.eq (B _) p, ← exteriorAdjoint_pairing hn s B, exteriorPairing_symm hs,
    exteriorAdjoint_pairing, mixed_adjoint w]
  simp

/-- The two adjoint images and the common kernel give complementary coordinates.
The forward map takes (p, r, k) to B*p + D*r + k. -/
private def wardDecomposition
    (hs : s.IsSymm) (w : WardContractions B D hn t) :
    (P × R × (commonKernel B D)) ≃ₗ[ℂ] E := by
  let split : E →ₗ[ℂ] E :=
    LinearMap.id - τ⁻¹ • bracketGram hn B - (41 : ℂ)⁻¹ • weightFiveGram hn t D
  have split_apply (u : E) :
      split u = u - τ⁻¹ • exteriorAdjoint hn s B (B u) -
        (41 : ℂ)⁻¹ • exteriorAdjoint hn t D (D u) := rfl
  have split_mem (u : E) : split u ∈ (commonKernel B D) := by
    change B (split u) = 0 ∧ D (split u) = 0
    rw [split_apply]
    simp only [map_sub, map_smul, bracket_adjoint w, reverse_mixed_adjoint hs w,
      weightFive_adjoint w, mixed_adjoint w, smul_zero, sub_zero]
    constructor <;> module
  let tail := LinearMap.snd ℂ P (R × commonKernel B D)
  let restore : P × R × commonKernel B D →ₗ[ℂ] E :=
    (exteriorAdjoint hn s B).comp (LinearMap.fst ℂ P (R × commonKernel B D)) +
      (exteriorAdjoint hn t D).comp ((LinearMap.fst ℂ R (commonKernel B D)).comp tail) +
      (commonKernel B D).subtype.comp ((LinearMap.snd ℂ R (commonKernel B D)).comp tail)
  let coords : E →ₗ[ℂ] P × R × (commonKernel B D) :=
    (τ⁻¹ • B).prod (((41 : ℂ)⁻¹ • D).prod (split.codRestrict (commonKernel B D) split_mem))
  refine LinearEquiv.ofLinearMap restore coords ?_ ?_
  · apply LinearMap.ext
    intro u
    change exteriorAdjoint hn s B (τ⁻¹ • B u) +
      exteriorAdjoint hn t D ((41 : ℂ)⁻¹ • D u) + split u = u
    rw [split_apply, map_smul, map_smul]
    abel
  · apply LinearMap.ext
    rintro ⟨p, r, k⟩
    have hkB : B (k : E) = 0 := k.property.1
    have hkD : D (k : E) = 0 := k.property.2
    have hb : B (exteriorAdjoint hn s B p + exteriorAdjoint hn t D r + (k : E)) = τ • p := by
      simp [bracket_adjoint w, reverse_mixed_adjoint hs w, hkB]
    have hd : D (exteriorAdjoint hn s B p + exteriorAdjoint hn t D r + (k : E)) = (41 : ℂ) • r := by
      simp [mixed_adjoint w, weightFive_adjoint w, hkD]
    apply Prod.ext
    · change τ⁻¹ • B ((exteriorAdjoint hn s B) p + (exteriorAdjoint hn t D) r + (k : E)) = p
      rw [hb]
      module
    · apply Prod.ext
      · change (41 : ℂ)⁻¹ • D ((exteriorAdjoint hn s B) p + (exteriorAdjoint hn t D) r + (k : E)) = r
        rw [hd]
        module
      · apply Subtype.ext
        change split ((exteriorAdjoint hn s B) p + (exteriorAdjoint hn t D) r + (k : E)) = (k : E)
        rw [split_apply, hb, hd, map_smul, map_smul]
        module

private theorem wardDecomposition_apply
    (hs : s.IsSymm) (w : WardContractions B D hn t)
    (v : P × R × (commonKernel B D)) :
    wardDecomposition hs w v =
      exteriorAdjoint hn s B v.1 + exteriorAdjoint hn t D v.2.1 + (v.2.2 : E) := rfl

private theorem ward_block_action
    (hs : s.IsSymm) (w : WardContractions B D hn t) (a b c : ℂ)
    (v : P × R × (commonKernel B D)) :
    ((a • bracketGram hn B + b • weightFiveGram hn t D + c • LinearMap.id : Module.End ℂ E))
      (wardDecomposition hs w v) =
      wardDecomposition hs w ((a * τ + c) • v.1, (b * 41 + c) • v.2.1, c • v.2.2) := by
  rcases v with ⟨p, r, k⟩
  have hkB : B (k : E) = 0 := k.property.1
  have hkD : D (k : E) = 0 := k.property.2
  simp only [wardDecomposition_apply, bracketGram, weightFiveGram, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    bracket_adjoint w, reverse_mixed_adjoint hs w, mixed_adjoint w, weightFive_adjoint w,
    hkB, hkD, map_zero, smul_zero, zero_add, add_zero, map_smul, Submodule.coe_smul,
    smul_smul, add_smul]

private theorem mixed_block_action
    (hs : s.IsSymm) (w : WardContractions B D hn t)
    (v : P × R × (commonKernel B D)) :
    (mixedOperator hn t B D) (wardDecomposition hs w v) =
      wardDecomposition hs w
        ((8375 / 8 : ℂ) • v.1, (325 / 8 : ℂ) • v.2.1, (-3 / 8 : ℂ) • v.2.2) := by
  unfold mixedOperator
  simpa only [bracketGram, weightFiveGram, one_smul, show (2 / 25 : ℂ) * τ + -3 / 8 = 8375 / 8 by norm_num,
    show (1 : ℂ) * 41 + -3 / 8 = 325 / 8 by norm_num] using
      ward_block_action hs w (2 / 25) 1 (-3 / 8) v

/-- The fourth trace on the exterior square from the two Ward adjoint images
and their common kernel. -/
theorem mixedOperator_fourth_trace [FiniteDimensional ℂ R]
    (hs : s.IsSymm) (w : WardContractions B D hn t)
    (hDim : (Module.finrank ℂ P, Module.finrank ℂ R) = (42987519, 8463511703277)) :
    LinearMap.trace ℂ E ((mixedOperator hn t B D) ^ 4) =
      305910442629721163390625 / 4096 := by
  have ⟨hp, hr⟩ := Prod.mk.inj hDim
  let Q := commonKernel B D
  let e := wardDecomposition hs w
  have hdim := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, exteriorPower.finrank_eq, hp, hr] at hdim
  have hE : (42987519 : ℕ).choose 2 = 923963373393921 := by norm_num [Nat.choose_two_right]
  have hQ : Module.finrank ℂ (commonKernel B D) = 915499818703125 := by omega
  let a : Module.End ℂ P := (8375 / 8 : ℂ) • LinearMap.id
  let b : Module.End ℂ R := (325 / 8 : ℂ) • LinearMap.id
  let c : Module.End ℂ Q := (-3 / 8 : ℂ) • LinearMap.id
  let L := a.prodMap (b.prodMap c)
  have hL : e.conjRingEquiv L = mixedOperator hn t B D := by
    apply LinearMap.ext
    intro u
    obtain ⟨v, rfl⟩ := e.surjective u
    change e (L (e.symm (e v))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact (mixed_block_action hs w v).symm
  have hblocks (n : ℕ) : L ^ n = (a ^ n).prodMap ((b ^ n).prodMap (c ^ n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ, ih, L, LinearMap.prodMap_mul]
  rw [← hL, ← map_pow]
  change LinearMap.trace ℂ E (e.conj (L ^ 4)) = _
  rw [LinearMap.trace_conj', hblocks, LinearMap.trace_prodMap',
    LinearMap.trace_prodMap']
  simp only [a, b, c, ← Module.End.one_eq_id, smul_pow, one_pow, map_smul,
    LinearMap.trace_one, hp, hr, hQ, smul_eq_mul]
  norm_num

/-- The tensor operator obtained by joining one pair of bracket inputs with
the inverse primary pairing. The dual basis is taken for the bilinear form. -/
@[expose] def cubeTransfer {ι : Type*} [Fintype ι] (basis : Module.Basis ι ℂ P)
    (B : E →ₗ[ℂ] P) : Module.End ℂ (P ⊗[ℂ] P) :=
  let A := (-W s).comp (exteriorAdjoint hn s B)
  ∑ i, TensorProduct.map (A (basis i)) (A ((s.toDual hn).symm (basis.coord i)))

omit [FiniteDimensional ℂ P] in
private def wedgeProjection : (P ⊗[ℂ] P) →ₗ[ℂ] E :=
  have update_first (x z : P) : Function.update ![(0 : P), z] 0 x = ![x, z] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  TensorProduct.lift
    { toFun := fun x => (exteriorPower.ιMulti ℂ 2).toMultilinearMap.toLinearMap ![x, 0] 1
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        rw [LinearMap.add_apply]
        change wedge (x + y) z = wedge x z + wedge y z
        simpa only [wedge, update_first] using
          (exteriorPower.ιMulti ℂ 2 (M := P)).map_update_add ![0, z] 0 x y
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro z
        rw [LinearMap.smul_apply, RingHom.id_apply]
        change wedge (c • x) z = c • wedge x z
        simpa only [wedge, update_first] using
          (exteriorPower.ιMulti ℂ 2 (M := P)).map_update_smul ![0, z] 0 c x }

omit [FiniteDimensional ℂ P] in
private theorem wedgeProjection_tmul (x y : P) :
    wedgeProjection (x ⊗ₜ[ℂ] y) = wedge x y := by
  change exteriorPower.ιMulti ℂ 2 (Function.update ![x, 0] 1 y) = wedge x y
  congr 1
  exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

omit [FiniteDimensional ℂ P] in
private def alternatingSection : E →ₗ[ℂ] (P ⊗[ℂ] P) :=
  let m := TensorProduct.mk ℂ P P
  (1 / 2 : ℂ) • exteriorSquareLift (m - m.flip) (fun x => sub_self (m x x))

omit [FiniteDimensional ℂ P] in
private theorem alternatingSection_wedge (x y : P) :
    alternatingSection (wedge x y) = (1 / 2 : ℂ) • (x ⊗ₜ[ℂ] y - y ⊗ₜ[ℂ] x) := by
  rw [alternatingSection, LinearMap.smul_apply, exteriorSquareLift_wedge]
  rfl

private theorem trace_sub_flip_pow {K : Module.End ℂ (P ⊗[ℂ] P)} {L : Module.End ℂ E}
    (h : wedgeProjection ∘ₗ K = L ∘ₗ wedgeProjection) (n : ℕ) :
    LinearMap.trace ℂ (P ⊗[ℂ] P) (K ^ n) -
        LinearMap.trace ℂ (P ⊗[ℂ] P) ((TensorProduct.comm ℂ P P).toLinearMap ∘ₗ K ^ n) =
      2 * LinearMap.trace ℂ E (L ^ n) := by
  have hsplit : (wedgeProjection ∘ₗ alternatingSection : Module.End ℂ E) = LinearMap.id := by
    apply wedge_ext
    intro x y
    change wedgeProjection (alternatingSection (wedge x y)) = wedge x y
    rw [alternatingSection_wedge, map_smul, map_sub, wedgeProjection_tmul,
      wedgeProjection_tmul, LocalOPE.wedge_swap x y]
    module
  have hproj : (2 : ℂ) • (alternatingSection ∘ₗ wedgeProjection : Module.End ℂ (P ⊗[ℂ] P)) =
      LinearMap.id - (TensorProduct.comm ℂ P P).toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, wedgeProjection_tmul,
      alternatingSection_wedge, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul]
    module
  have hpow (j : ℕ) : wedgeProjection ∘ₗ (K ^ j) = (L ^ j) ∘ₗ wedgeProjection := by
    induction j with
    | zero => simp only [pow_zero, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]
    | succ j ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, h, LinearMap.comp_assoc]
  rw [← map_sub]
  change LinearMap.trace ℂ _ (LinearMap.id ∘ₗ (K ^ n) -
    (TensorProduct.comm ℂ P P).toLinearMap ∘ₗ (K ^ n)) = _
  rw [← LinearMap.sub_comp, ← hproj, LinearMap.smul_comp, map_smul, smul_eq_mul,
    LinearMap.comp_assoc, LinearMap.trace_comp_comm', hpow,
    LinearMap.comp_assoc, hsplit, LinearMap.comp_id]

private theorem bracketAction_apply
    (cyc : ∀ a x y, s (B (wedge a x)) y = s a (B (wedge x y))) (a x : P) :
    ((-W s).comp (exteriorAdjoint hn s B)) a x = B (wedge a x) := by
  apply (s.toDual hn).injective
  ext y
  change s (-W s (exteriorAdjoint hn s B a) x) y = s (B (wedge a x)) y
  simp only [map_neg, LinearMap.neg_apply, W_pairing, neg_neg, exteriorAdjoint_pairing, cyc]

private theorem cubeTransfer_descends {ι : Type*} [Fintype ι] (basis : Module.Basis ι ℂ P)
    (hs : s.IsSymm) (cyc : ∀ a x y, s (B (wedge a x)) y = s a (B (wedge x y)))
    (hfact : commutator ((-W s).comp (exteriorAdjoint hn s B)) =
      (-W s).comp (mixedOperator hn t B D)) :
    wedgeProjection ∘ₗ cubeTransfer (hn := hn) basis B =
      (mixedOperator hn t B D) ∘ₗ wedgeProjection := by
  let A := (-W s).comp (exteriorAdjoint hn s B)
  have hcyc (a x y : P) : s (A a x) y = s a (A x y) := by
    simpa only [A, bracketAction_apply cyc] using cyc a x y
  have hskew (a x y : P) : s (A a x) y = -s x (A a y) := by
    rw [← hcyc x a y]
    simp only [A, bracketAction_apply cyc, LocalOPE.wedge_swap x a, map_neg, LinearMap.neg_apply]
  have hdual (x y z w : P) :
      (∑ i, s (A (basis i) x) z * s (A ((s.toDual hn).symm (basis.coord i)) y) w) =
        s (A x z) (A y w) := by
    calc
      _ = ∑ i, s (A x z) ((basis.repr (A y w) i) • basis i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcyc (basis i), hcyc ((s.toDual hn).symm (basis.coord i)),
          BilinForm.apply_toDual_symm_apply, hs.eq (basis i), map_smul,
          Module.Basis.coord_apply, smul_eq_mul, mul_comm]
      _ = _ := by rw [← map_sum, basis.sum_repr]
  have hdet (a b z w : P) : s.exteriorPower 2 (wedge a b) (wedge z w) =
      s a z * s b w - s a w * s b z := by
    rw [← neg_inj, ← W_pairing, W_wedge_apply]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  apply TensorProduct.ext'
  intro x y
  apply (s.bijective_exteriorPower 2 (s.toDual hn).bijective).1
  apply wedge_ext
  intro z w
  change s.exteriorPower 2
      (wedgeProjection (cubeTransfer (hn := hn) basis B (x ⊗ₜ[ℂ] y))) (wedge z w) =
    s.exteriorPower 2 (mixedOperator hn t B D (wedgeProjection (x ⊗ₜ[ℂ] y))) (wedge z w)
  have hcomm := LinearMap.congr_fun (LinearMap.congr_fun hfact (wedge x y)) z
  change commutator A (wedge x y) z = -W s (mixedOperator hn t B D (wedge x y)) z at hcomm
  rw [wedgeProjection_tmul]
  change s.exteriorPower 2
      (wedgeProjection ((∑ i, TensorProduct.map (A (basis i))
        (A ((s.toDual hn).symm (basis.coord i)))) (x ⊗ₜ[ℂ] y))) (wedge z w) = _
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, map_sum,
    wedgeProjection_tmul, hdet, Finset.sum_sub_distrib, hdual]
  have hpair : s (commutator A (wedge x y) z) w =
      s.exteriorPower 2 (mixedOperator hn t B D (wedge x y)) (wedge z w) := by
    rw [hcomm, map_neg, LinearMap.neg_apply, W_pairing, neg_neg]
  rw [← hpair, commutator_wedge]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub,
    hskew x (A y z) w, hskew y (A x z) w, hs.eq (A y z) (A x w)]
  ring

omit [FiniteDimensional ℂ P] in
/-- The fourth-power trace with ordinary output identification minus the
fourth-power trace with the two outputs interchanged. -/
@[expose] def cubeTraceDifference (K : Module.End ℂ (P ⊗[ℂ] P)) : ℂ :=
  LinearMap.trace ℂ (P ⊗[ℂ] P) (K ^ 4) -
    LinearMap.trace ℂ (P ⊗[ℂ] P) ((TensorProduct.comm ℂ P P).toLinearMap ∘ₗ K ^ 4)

/-- The ordinary and crossed fourth-power tensor traces differ by twice the
fourth trace on the Ward alternating channel. -/
theorem cubeTrace_sub_twistedCubeTrace [FiniteDimensional ℂ R]
    {ι : Type*} [Fintype ι] (basis : Module.Basis ι ℂ P)
    (hs : s.IsSymm) (w : WardContractions B D hn t)
    (hDim : (Module.finrank ℂ P, Module.finrank ℂ R) = (42987519, 8463511703277))
    (cyc : ∀ a x y, s (B (wedge a x)) y = s a (B (wedge x y)))
    (hfact : commutator ((-W s).comp (exteriorAdjoint hn s B)) =
      (-W s).comp (mixedOperator hn t B D)) :
    cubeTraceDifference (cubeTransfer (hn := hn) basis B) =
      305910442629721163390625 / 2048 := by
  rw [cubeTraceDifference, trace_sub_flip_pow (cubeTransfer_descends basis hs cyc hfact),
    mixedOperator_fourth_trace hs w hDim]
  norm_num

private theorem mixedOperator_surjective
    (hs : s.IsSymm) (w : WardContractions B D hn t) :
    Function.Surjective (mixedOperator hn t B D) := by
  intro u
  obtain ⟨⟨p, r, k⟩, rfl⟩ := (wardDecomposition hs w).surjective u
  refine ⟨wardDecomposition hs w ((8375 / 8 : ℂ)⁻¹ • p, (325 / 8 : ℂ)⁻¹ • r,
    (-3 / 8 : ℂ)⁻¹ • k), ?_⟩
  rw [mixed_block_action]
  simp [smul_smul]

/-- The normalized Jacobi four-form operator recovers the bracket Gram by spectral interpolation. -/
private theorem bracketGram_eq_jacobiFourForm_polynomial
    (hs : s.IsSymm) (w : WardContractions B D hn t) :
    bracketGram hn B = (8 / 88941 : ℂ) •
      ((-jacobiOperator hn t B D) + (325 / 8 : ℂ) • LinearMap.id).comp
        ((-jacobiOperator hn t B D) - (3 / 8 : ℂ) • LinearMap.id) := by
  let F := -jacobiOperator hn t B D
  have hplus : F + (325 / 8 : ℂ) • LinearMap.id =
      (23 / 25 : ℂ) • bracketGram hn B - weightFiveGram hn t D +
        (41 : ℂ) • LinearMap.id := by
    dsimp only [F, jacobiOperator, bracketGram, weightFiveGram]
    module
  have hminus : F - (3 / 8 : ℂ) • LinearMap.id =
      (23 / 25 : ℂ) • bracketGram hn B - weightFiveGram hn t D := by
    dsimp only [F, jacobiOperator, bracketGram, weightFiveGram]
    module
  have hK (u : E) : bracketGram hn B (bracketGram hn B u) = τ • bracketGram hn B u := by
    simp only [bracketGram, LinearMap.comp_apply, bracket_adjoint w, map_smul]
  have hL (u : E) :
      weightFiveGram hn t D (weightFiveGram hn t D u) = (41 : ℂ) • weightFiveGram hn t D u := by
    simp only [weightFiveGram, LinearMap.comp_apply, weightFive_adjoint w, map_smul]
  have hKL (u : E) : bracketGram hn B (weightFiveGram hn t D u) = 0 := by
    simp only [bracketGram, weightFiveGram, LinearMap.comp_apply,
      reverse_mixed_adjoint hs w, map_zero]
  have hLK (u : E) : weightFiveGram hn t D (bracketGram hn B u) = 0 := by
    simp only [bracketGram, weightFiveGram, LinearMap.comp_apply, mixed_adjoint w, map_zero]
  change bracketGram hn B = (8 / 88941 : ℂ) •
    (F + (325 / 8 : ℂ) • LinearMap.id).comp (F - (3 / 8 : ℂ) • LinearMap.id)
  rw [hplus, hminus]
  apply LinearMap.ext
  intro u
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub, map_smul,
    hK, hL, hKL, hLK, smul_zero, sub_zero, zero_sub]
  module

private theorem scalar_of_commutes_W (hs : s.IsSymm) (hn : s.Nondegenerate)
    (hd : 3 ≤ Module.finrank ℂ P) (U : Module.End ℂ P)
    (hcomm : ∀ (u : E) (x : P), U (W s u x) = W s u (U x)) :
    ∃ c : ℂ, U = c • 1 := by
  apply LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
  intro x hi
  let S := Submodule.span ℂ (Set.range ![x, U x])
  have hS : Module.finrank ℂ S = 2 := by
    simpa [S] using finrank_span_eq_card hi
  have hperp : 1 ≤ Module.finrank ℂ (s.orthogonal S) := by
    rw [s.finrank_orthogonal hn S, hS]
    omega
  obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hperp)
  have hzx : s z x = 0 :=
    (hs.eq z x).trans (BilinForm.mem_orthogonal_iff.mp hz x (Submodule.subset_span ⟨0, rfl⟩))
  have hzUx : s z (U x) = 0 :=
    (hs.eq z (U x)).trans
      (BilinForm.mem_orthogonal_iff.mp hz (U x) (Submodule.subset_span ⟨1, rfl⟩))
  have hxU : U x ∉ ℂ ∙ x := by
    simpa only [Set.image_singleton, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hi.notMem_span_image (s := ({0} : Set (Fin 2)))
        (show (1 : Fin 2) ∉ ({0} : Set (Fin 2)) by decide)
  obtain ⟨f, hf, hfspan⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hxU inferInstance
  let y := (s.toDual hn).symm f
  have hyx : s y x = 0 := by
    rw [BilinForm.apply_toDual_symm_apply]
    have hfx : f x ∈ (ℂ ∙ x).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self x)
    rwa [hfspan, Submodule.mem_bot] at hfx
  have hyUx : s y (U x) ≠ 0 := by
    rwa [BilinForm.apply_toDual_symm_apply]
  have h := hcomm (wedge y z) x
  simp only [W_wedge_apply, hzx, hzUx, hyx, zero_smul, sub_zero, map_zero, zero_sub] at h
  exact (smul_ne_zero hyUx hzne) (neg_eq_zero.mp h.symm)

/-- With the cyclic pairings and the mixed commutator identity, the normalized
Jacobi operator determines the alternating primary product up to an overall sign. -/
theorem bracket_eq_or_eq_neg_of_jacobiOperator_eq
    {R₂ : Type*} [AddCommGroup R₂] [Module ℂ R₂]
    {B₁ B₂ : E →ₗ[ℂ] P} {D₁ : E →ₗ[ℂ] R} {D₂ : E →ₗ[ℂ] R₂}
    {t₁ : BilinForm ℂ R} {t₂ : BilinForm ℂ R₂}
    (hs : s.IsSymm) (hd : 3 ≤ Module.finrank ℂ P)
    (w₁ : WardContractions B₁ D₁ hn t₁) (w₂ : WardContractions B₂ D₂ hn t₂)
    (cyc₁ : ∀ a x y, s (B₁ (wedge a x)) y = s a (B₁ (wedge x y)))
    (cyc₂ : ∀ a x y, s (B₂ (wedge a x)) y = s a (B₂ (wedge x y)))
    (hfact : commutator ((-W s).comp (exteriorAdjoint hn s B₁)) =
      (-W s).comp (mixedOperator hn t₁ B₁ D₁))
    (hJ : jacobiOperator hn t₁ B₁ D₁ = jacobiOperator hn t₂ B₂ D₂) :
    B₂ = B₁ ∨ B₂ = -B₁ := by
  have hK : bracketGram hn B₁ = bracketGram hn B₂ := by
    rw [bracketGram_eq_jacobiFourForm_polynomial hs w₁,
      bracketGram_eq_jacobiFourForm_polynomial hs w₂, hJ]
  let C₁ := exteriorAdjoint hn s B₁
  let C₂ := exteriorAdjoint hn s B₂
  let T := τ⁻¹ • B₁.comp C₂
  have hC (p : P) : C₁ (T p) = C₂ p := by
    change C₁ (τ⁻¹ • B₁ (C₂ p)) = C₂ p
    rw [map_smul]
    change τ⁻¹ • bracketGram hn B₁ (C₂ p) = C₂ p
    rw [hK]
    change τ⁻¹ • C₂ (B₂ (C₂ p)) = C₂ p
    rw [bracket_adjoint w₂, map_smul]
    module
  have hpair (p : P) (v : E) : s (T p) (B₁ v) = s p (B₂ v) := by
    rw [← exteriorAdjoint_pairing hn s B₁, ← exteriorAdjoint_pairing hn s B₂]
    change s.exteriorPower 2 (C₁ (T p)) v = s.exteriorPower 2 (C₂ p) v
    rw [hC]
  have hIsom (p q : P) : s (T p) (T q) = s p q := by
    have h := hpair p (C₂ q)
    rw [← hC q, bracket_adjoint w₁, hC q, bracket_adjoint w₂] at h
    simp only [map_smul, smul_eq_mul] at h
    exact mul_left_cancel₀ (by norm_num : τ ≠ 0) h
  have hTs : Function.Surjective T := by
    apply LinearMap.injective_iff_surjective.mp
    intro p q hpq
    apply (s.toDual hn).injective
    ext r
    change s p r = s q r
    rw [← hIsom p r, ← hIsom q r, hpq]
  let A := (-W s).comp C₁
  have hA (a x : P) : A a x = B₁ (wedge a x) := by
    apply (s.toDual hn).injective
    ext y
    change s (-W s (C₁ a) x) y = s (B₁ (wedge a x)) y
    simp only [map_neg, LinearMap.neg_apply, W_pairing, neg_neg, C₁,
      exteriorAdjoint_pairing, cyc₁]
  have hAct (a x : P) : A (T a) x = B₂ (wedge a x) := by
    apply (s.toDual hn).injective
    ext y
    change s (A (T a) x) y = s (B₂ (wedge a x)) y
    rw [hA, cyc₁, hpair, cyc₂]
  have hMove (a x : P) : A (T a) x = A a (T x) := by
    calc
      A (T a) x = B₂ (wedge a x) := hAct a x
      _ = -B₂ (wedge x a) := by rw [LocalOPE.wedge_swap a x, map_neg, neg_neg]
      _ = -B₁ (wedge (T x) a) := by rw [← hAct, hA]
      _ = A a (T x) := by rw [LocalOPE.wedge_swap a (T x), map_neg, neg_neg, hA]
  have hUndo (a x : P) : T (A (T a) x) = A a x := by
    apply (s.toDual hn).injective
    ext r
    obtain ⟨y, rfl⟩ := hTs r
    change s (T (A (T a) x)) (T y) = s (A a x) (T y)
    rw [hIsom]
    calc
      s (A (T a) x) y = s (A x y) (T a) := by rw [hA, cyc₁, hs.eq, hA]
      _ = s x (A y (T a)) := by rw [hA, cyc₁, hA]
      _ = s x (A (T y) a) := by rw [hMove]
      _ = s (A a x) (T y) := by rw [hs.eq x, hA, cyc₁, hA, hs.eq]
  have hprod (a b x : P) : T (A a (A b x)) = A a (A b (T x)) := by
    calc
      T (A a (A b x)) = T (A (T a) (A (T b) x)) := by rw [hMove, hUndo]
      _ = A a (A (T b) x) := hUndo a _
      _ = A a (A b (T x)) := by rw [hMove]
  have hcomm : (LinearMap.mul ℂ (Module.End ℂ P) T).comp (commutator A) =
      ((LinearMap.mul ℂ (Module.End ℂ P)).flip T).comp (commutator A) := by
    apply wedge_ext
    intro a b
    apply LinearMap.ext
    intro x
    change T (commutator A (wedge a b) x) = commutator A (wedge a b) (T x)
    simp only [commutator_wedge, LinearMap.sub_apply, Module.End.mul_apply, map_sub, hprod]
  obtain ⟨c, hc⟩ := scalar_of_commutes_W hs hn hd T (by
    intro u x
    obtain ⟨v, rfl⟩ := mixedOperator_surjective hs w₁ u
    have h := LinearMap.congr_fun (LinearMap.congr_fun hcomm v) x
    change T (commutator A v x) = commutator A v (T x) at h
    rw [show commutator A = _ from hfact] at h
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, neg_inj] using h)
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℂ P)
  have hxy : ∃ y, s x y ≠ 0 := by
    by_contra! h
    exact hx (hn.1 x h)
  obtain ⟨y, hxy⟩ := hxy
  have hcc : c * c = 1 := by
    apply mul_right_cancel₀ hxy
    simpa [hc, map_smul, smul_eq_mul, mul_assoc] using hIsom x y
  have hB : B₂ = c • B₁ := by
    apply wedge_ext
    intro a b
    rw [← hAct, hc, LinearMap.smul_apply, Module.End.one_apply, map_smul,
      LinearMap.smul_apply, hA, LinearMap.smul_apply]
  rcases mul_eq_zero.mp (show (c - 1) * (c + 1) = 0 by linear_combination hcc) with h | h
  · left
    simpa [sub_eq_zero.mp h] using hB
  · right
    simpa [eq_neg_of_add_eq_zero_left h] using hB

end Pairing

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
