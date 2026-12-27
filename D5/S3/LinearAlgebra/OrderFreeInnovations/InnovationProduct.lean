/- GID: D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The innovations of a list of vectors multiply to its normalized Gram determinant. -/

/-
admission_basis: escape-witness
isResidual_iff_eq_residual: content.  escape_witness: the restriction of the form to a
  finite-dimensional subspace is nondegenerate, so the functional of `x` is represented in it.
innovation_values: content.  escape_witness: the two cross terms of `B (u + r) (u + r)` vanish.
innovation_exchange: content.  escape_witness: `1 - B(p,r)²/(B(p,p) B(r,r))` is symmetric in the
  orthogonal vector `p` and the residual `r`.
prod_innovations: content.  escape_witness: clearing the first column of the Gram matrix of the
  residuals leaves the Gram matrix of the residuals against the next subspace.
innovations_mem_Icc: content.  escape_witness: `B(x,x)` is the sum of the values of the form at the
  projection and at the residual.
Consumers: the clock modules of this directory.
Direct frozen dependencies: none.
-/

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Innovations of a list of vectors and their product

Let `B` be a symmetric bilinear form on a vector space `V` over a field `K` with `B x x ≠ 0` for
`x ≠ 0`.  Write `q x = B x x`.  A vector `x` has a unique component `res_U x` orthogonal to a
finite-dimensional subspace `U`, and its innovation against `U` is `t(x | U) = q (res_U x) / q x`.
A list `x₁, …, xₙ` with a seed `o` has the subspaces `W₀ = K o`, `Wᵢ = Wᵢ₋₁ + K xᵢ` and the
innovations `tᵢ = t(xᵢ | Wᵢ₋₁)`.

Their product is the Gram determinant of `o, x₁, …, xₙ` divided by `q(o) ∏ q(xᵢ)`, for every list.
All innovations are nonzero exactly for linearly independent `o, x₁, …, xₙ`.  Enlarging `U` by a
vector `p` orthogonal to `U` multiplies `t(x | U)` by `t(p | U + K x)`.

`B` need not be positive.  Over an ordered field with `q x > 0` for `x ≠ 0` the innovations lie in
`[0, 1]`.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct

open Submodule Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `r` is the residual of `x` against `U`: `x = u + r` with `u ∈ U` and `r ⟂ U`. -/
def IsResidual (B : LinearMap.BilinForm K V) (U : Submodule K V) (x r : V) : Prop :=
  x - r ∈ U ∧ ∀ u ∈ U, B u r = 0

open Classical in
/-- The residual `res_U x`, the component of `x` orthogonal to `U`
(the value `0` if there is none; see `isResidual_iff_eq_residual`). -/
noncomputable def residual (B : LinearMap.BilinForm K V) (U : Submodule K V) (x : V) : V :=
  if h : ∃ r, IsResidual B U x r then h.choose else 0

/-- The innovation `t(x | U) = q(res_U x) / q(x)`, with `q x = B x x`. -/
noncomputable def innovation (B : LinearMap.BilinForm K V) (U : Submodule K V) (x : V) : K :=
  B (residual B U x) (residual B U x) / B x x

/-- The list `t₁, …, tₙ` of a list `x₁, …, xₙ` that starts from the subspace `U`:
`t₁ = t(x₁ | U)`, and the rest starts from `U + K x₁`. -/
noncomputable def innovations (B : LinearMap.BilinForm K V) : Submodule K V → List V → List K
  | _, [] => []
  | U, x :: L => innovation B U x :: innovations B (U ⊔ span K {x}) L

/-- `L` is admissible: `o, x₁, …, xₙ` are linearly independent. -/
def Admissible (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (o : V)
    (L : List V) : Prop :=
  LinearIndependent K (o :: L).get

/-- `D(L) = det Gram(o, x₁, …, xₙ) / (q(o) ∏ q(xᵢ))`. -/
noncomputable def gramRatio (B : LinearMap.BilinForm K V) (o : V) (L : List V) : K :=
  (Matrix.of fun i j : Fin (o :: L).length => B ((o :: L).get i) ((o :: L).get j)).det /
    (B o o * (L.map fun x => B x x).prod)

variable {B : LinearMap.BilinForm K V}

private lemma self_eq_zero (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {x : V} (h : B x x = 0) : x = 0 := by
  by_contra hx
  exact hB x hx h

private lemma IsResidual.unique (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {U : Submodule K V} {x r r' : V}
    (h : IsResidual B U x r) (h' : IsResidual B U x r') : r = r' := by
  have hm : r - r' ∈ U := by
    have := U.sub_mem h'.1 h.1
    simpa using this
  have : B (r - r') (r - r') = 0 := by
    rw [map_sub (B (r - r')), h.2 _ hm, h'.2 _ hm, sub_zero]
  exact sub_eq_zero.1 (self_eq_zero hB this)

private lemma exists_isResidual (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    (U : Submodule K V) [FiniteDimensional K U] (x : V) : ∃ r, IsResidual B U x r := by
  let C : LinearMap.BilinForm K U := B.restrict U
  have hC : C.Nondegenerate := by
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩ <;>
    · have := hu u
      exact Subtype.ext (self_eq_zero hB this)
  obtain ⟨u, hu⟩ := (LinearMap.BilinForm.toDual C hC).surjective ((B x).domRestrict U)
  refine ⟨x - u, by simp, fun v hv => ?_⟩
  have h1 := LinearMap.congr_fun hu ⟨v, hv⟩
  have h2 : B u v = B x v := by
    simpa [C, LinearMap.BilinForm.toDual_def] using h1
  rw [map_sub, hs.eq v x, hs.eq v u, h2]
  simp

private lemma isResidual_residual (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    (U : Submodule K V) [FiniteDimensional K U] (x : V) : IsResidual B U x (residual B U x) := by
  have h := exists_isResidual hs hB U x
  rw [residual, dite_eq_left h]
  exact h.choose_spec

private lemma IsResidual.eq_residual (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    {U : Submodule K V} {x r : V} (h : IsResidual B U x r) : residual B U x = r := by
  have h' : ∃ r, IsResidual B U x r := ⟨r, h⟩
  rw [residual, dite_eq_left h']
  exact h'.choose_spec.unique hB h

/-- **Orthogonal decomposition.** For a finite-dimensional `U` every `x` has exactly one component
orthogonal to `U`, and `residual B U x` is this component. -/
theorem isResidual_iff_eq_residual (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    (U : Submodule K V) [FiniteDimensional K U] (x r : V) :
    IsResidual B U x r ↔ r = residual B U x :=
  ⟨fun h => (h.eq_residual hB).symm, fun h => h ▸ isResidual_residual hs hB U x⟩

section residuals
variable (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
  {U U' : Submodule K V} [FiniteDimensional K U] [FiniteDimensional K U']
include hs hB

private lemma residual_eq_zero {x : V} : residual B U x = 0 ↔ x ∈ U := by
  constructor
  · intro h
    have := (isResidual_residual hs hB U x).1
    rwa [h, sub_zero] at this
  · intro h
    exact IsResidual.eq_residual hB ⟨by simpa using h, fun u _ => by simp⟩

omit hs [FiniteDimensional K U] in
private lemma residual_of_orth {x : V} (h : ∀ u ∈ U, B u x = 0) : residual B U x = x :=
  IsResidual.eq_residual hB ⟨by simp, h⟩

private lemma innovation_eq_zero {x : V} : innovation B U x = 0 ↔ x ∈ U := by
  rw [innovation, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact (residual_eq_zero hs hB).1 (self_eq_zero hB h)
    · rw [self_eq_zero hB h]; exact U.zero_mem
  · intro h
    left
    rw [(residual_eq_zero hs hB).2 h]
    simp

private lemma innovation_ne_zero {x : V} : innovation B U x ≠ 0 ↔ x ∉ U :=
  (innovation_eq_zero hs hB).not

omit hs [FiniteDimensional K U] in
private lemma innovation_of_orth {x : V} (hx : x ≠ 0) (h : ∀ u ∈ U, B u x = 0) :
    innovation B U x = 1 := by
  rw [innovation, residual_of_orth hB h, div_self (hB x hx)]

/-- Residuals against nested subspaces compose. -/
private lemma residual_residual (h : U ≤ U') (x : V) :
    residual B U' (residual B U x) = residual B U' x := by
  have h1 := isResidual_residual hs hB U x
  have h2 := isResidual_residual hs hB U' x
  refine IsResidual.eq_residual hB ⟨?_, h2.2⟩
  have := U'.sub_mem h2.1 (h h1.1)
  convert this using 1
  abel

/-- The innovation against a larger subspace factors through the residual. -/
private lemma innovation_mul (h : U ≤ U') (x : V) :
    innovation B U' x = innovation B U x * innovation B U' (residual B U x) := by
  rw [innovation, innovation, innovation, residual_residual hs hB h]
  by_cases h0 : B (residual B U x) (residual B U x) = 0
  · have h1 : residual B U x = 0 := self_eq_zero hB h0
    rw [← residual_residual hs hB h, h1]
    have : residual B U' (0 : V) = 0 := (residual_eq_zero hs hB).2 U'.zero_mem
    simp [this]
  · field_simp

private lemma sup_residual (x : V) : U ⊔ span K {residual B U x} = U ⊔ span K {x} := by
  have h := (isResidual_residual hs hB U x).1
  apply le_antisymm
  · refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_)
    have := (U ⊔ span K {x}).sub_mem (mem_sup_right (mem_span_singleton_self x))
      (mem_sup_left h)
    simpa using this
  · refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_)
    have := (U ⊔ span K {residual B U x}).add_mem
      (mem_sup_right (mem_span_singleton_self (residual B U x))) (mem_sup_left h)
    simpa using this

omit hs [FiniteDimensional K U] in
/-- The residual against `U + K r` for `r ⟂ U`. -/
private lemma residual_sup {p r : V} (hr : r ≠ 0) (hpU : ∀ u ∈ U, B u p = 0)
    (hrU : ∀ u ∈ U, B u r = 0) :
    residual B (U ⊔ span K {r}) p = p - (B r p / B r r) • r := by
  refine IsResidual.eq_residual hB ⟨?_, ?_⟩
  · simpa using mem_sup_right (smul_mem _ _ (mem_span_singleton_self r))
  · intro v hv
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.1 hv
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
    have := (hB r hr)
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hpU u hu,
      hrU u hu, smul_eq_mul]
    field_simp
    ring

omit [FiniteDimensional K U] in
/-- The innovation of `p` against `U + K r` for orthogonal `p` and `r`. -/
private lemma innovation_sup {p r : V} (hr : r ≠ 0) (hp0 : p ≠ 0) (hpU : ∀ u ∈ U, B u p = 0)
    (hrU : ∀ u ∈ U, B u r = 0) :
    innovation B (U ⊔ span K {r}) p = 1 - B p r ^ 2 / (B p p * B r r) := by
  have h1 := (hB r hr)
  have h2 := (hB p hp0)
  rw [innovation, residual_sup hB hr hpU hrU]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hs.eq r p]
  field_simp
  ring

omit [FiniteDimensional K U] in
private lemma innovation_symm {p r : V} (hr : r ≠ 0) (hp0 : p ≠ 0) (hpU : ∀ u ∈ U, B u p = 0)
    (hrU : ∀ u ∈ U, B u r = 0) :
    innovation B (U ⊔ span K {r}) p = innovation B (U ⊔ span K {p}) r := by
  rw [innovation_sup hs hB hr hp0 hpU hrU, innovation_sup hs hB hp0 hr hrU hpU, hs.eq r p,
    mul_comm (B r r)]

end residuals

/-- **Values of an innovation.** Let `U` be finite-dimensional. The innovation of `x` against `U`
vanishes exactly for `x ∈ U`, it equals `1` for a nonzero `x` exactly when `x` is orthogonal to
`U`, and for `u ∈ U` and `r ⟂ U` it is `q(r) / (q(u) + q(r))` at `u + r`. -/
theorem innovation_values (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (U : Submodule K V)
    [FiniteDimensional K U] :
    (∀ x, innovation B U x = 0 ↔ x ∈ U) ∧
      (∀ x, x ≠ 0 → (innovation B U x = 1 ↔ ∀ u ∈ U, B u x = 0)) ∧
      ∀ u ∈ U, ∀ r, (∀ v ∈ U, B v r = 0) →
        innovation B U (u + r) = B r r / (B u u + B r r) := by
  have h3 : ∀ u ∈ U, ∀ r, (∀ v ∈ U, B v r = 0) →
      innovation B U (u + r) = B r r / (B u u + B r r) := by
    intro u hu r hr
    have h1 : residual B U (u + r) = r := IsResidual.eq_residual hB ⟨by simpa using hu, hr⟩
    have h2 := hr u hu
    have h3 : B r u = 0 := by rw [hs.eq, h2]
    rw [innovation, h1]
    simp [h2, h3]
  refine ⟨fun x => innovation_eq_zero hs hB,
    fun x hx => ⟨fun h => ?_, innovation_of_orth hB hx⟩, h3⟩
  obtain ⟨h1, h2⟩ := isResidual_residual hs hB U x
  have h4 := h3 _ h1 _ h2
  have h5 : B (residual B U x) (residual B U x) ≠ 0 := by
    intro h0
    rw [innovation, h0, zero_div] at h
    exact zero_ne_one h
  rw [sub_add_cancel, h] at h4
  have h6 : B (x - residual B U x) (x - residual B U x) + B (residual B U x) (residual B U x) =
      B (residual B U x) (residual B U x) := by
    by_cases h7 : B (x - residual B U x) (x - residual B U x) +
        B (residual B U x) (residual B U x) = 0
    · rw [h7, div_zero] at h4
      exact absurd h4 one_ne_zero
    · exact (div_eq_one_iff_eq h7).1 h4.symm |>.symm
  have h8 := sub_eq_zero.1 (self_eq_zero hB (add_eq_right.1 h6))
  rwa [← h8] at h2

/-- **Exchange identity.** Let `p ≠ 0` be orthogonal to the finite-dimensional subspace `U`. For
every `x`, `t(x | U + K p) = t(x | U) t(p | U + K x)`. For `x ⟂ U`, `x ≠ 0`, this is the symmetry
`t(x | U + K p) = t(p | U + K x)`. -/
theorem innovation_exchange (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (U : Submodule K V)
    [FiniteDimensional K U] {p : V} (hp : p ≠ 0) (hpU : ∀ u ∈ U, B u p = 0) (x : V) :
    innovation B (U ⊔ span K {p}) x = innovation B U x * innovation B (U ⊔ span K {x}) p := by
  by_cases hx : x ∈ U
  · rw [(innovation_eq_zero hs hB).2 hx, (innovation_eq_zero hs hB).2 (mem_sup_left hx), zero_mul]
  have hr : residual B U x ≠ 0 := (residual_eq_zero hs hB).not.2 hx
  rw [innovation_mul hs hB (le_sup_left : U ≤ U ⊔ span K {p}) x,
    innovation_symm hs hB hp hr (isResidual_residual hs hB U x).2 hpU, sup_residual hs hB]

section lists
variable (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)

/-- The Gram determinant of the residuals against `U`. -/
private noncomputable def gramRes (B : LinearMap.BilinForm K V) (U : Submodule K V)
    (L : List V) : K :=
  (Matrix.of fun i j : Fin L.length => B (residual B U (L.get i)) (residual B U (L.get j))).det

include hs hB

private lemma gramRes_cons (U : Submodule K V) [FiniteDimensional K U] (x : V) (L : List V) :
    gramRes B U (x :: L) =
      B (residual B U x) (residual B U x) * gramRes B (U ⊔ span K {x}) L := by
  by_cases h0 : residual B U x = 0
  · rw [h0, map_zero, zero_mul, gramRes]
    exact Matrix.det_eq_zero_of_row_eq_zero (⟨0, by simp⟩ : Fin (x :: L).length)
      fun j => by simp [h0]
  have hq := (hB _ h0)
  set r0 := residual B U x with hr0
  let M : Matrix (Fin (L.length + 1)) (Fin (L.length + 1)) K :=
    Matrix.of fun i j => B (residual B U ((x :: L).get i)) (residual B U ((x :: L).get j))
  let c : Fin (L.length + 1) → K :=
    fun i => if i = 0 then 0 else M i 0 / M 0 0
  let N : Matrix (Fin (L.length + 1)) (Fin (L.length + 1)) K :=
    Matrix.of fun i j => M i j - c i * M 0 j
  have hM : gramRes B U (x :: L) = M.det := rfl
  have h00 : M 0 0 ≠ 0 := hq
  have hMN : M.det = N.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) fun i j => ?_
    simp [N, c]
  rw [hM, hMN, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h1 : ∀ i : Fin L.length, N i.succ 0 = 0 := fun i => by
    simp only [N, Matrix.of_apply, c, Fin.succ_ne_zero, ite_false]
    field_simp
    ring
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have h2 : N 0 0 = B r0 r0 := by simp [N, c, M, hr0]
  rw [h2]
  simp only [Fin.val_zero, pow_zero, one_mul]
  congr 1
  rw [gramRes]
  congr 1
  ext i j
  have key : ∀ y : V, residual B (U ⊔ span K {x}) y =
      residual B U y - (B r0 (residual B U y) / B r0 r0) • r0 := fun y => by
    rw [← residual_residual hs hB (U := U) le_sup_left, ← sup_residual hs hB,
      residual_sup hB h0 (isResidual_residual hs hB U y).2 (isResidual_residual hs hB U x).2]
  simp only [Matrix.submatrix_apply, N, Matrix.of_apply, c, Fin.succAbove_zero, Fin.succ_ne_zero,
    ite_false, M, List.get_cons_zero, key]
  have get_s : ∀ i : Fin L.length, (x :: L).get i.succ = L.get i := fun _ => rfl
  simp only [get_s, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    ← hr0,
    hs.eq r0 (residual B U (L.get i))]
  field_simp
  ring

private lemma gramRes_eq (U : Submodule K V) [FiniteDimensional K U] (L : List V) :
    gramRes B U L = (innovations B U L).prod * (L.map fun x => B x x).prod := by
  induction L generalizing U with
  | nil => simp [gramRes, innovations]
  | cons x L ih =>
    rw [gramRes_cons hs hB, ih]
    have : B (residual B U x) (residual B U x) = innovation B U x * B x x := by
      rw [innovation]
      by_cases hx : x = 0
      · subst hx
        simp [(residual_eq_zero hs hB (U := U)).2 U.zero_mem]
      · field_simp [(hB x hx)]
    simp only [innovations, List.prod_cons, List.map_cons, this]
    ring

private lemma det_gram_eq {o : V} (ho : o ≠ 0) (L : List V) :
    (Matrix.of fun i j : Fin (o :: L).length => B ((o :: L).get i) ((o :: L).get j)).det =
      (innovations B (span K {o}) L).prod * (B o o * (L.map fun x => B x x).prod) := by
  have h : ∀ x : V, residual B ⊥ x = x := fun x =>
    residual_of_orth hB fun u hu => by simp [(mem_bot K).1 hu]
  have h1 := gramRes_eq hs hB ⊥ (o :: L)
  simp only [gramRes, h, innovations, bot_sup_eq, List.prod_cons, List.map_cons] at h1
  rw [h1, innovation_of_orth hB ho fun u hu => by simp [(mem_bot K).1 hu]]
  ring

omit hs in
private lemma linearIndependent_iff_det {n : ℕ} (v : Fin n → V) :
    LinearIndependent K v ↔ (Matrix.of fun i j => B (v i) (v j)).det ≠ 0 := by
  have key : ∀ g : Fin n → K, (Matrix.of fun i j => B (v i) (v j)).mulVec g = 0 ↔
      ∑ i, g i • v i = 0 := fun g => by
    have h1 : ∀ i, (Matrix.of fun i j => B (v i) (v j)).mulVec g i =
        B (v i) (∑ j, g j • v j) := fun i => by
      simp [Matrix.mulVec, dotProduct, mul_comm]
    constructor
    · intro h
      refine self_eq_zero hB ?_
      have h2 : ∀ w, B (∑ i, g i • v i) w = ∑ i, g i * B (v i) w := fun w => by
        simp [map_sum, LinearMap.sum_apply]
      rw [h2]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← h1, h]
      simp
    · intro h
      ext i
      rw [h1, h]
      simp
  rw [Fintype.linearIndependent_iff, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro h ⟨g, hg, h0⟩
    exact hg (funext (h g ((key g).1 h0)))
  · intro h g hg
    by_contra hne
    exact h ⟨g, fun h0 => hne fun i => by simp [h0], (key g).2 hg⟩

private lemma innovations_ne_zero_imp (U : Submodule K V) [FiniteDimensional K U] (L : List V)
    (h : ∀ t ∈ innovations B U L, t ≠ 0) : ∀ x ∈ L, x ≠ 0 := by
  induction L generalizing U with
  | nil => simp
  | cons x L ih =>
    simp only [innovations, List.mem_cons, forall_eq_or_imp] at h ⊢
    refine ⟨?_, ih _ h.2⟩
    rintro rfl
    exact (innovation_ne_zero hs hB).1 h.1 U.zero_mem

omit hs in
private lemma prod_self_ne_zero (L : List V) :
    (L.map fun x => B x x).prod ≠ 0 ↔ ∀ x ∈ L, x ≠ 0 := by
  simp only [ne_eq, List.prod_eq_zero_iff, List.mem_map, not_exists, not_and]
  exact ⟨fun h x hx h0 => h x hx (by simp [h0]), fun h x hx h0 => h x hx (self_eq_zero hB h0)⟩

/-- Admissible lists are the lists with nonzero innovations. -/
private lemma admissible_iff {o : V} (ho : o ≠ 0) (L : List V) :
    Admissible K o L ↔ ∀ t ∈ innovations B (span K {o}) L, t ≠ 0 := by
  rw [Admissible, linearIndependent_iff_det hB, det_gram_eq hs hB ho, mul_ne_zero_iff,
    mul_ne_zero_iff, prod_self_ne_zero hB]
  have : (innovations B (span K {o}) L).prod ≠ 0 ↔
      ∀ t ∈ innovations B (span K {o}) L, t ≠ 0 := by
    rw [ne_eq, List.prod_eq_zero_iff]
    exact ⟨fun h t ht h0 => h (h0 ▸ ht), fun h h0 => h 0 h0 rfl⟩
  rw [this]
  exact ⟨fun h => h.1, fun h => ⟨h, (hB o ho), innovations_ne_zero_imp hs hB _ L h⟩⟩

end lists

/-- **Product formula.** Let `o ≠ 0`. For every list `L = (x₁, …, xₙ)` the product of the
innovations is `D(L) = det Gram(o, x₁, …, xₙ) / (q(o) ∏ q(xᵢ))`. The vectors `o, x₁, …, xₙ` are
linearly independent exactly if every innovation is nonzero, and exactly if `D(L) ≠ 0`. -/
theorem prod_innovations (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {o : V} (ho : o ≠ 0)
    (L : List V) :
    (innovations B (span K {o}) L).prod = gramRatio B o L ∧
      (Admissible K o L ↔ ∀ t ∈ innovations B (span K {o}) L, t ≠ 0) ∧
      (Admissible K o L ↔ gramRatio B o L ≠ 0) := by
  have h2 : (innovations B (span K {o}) L).prod = gramRatio B o L := by
    rw [gramRatio, det_gram_eq hs hB ho]
    by_cases hL : ∀ x ∈ L, x ≠ 0
    · rw [mul_div_cancel_right₀]
      exact mul_ne_zero (hB o ho) ((prod_self_ne_zero hB L).2 hL)
    · have h3 : (innovations B (span K {o}) L).prod = 0 := by
        by_contra h
        refine hL (innovations_ne_zero_imp hs hB (span K {o}) L fun t ht h0 => h ?_)
        exact List.prod_eq_zero_iff.2 (h0 ▸ ht)
      rw [h3, zero_mul, zero_div]
  refine ⟨h2, admissible_iff hs hB ho L, ?_⟩
  rw [← h2, admissible_iff hs hB ho, ne_eq, List.prod_eq_zero_iff]
  exact ⟨fun h h0 => h 0 h0 rfl, fun h t ht h0 => h (h0 ▸ ht)⟩

section ordered
variable [LinearOrder K]

private lemma self_nonneg (hp : ∀ x, x ≠ 0 → 0 < B x x) (x : V) : 0 ≤ B x x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hp x hx).le

variable [IsStrictOrderedRing K]

private lemma innovation_mem_Icc (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (U : Submodule K V) [FiniteDimensional K U] (x : V) : innovation B U x ∈ Set.Icc (0 : K) 1 := by
  refine ⟨div_nonneg (self_nonneg hp _) (self_nonneg hp _),
    div_le_one_of_le₀ ?_ (self_nonneg hp _)⟩
  obtain ⟨h1, h2⟩ := isResidual_residual hs (fun x hx => (hp x hx).ne') U x
  have h3 := h2 _ h1
  have h4 : B (residual B U x) (x - residual B U x) = 0 := by rw [hs.eq, h3]
  have h5 : B x x = B (x - residual B U x) (x - residual B U x) +
      B (residual B U x) (residual B U x) := by
    conv_lhs => rw [← sub_add_cancel x (residual B U x)]
    simp only [map_add, LinearMap.add_apply, h3, h4]
    ring
  rw [h5]
  exact le_add_of_nonneg_left (self_nonneg hp _)

/-- **Positive definite forms.** Over an ordered field with `q(x) > 0` for `x ≠ 0`, every
innovation of every list lies in `[0, 1]`, and `D(L) > 0` exactly if `o, x₁, …, xₙ` are linearly
independent. -/
theorem innovations_mem_Icc (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) {o : V} (ho : o ≠ 0)
    (L : List V) :
    (∀ t ∈ innovations B (span K {o}) L, t ∈ Set.Icc (0 : K) 1) ∧
      (0 < gramRatio B o L ↔ Admissible K o L) := by
  have key : ∀ (L : List V) (U : Submodule K V) [FiniteDimensional K U],
      ∀ t ∈ innovations B U L, t ∈ Set.Icc (0 : K) 1 := by
    intro L
    induction L with
    | nil => simp [innovations]
    | cons x L ih =>
      intro U _
      simp only [innovations, List.mem_cons, forall_eq_or_imp]
      exact ⟨innovation_mem_Icc hs hp U x, ih _⟩
  obtain ⟨h1, h2, h3⟩ := prod_innovations hs (fun x hx => (hp x hx).ne') ho L
  refine ⟨key L _, fun h => h3.2 h.ne', fun h => ?_⟩
  rw [← h1]
  exact List.prod_pos fun t ht => lt_of_le_of_ne (key L _ t ht).1 (h2.1 h t ht).symm

end ordered

end D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
