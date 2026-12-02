/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph
   mirror-E: none(waiver:algebraically-proved)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Basis.SMul]
   utility: none
   digest: Row-scaled weighted paired digraph products and their permutation corners. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Row-scaled weighted paired digraph products

Each vertex unit scales both of its constant products. The units on a
permutation corner satisfy the power equations for the transported row scales
and the edge equations for the transported weights.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph

open scoped BigOperators Matrix
open Function DiagonalRingMonomial
open PairedDigraphEvolutionAlgebra (GraphAut Support pairedPerm paired_of_support)
open PairedDigraphRingPoints (Aut Coordinates GraphMatrix naturalBasis diagonal diagonal_apply
  diagonal_basis diagonal_mixed rowPerm toLin_natural)
open WeightedPairedDigraphRingPoints (UnitWeights)

variable {R V : Type*} [CommRing R] {E : V → V → Prop}
variable {w : V → V → R} {d : V → Rˣ} {m : ℕ}

private def tagged {A : Type*} (f : V → A) : V ⊕ V → A :=
  Sum.elim f f

variable [Fintype V]

/-- Both constant products at a vertex are scaled by its row unit. -/
def productBasis (w : V → V → R) (d : V → Rˣ) : Module.Basis (V ⊕ V) R (Coordinates R V) :=
  (WeightedPairedDigraphEvolutionAlgebra.productBasis w).unitsSMul (tagged d)

/-- The scaled weighted diagonal multiplication. -/
def product (w : V → V → R) (d : V → Rˣ) (m : ℕ) :
    MultilinearMap R (fun _ : Fin m => Coordinates R V) (Coordinates R V) :=
  diagonal naturalBasis (productBasis w d) m

theorem product_constant (hm : 0 < m) (i : V ⊕ V) :
    product w d m (fun _ => naturalBasis i) = productBasis w d i :=
  diagonal_basis hm _ _ i

private theorem product_mixed (t : Fin m → V ⊕ V) (ht : ∃ k l, t k ≠ t l) :
    product w d m (naturalBasis ∘ t) = 0 := by
  unfold product
  exact diagonal_mixed _ _ t ht

private theorem coeff (i j : V ⊕ V) :
    productBasis w d i j =
      (↑(tagged d i) : R) * WeightedPairedDigraphEvolutionAlgebra.productBasis w i j := by
  rw [productBasis, Module.Basis.unitsSMul_apply]
  rfl

open WeightedPairedDigraphEvolutionAlgebra (coeff_ee coeff_ef coeff_fe coeff_ff)

private theorem coeff_map {T : Type*} [CommRing T] (φ : R →+* T) (i j : V ⊕ V) :
    φ (productBasis w d i j) =
      productBasis (fun v u => φ (w v u)) (fun v => Units.map φ (d v)) i j := by
  have htag : φ (tagged d i).val = (tagged (fun v => Units.map φ (d v)) i : Tˣ).val := by
    cases i <;> rfl
  simp only [coeff, map_mul, htag, WeightedPairedDigraphRingPoints.coeff_map]

/-- Entrywise ring maps transport the actual scaled product. -/
theorem product_map {T : Type*} [CommRing T] (φ : R →+* T)
    (x : Fin m → Coordinates R V) (j : V ⊕ V) :
    φ (product w d m x j) =
      product (fun v u => φ (w v u)) (fun v => Units.map φ (d v)) m
        (fun k i => φ (x k i)) j := by
  simp only [product, diagonal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    naturalBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply, map_sum, map_mul,
    map_prod, coeff_map]

/-- A graph permutation and its source phases for the scaled product. -/
structure Parameters (E : V → V → Prop) (w : V → V → R) (d : V → Rˣ) (m : ℕ) where
  perm : GraphAut E
  phase : V → Rˣ
  phase_pow : ∀ v, phase v ^ (m - 1) = d v / d (perm.val v)
  weight_mul_phase : ∀ v u,
    w v u * (phase u : R) = (phase v : R) * w (perm.val v) (perm.val u)

private theorem coeff_support [Nontrivial R] (hE : ∀ v, ¬ E v v)
    (hw : UnitWeights E w) (i j : V ⊕ V) :
    productBasis w d i j ≠ 0 ↔ Support E i j := by
  classical
  rw [coeff]
  refine ((not_congr (tagged d i).isUnit.mul_right_eq_zero)).trans ?_
  obtain ⟨hunit, hzero⟩ := WeightedPairedDigraphRingPoints.coeff_cases hE hw i j
  exact ⟨fun h => not_imp_comm.mp hzero h, fun h => (hunit h).ne_zero⟩

private theorem classify_coefficients [Nontrivial R] (hm : 2 ≤ m)
    (hE : ∀ v, ¬ E v v) (hw : UnitWeights E w)
    (p : Equiv.Perm (V ⊕ V)) (a : V ⊕ V → Rˣ)
    (heq : ∀ i j, (a j : R) * productBasis w d i j =
      (a i : R) ^ m * productBasis w d (p i) (p j)) :
    ∃ t : Parameters E w d m, p = pairedPerm t.perm.val ∧ a = tagged t.phase := by
  classical
  have hSupport (i j : V ⊕ V) : Support E (p i) (p j) ↔ Support E i j := by
    rw [← coeff_support (d := d) hE hw, ← coeff_support (d := d) hE hw]
    exact not_congr (calc
      productBasis w d (p i) (p j) = 0 ↔
          (a i : R) ^ m * productBasis w d (p i) (p j) = 0 :=
        ((a i).isUnit.pow m).mul_right_eq_zero.symm
      _ ↔ (a j : R) * productBasis w d i j = 0 := by rw [heq i j]
      _ ↔ productBasis w d i j = 0 := (a j).isUnit.mul_right_eq_zero)
  obtain ⟨σ, rfl⟩ := paired_of_support E p hSupport hE
  have hself (v : V) :
      (a (.inl v) : R) * d v = (a (.inl v) : R) ^ m * d (σ.val v) := by
    simpa [coeff, pairedPerm, tagged, (hw v v).2 (hE v),
      (hw (σ.val v) (σ.val v)).2 (hE (σ.val v))] using heq (.inl v) (.inl v)
  have hpair (v : V) : a (.inr v) = a (.inl v) := by
    apply Units.ext
    apply (d v).isUnit.mul_right_cancel
    rw [hself]
    simpa [coeff, pairedPerm, tagged] using heq (.inl v) (.inr v)
  have hroot (v : V) : a (.inl v) ^ (m - 1) = d v / d (σ.val v) := by
    symm
    apply div_eq_iff_eq_mul.mpr
    apply Units.ext
    apply (a (.inl v)).isUnit.mul_right_cancel
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    calc
      _ = (a (.inl v) : R) * d v := mul_comm _ _
      _ = (a (.inl v) : R) ^ m * d (σ.val v) := hself v
      _ = _ := by
        conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
        ac_rfl
  have hweight (v u : V) :
      w v u * (a (.inl u) : R) = (a (.inl v) : R) * w (σ.val v) (σ.val u) := by
    by_cases huv : u = v
    · subst u
      rw [(hw _ _).2 (hE v), (hw _ _).2 (hE (σ.val v)), zero_mul, mul_zero]
    · have h := heq (.inl v) (.inl u)
      simp only [coeff, pairedPerm, Equiv.sumCongr_apply, Sum.map_inl, tagged,
        Sum.elim_inl, coeff_ee, ite_eq_right huv, ite_eq_right (σ.val.injective.ne huv),
        zero_add] at h
      simp only [← mul_assoc, ← hself v] at h
      apply (d v).isUnit.mul_right_cancel
      calc
        _ = ((a (.inl u) : R) * d v) * w v u := by ac_rfl
        _ = ((a (.inl v) : R) * d v) * w (σ.val v) (σ.val u) := h
        _ = _ := by ac_rfl
  refine ⟨⟨σ, fun v => a (.inl v), hroot, hweight⟩, rfl, funext fun i => ?_⟩
  cases i with
  | inl v => rfl
  | inr v => exact hpair v

omit [Fintype V] in
private theorem phase_arity (hm : 0 < m) (t : Parameters E w d m) (i : V ⊕ V) :
    (↑(tagged t.phase i) : R) ^ m * (↑(tagged d (pairedPerm t.perm.val i)) : R) =
      (↑(tagged t.phase i) : R) * (↑(tagged d i) : R) := by
  have h (v : V) : (t.phase v : R) ^ m * d (t.perm.val v) = (t.phase v : R) * d v := by
    have he : (t.phase v : R) ^ (m - 1) * d (t.perm.val v) = d v := by
      exact congrArg Units.val (div_eq_iff_eq_mul.mp (t.phase_pow v).symm).symm
    have hp : (t.phase v : R) ^ m = (t.phase v : R) * (t.phase v : R) ^ (m - 1) := by
      exact (congrArg (fun n : ℕ => (t.phase v : R) ^ n) (show m = m - 1 + 1 by omega)).trans
        (pow_succ' _ _)
    rw [hp, mul_assoc, he]
  cases i <;> exact h _

private theorem action_coeff (hm : 0 < m) (t : Parameters E w d m) (i j : V ⊕ V) :
    (↑(tagged t.phase j) : R) * productBasis w d i j =
      (↑(tagged t.phase i) : R) ^ m * productBasis w d (pairedPerm t.perm.val i)
        (pairedPerm t.perm.val j) := by
  classical
  suffices he : (↑(tagged t.phase j) : R) *
      WeightedPairedDigraphEvolutionAlgebra.productBasis w i j =
      (↑(tagged t.phase i) : R) * WeightedPairedDigraphEvolutionAlgebra.productBasis w
        (pairedPerm t.perm.val i) (pairedPerm t.perm.val j) by
    simp only [coeff, ← mul_assoc, phase_arity hm t]
    calc
      _ = (↑(tagged d i) : R) * (_ * _) := by ac_rfl
      _ = (↑(tagged d i) : R) * (_ * _) := congrArg ((↑(tagged d i) : R) * ·) he
      _ = _ := by ac_rfl
  cases i with
  | inl v =>
    cases j with
    | inl u =>
      by_cases h : u = v
      · subst u
        simp only [tagged, Sum.elim_inl, pairedPerm, Equiv.sumCongr_apply, Sum.map_inl, coeff_ee,
          ite_true, mul_add, mul_one, add_right_inj]
        rw [mul_comm (t.phase v : R) (w v v)]
        exact t.weight_mul_phase v v
      · simpa [pairedPerm, tagged, h, t.perm.val.injective.ne h, mul_comm (w v u)] using
          t.weight_mul_phase v u
    | inr u =>
      by_cases h : u = v
      · subst u
        simp [pairedPerm, tagged]
      · simp [pairedPerm, h, t.perm.val.injective.ne h]
  | inr v =>
    cases j with
    | inl u =>
      by_cases h : u = v
      · subst u
        simp [pairedPerm, tagged]
      · simp [pairedPerm, h, t.perm.val.injective.ne h]
    | inr u => simp [pairedPerm]

/-- The paired permutation with the same source phase on both tags. -/
def actionLinear (t : Parameters E w d m) : Coordinates R V ≃ₗ[R] Coordinates R V :=
  (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (tagged t.phase i)).trans
    (LinearEquiv.funCongrLeft R R (pairedPerm t.perm.val).symm)

omit [Fintype V] in
theorem actionLinear_apply (t : Parameters E w d m) (x : Coordinates R V) (i : V ⊕ V) :
    actionLinear t x (pairedPerm t.perm.val i) = (↑(tagged t.phase i) : R) * x i := by
  change (↑(tagged t.phase ((pairedPerm t.perm.val).symm (pairedPerm t.perm.val i))) : R) *
    x ((pairedPerm t.perm.val).symm (pairedPerm t.perm.val i)) = _
  rw [Equiv.symm_apply_apply]

private theorem product_coord (x : Fin m → Coordinates R V) (j : V ⊕ V) :
    product w d m x j = ∑ i, (∏ k, x k i) * productBasis w d i j := by
  simp only [product, diagonal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    naturalBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply]

/-- Every set of scaled paired parameters acts by an actual automorphism.
The construction also works over the zero ring. -/
def actionAut (hm : 0 < m) (t : Parameters E w d m) : Aut (product w d m) :=
  ⟨actionLinear t, by
    intro x
    funext k
    obtain ⟨j, rfl⟩ := (pairedPerm t.perm.val).surjective k
    rw [actionLinear_apply, product_coord, product_coord, Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (pairedPerm t.perm.val)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, actionLinear_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_left_comm, action_coeff hm t]
    ac_rfl⟩

variable [DecidableEq V]

/-- Matrix of an actual product automorphism in tagged coordinates. -/
def automorphismMatrix (a : Aut (product w d m)) : GraphMatrix R V :=
  LinearMap.toMatrix' a.val.toLinearMap

private theorem automorphismMatrix_mulVec (a : Aut (product w d m)) (x : Coordinates R V) :
    automorphismMatrix a *ᵥ x = a.val x :=
  LinearMap.toMatrix'_mulVec _ _

private theorem matrix_inverse (a : Aut (product w d m)) :
    automorphismMatrix a * automorphismMatrix (w := w) (d := d) (m := m) a⁻¹ = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, automorphismMatrix_mulVec, automorphismMatrix_mulVec,
    Matrix.one_mulVec]
  exact a.val.apply_symm_apply x

private theorem matrix_preserves (a : Aut (product w d m)) :
    ∀ x, Matrix.toLin naturalBasis naturalBasis (automorphismMatrix a) (product w d m x) =
      product w d m (Matrix.toLin naturalBasis naturalBasis (automorphismMatrix a) ∘ x) := by
  intro x
  simpa only [toLin_natural, automorphismMatrix_mulVec, Function.comp_def] using a.property x

/-- The canonical partition of a scaled product automorphism into monomial corners. -/
theorem monomial (hm : 2 ≤ m) (a : Aut (product w d m)) :
    PermutationDecomposition (automorphismMatrix a)
      (automorphismMatrix (w := w) (d := d) (m := m) a⁻¹) :=
  product_preserving_monomial (naturalBasis (K := R) (V := V)) (productBasis w d) (product w d m)
    hm _ _ (matrix_inverse a) (product_constant (w := w) (d := d) (m := m) (by omega))
    (product_mixed (w := w) (d := d) (m := m)) (matrix_preserves a)

/-- On each nonzero permutation corner, the forward action has a graph
permutation and the same unit phase on both tags. The corner parameters
obey the scaled power and weighted edge equations. -/
theorem classify_corner (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v) (hw : UnitWeights E w)
    (a : Aut (product w d m)) (p : Equiv.Perm (V ⊕ V))
    (hp : permutationIdempotent (automorphismMatrix a)
      (automorphismMatrix (w := w) (d := d) (m := m) a⁻¹) p ≠ 0) :
    let h := monomial hm a
    let proj := cornerProjection h.partition p
    ∃ t : Parameters E (fun v u => proj (w v u)) (fun v => Units.map proj (d v)) m,
      p = rowPerm E t.perm ∧
      ∀ x i, proj (a.val x (pairedPerm t.perm.val i)) =
        (actionLinear t (proj ∘ x)) (pairedPerm t.perm.val i) := by
  classical
  let A := automorphismMatrix a
  let B := automorphismMatrix (w := w) (d := d) (m := m) a⁻¹
  let h := monomial hm a
  let proj := cornerProjection h.partition p
  let C := (h.partition.idem p).Corner
  let _ : Nontrivial C := nontrivial_of_ne 1 0 (fun he => hp (congrArg Subtype.val he))
  have hproj : proj (permutationIdempotent A B p) = 1 := by
    apply Subtype.ext
    rw [cornerProjection_val]
    exact (h.partition.idem p).eq
  have hu (i : V ⊕ V) : IsUnit (proj (A (p.symm i) i)) := by
    simpa only [Equiv.apply_symm_apply] using h.corner_unit p (p.symm i)
  let phase (i : V ⊕ V) : Cˣ := (hu i).unit
  have hphase (i : V ⊕ V) : (phase i : C) = proj (A (p.symm i) i) := (hu i).unit_spec
  have hmpos : 0 < m := by omega
  have hcoeff (i j : V ⊕ V) : proj (productBasis w d i j) =
      productBasis (fun v u => proj (w v u)) (fun v => Units.map proj (d v)) i j := by
    have htuple : (fun (_ : Fin m) k => proj (naturalBasis i k)) =
        fun _ => naturalBasis (K := C) i := by
      funext _ k
      simp only [naturalBasis, Pi.basisFun_apply, Pi.single_apply]
      split <;> simp
    have hmap := product_map (w := w) (d := d) proj
      (fun _ : Fin m => naturalBasis i) j
    rw [htuple, product_constant hmpos, product_constant hmpos] at hmap
    exact hmap
  have heq (i j : V ⊕ V) :
      (phase j : C) * productBasis (fun v u => proj (w v u)) (fun v => Units.map proj (d v)) i j =
        (phase i : C) ^ m * productBasis (fun v u => proj (w v u))
          (fun v => Units.map proj (d v)) (p.symm i) (p.symm j) := by
    have hc := projected_structure_coefficients (naturalBasis (K := R) (V := V))
      (productBasis w d) (product w d m) hm A B (matrix_inverse a)
      (product_constant (w := w) (d := d) (m := m) hmpos)
        (product_mixed (w := w) (d := d) (m := m)) (matrix_preserves a) p (p.symm j) i
    simp only [naturalBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
      Equiv.apply_symm_apply] at hc
    simpa only [map_mul, map_pow, hproj, one_mul, hcoeff, hphase] using congrArg proj hc
  obtain ⟨t, ht, htag⟩ := classify_coefficients hm hE (hw.map proj) p.symm phase heq
  refine ⟨t, congrArg Equiv.symm ht, fun x i => ?_⟩
  rw [actionLinear_apply, ← htag, hphase]
  change proj (a.val x (pairedPerm t.perm.val i)) = proj (A (p.symm i) i) * proj (x i)
  rw [← ht]
  have hv := h.action p x (p.symm i)
  rw [Equiv.apply_symm_apply] at hv
  have hv' := congrArg proj hv
  change proj (permutationIdempotent A B p * (automorphismMatrix a *ᵥ x) (p.symm i)) =
    proj ((permutationIdempotent A B p * A (p.symm i) i) * x i) at hv'
  simpa only [map_mul, hproj, one_mul, automorphismMatrix_mulVec] using hv'

end D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph
