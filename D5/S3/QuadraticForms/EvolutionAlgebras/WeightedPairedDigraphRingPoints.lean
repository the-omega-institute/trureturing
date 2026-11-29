/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Weighted paired graph automorphisms on permutation corners of commutative rings. -/

import Mathlib.RingTheory.AdjoinRoot
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra

/-!
# Weighted paired digraphs over commutative rings

The product uses two tagged copies of the vertex set. The monomial
decomposition indexes each corner by a permutation from rows to columns.
The graph automorphism acts in the forward direction, from input to output.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints

open scoped BigOperators Matrix
open Function DiagonalRingMonomial WeightedPairedDigraphEvolutionAlgebra
open PairedDigraphEvolutionAlgebra (GraphAut Support pairedPerm paired_of_support)
open PairedDigraphRingPoints (Aut Coordinates GraphMatrix naturalBasis diagonal_apply
  diagonal_basis diagonal_mixed rowPerm toLin_natural)

variable {S V : Type*} [CommRing S] [Fintype V] {m : ℕ}
variable {E : V → V → Prop} {w : V → V → S}

/-- Edge coefficients are units and all other weights are zero. -/
def UnitWeights (E : V → V → Prop) (w : V → V → S) : Prop :=
  ∀ v u, (E v u → IsUnit (w v u)) ∧ (¬ E v u → w v u = 0)

omit [Fintype V] in
theorem UnitWeights.map {T : Type*} [CommRing T] (hw : UnitWeights E w)
    (f : S →+* T) : UnitWeights E (fun v u => f (w v u)) :=
  fun v u => ⟨fun h => ((hw v u).1 h).map f, fun h => by simp [(hw v u).2 h]⟩

private theorem coeff_map {T : Type*} [CommRing T] (f : S →+* T) (i j : V ⊕ V) :
    f (productBasis w i j) = productBasis (fun v u => f (w v u)) i j := by
  classical
  cases i <;> cases j <;>
    simp only [coeff_ee, coeff_ef, coeff_fe, coeff_ff, map_add, apply_ite f, map_one, map_zero]

/-- Entrywise change of coefficients transports the actual weighted product. -/
theorem product_map {T : Type*} [CommRing T] (f : S →+* T) (x : Fin m → Coordinates S V)
    (j : V ⊕ V) :
    f (product w m x j) = product (fun v u => f (w v u)) m (fun k i => f (x k i)) j := by
  simp only [product, diagonal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    naturalBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply, map_sum, map_mul, map_prod, coeff_map]

private theorem coeff_cases (hE : ∀ v, ¬ E v v) (hw : UnitWeights E w) (i j : V ⊕ V) :
    (Support E i j → IsUnit (productBasis w i j)) ∧
      (¬ Support E i j → productBasis w i j = 0) := by
  classical
  cases i with
  | inl v =>
    cases j with
    | inl u =>
      by_cases h : u = v
      · subst u
        simp [Support, (hw v v).2 (hE v)]
      · simpa [Support, h, Ne.symm h] using hw v u
    | inr u =>
      by_cases h : u = v
      · subst u
        simp [Support]
      · simp [Support, h, Ne.symm h]
  | inr v =>
    cases j with
    | inl u =>
      by_cases h : u = v
      · subst u
        simp [Support]
      · simp [Support, h, Ne.symm h]
    | inr u => simp [Support]

private theorem classify_coefficients [Nontrivial S] (hm : 2 ≤ m)
    (hE : ∀ v, ¬ E v v) (hw : UnitWeights E w)
    (p : Equiv.Perm (V ⊕ V)) (a : V ⊕ V → S) (ha : ∀ i, IsUnit (a i))
    (heq : ∀ i j, a j * productBasis w i j = a i ^ m * productBasis w (p i) (p j)) :
    ∃ t : Parameters E w m, p = pairedPerm t.perm.val ∧
      ∀ i, a i = (tagPhase t i).val := by
  classical
  have hSupport (i j : V ⊕ V) : Support E (p i) (p j) ↔ Support E i j := by
    have h₁ := coeff_cases hE hw i j
    have h₂ := coeff_cases hE hw (p i) (p j)
    constructor
    · intro h
      by_contra h'
      have hzero := heq i j
      rw [h₁.2 h', mul_zero] at hzero
      exact (((ha i).pow m).mul (h₂.1 h)).ne_zero hzero.symm
    · intro h
      by_contra h'
      have hzero := heq i j
      rw [h₂.2 h', mul_zero] at hzero
      exact ((ha j).mul (h₁.1 h)).ne_zero hzero
  obtain ⟨σ, rfl⟩ := paired_of_support E p hSupport hE
  have hself (v : V) : a (.inl v) = a (.inl v) ^ m := by
    simpa [pairedPerm, (hw _ _).2 (hE v), (hw _ _).2 (hE (σ.val v))] using
      heq (.inl v) (.inl v)
  have hpair (v : V) : a (.inr v) = a (.inl v) := by
    simpa [pairedPerm, ← hself v] using heq (.inl v) (.inr v)
  have hroot (v : V) : a (.inl v) ^ (m - 1) = 1 := by
    apply (ha (.inl v)).mul_right_cancel
    rw [← pow_succ, show m - 1 + 1 = m by omega, one_mul, ← hself]
  let phase (v : V) : rootsOfUnity (m - 1) S :=
    ⟨(ha (.inl v)).unit, (mem_rootsOfUnity' _ _).mpr (by simpa using hroot v)⟩
  have hphase (v : V) : ((phase v).val : S) = a (.inl v) := (ha (.inl v)).unit_spec
  have hweight (v u : V) :
      w v u * a (.inl u) = a (.inl v) * w (σ.val v) (σ.val u) := by
    by_cases huv : u = v
    · subst u
      rw [(hw _ _).2 (hE v), (hw _ _).2 (hE (σ.val v)), zero_mul, mul_zero]
    · simpa [pairedPerm, huv, σ.val.injective.ne huv, ← hself v, mul_comm (w v u)] using
        heq (.inl v) (.inl u)
  refine ⟨⟨σ, phase, fun v u => by simpa only [hphase] using hweight v u⟩, rfl, ?_⟩
  intro i
  cases i with
  | inl v => exact (hphase v).symm
  | inr v => exact (hpair v).trans (hphase v).symm

variable [DecidableEq V]

/-- The matrix of an actual linear automorphism of the weighted diagonal product. -/
def automorphismMatrix (a : Aut (product w m)) : GraphMatrix S V :=
  LinearMap.toMatrix' a.val.toLinearMap

private theorem automorphismMatrix_mulVec (a : Aut (product w m)) (x : Coordinates S V) :
    automorphismMatrix a *ᵥ x = a.val x :=
  LinearMap.toMatrix'_mulVec _ _

private theorem matrix_inverse (a : Aut (product w m)) :
    automorphismMatrix a * automorphismMatrix a⁻¹ = 1 := by
  classical
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, automorphismMatrix_mulVec, automorphismMatrix_mulVec,
    Matrix.one_mulVec]
  exact a.val.apply_symm_apply x

private theorem matrix_preserves (a : Aut (product w m)) :
    ∀ x, Matrix.toLin naturalBasis naturalBasis (automorphismMatrix a) (product w m x) =
      product w m (Matrix.toLin naturalBasis naturalBasis (automorphismMatrix a) ∘ x) := by
  classical
  intro x
  simpa only [toLin_natural, automorphismMatrix_mulVec, Function.comp_def] using a.property x

omit [DecidableEq V] in
private theorem product_constant (hm : 0 < m) (i : V ⊕ V) :
    product w m (fun _ => naturalBasis i) = productBasis w i := by
  unfold product
  exact diagonal_basis hm _ _ i

omit [DecidableEq V] in
private theorem product_mixed (t : Fin m → V ⊕ V) (ht : ∃ k l, t k ≠ t l) :
    product w m (naturalBasis ∘ t) = 0 := by
  unfold product
  exact diagonal_mixed _ _ t ht

/-- The canonical monomial decomposition of an actual weighted automorphism. -/
theorem monomial (hm : 2 ≤ m) (a : Aut (product w m)) :
    PermutationDecomposition (automorphismMatrix a) (automorphismMatrix a⁻¹) :=
  product_preserving_monomial (naturalBasis (K := S) (V := V)) (productBasis w) (product w m)
    hm _ _ (matrix_inverse a) (product_constant (w := w) (m := m) (by omega))
    (product_mixed (w := w) (m := m)) (matrix_preserves a)

/-- In each nonzero permutation corner, the projected action has a paired
graph permutation, one root phase per vertex, and the weighted edge equation. -/
theorem classify_corner (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v)
    (hw : UnitWeights E w) (a : Aut (product w m)) (p : Equiv.Perm (V ⊕ V))
    (hp : permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p ≠ 0) :
    let h := monomial hm a
    let proj := cornerProjection h.partition p
    ∃ t : Parameters E (fun v u => proj (w v u)) m, p = rowPerm E t.perm ∧
      ∀ x i, proj (a.val x (pairedPerm t.perm.val i)) = (tagPhase t i).val * proj (x i) := by
  classical
  let A := automorphismMatrix a
  let B := automorphismMatrix a⁻¹
  let h := monomial hm a
  let e := permutationIdempotent A B p
  let proj := cornerProjection h.partition p
  let C := (h.partition.idem p).Corner
  let _ : Nontrivial C := nontrivial_of_ne 1 0 (fun he => hp (congrArg Subtype.val he))
  let a₀ (i : V ⊕ V) := proj (A (p.symm i) i)
  have hu (i : V ⊕ V) : IsUnit (a₀ i) := by
    simpa only [Equiv.apply_symm_apply] using h.corner_unit p (p.symm i)
  have heq (i j : V ⊕ V) :
      a₀ j * productBasis (fun v u => proj (w v u)) i j =
        a₀ i ^ m * productBasis (fun v u => proj (w v u)) (p.symm i) (p.symm j) := by
    have hcoeff := projected_structure_coefficients (naturalBasis (K := S) (V := V))
      (productBasis w) (product w m) hm A B (matrix_inverse a)
      (product_constant (w := w) (m := m) (by omega)) (product_mixed (w := w) (m := m))
      (matrix_preserves a) p (p.symm j) i
    simp only [naturalBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
      Equiv.apply_symm_apply] at hcoeff
    have hproj : proj (permutationIdempotent A B p) = 1 := by
      apply Subtype.ext
      rw [cornerProjection_val]
      exact (h.partition.idem p).eq
    simpa only [map_mul, map_pow, hproj, one_mul, coeff_map, a₀] using congrArg proj hcoeff
  obtain ⟨t, ht, ha⟩ := classify_coefficients hm hE (hw.map proj) p.symm a₀ hu heq
  refine ⟨t, congrArg Equiv.symm ht, fun x i => ?_⟩
  rw [← ht, ← ha]
  apply Subtype.ext
  rw [cornerProjection_val, ← automorphismMatrix_mulVec]
  have hv := h.action p x (p.symm i)
  rw [Equiv.apply_symm_apply] at hv
  change e * (A *ᵥ x) (p.symm i) = (proj (A (p.symm i) i)).val * (proj (x i)).val
  rw [cornerProjection_val, cornerProjection_val]
  calc
    e * (A *ᵥ x) (p.symm i) = e * (e * (A *ᵥ x) (p.symm i)) := by
      rw [← mul_assoc, (h.partition.idem p).eq]
    _ = (e * A (p.symm i) i) * (e * x i) := by rw [hv]; ring

section BaseChange

variable {K H : Type*} [CommRing K] [Group H] {w₀ : V → V → K}

private def mapPhase {T : Type*} [CommRing T] (f : K →+* T) (z : rootsOfUnity (m - 1) K) :
    rootsOfUnity (m - 1) T :=
  ⟨Units.map f z.val, map_rootsOfUnity (Units.map f) _ ⟨z.val, z.property, rfl⟩⟩

/-- Transport the graph permutation and edge-compatible phases along a ring homomorphism. -/
def mapParameters {T : Type*} [CommRing T] (f : K →+* T) (t : Parameters E w₀ m) :
    Parameters E (fun v u => f (w₀ v u)) m where
  perm := t.perm
  phase := fun v => mapPhase f (t.phase v)
  weight_mul_phase v u := by
    change f (w₀ v u) * f (t.phase u).val =
      f (t.phase v).val * f (w₀ (t.perm.val v) (t.perm.val u))
    simpa only [map_mul] using congrArg f (t.weight_mul_phase v u)

omit [Fintype V] [DecidableEq V] in
theorem mapParameters_tagPhase {T : Type*} [CommRing T] (f : K →+* T)
    (t : Parameters E w₀ m) (i : V ⊕ V) :
    ((tagPhase (mapParameters f t) i).val : T) = f (tagPhase t i).val := by
  cases i <;> rfl

omit [Fintype V] [DecidableEq V] in
/-- The monomial action commutes with entrywise transport of coordinates. -/
theorem actionLinear_map {T : Type*} [CommRing T] (f : K →+* T)
    (t : Parameters E w₀ m) (x : Coordinates K V) (i : V ⊕ V) :
    f (actionLinear t x i) = actionLinear (mapParameters f t) (f ∘ x) i := by
  obtain ⟨i, rfl⟩ := (pairedPerm t.perm.val).surjective i
  change f (actionLinear t x (pairedPerm t.perm.val i)) =
    actionLinear (mapParameters f t) (f ∘ x) (pairedPerm (mapParameters f t).perm.val i)
  rw [actionLinear_apply, actionLinear_apply, map_mul, mapParameters_tagPhase]
  rfl

/-- On a nonzero corner, any fixed group lift of its graph permutation
recovers its action up to a unique scalar root of unity. -/
theorem recover_corner (φ : K →+* S) (G : GroupAction H E w₀ m) (hm : 2 ≤ m)
    (hE : ∀ v, ¬ E v v) (hw : UnitWeights E w₀)
    (v₀ : V) (hc : ∀ v, Relation.ReflTransGen E v₀ v)
    (a : Aut (product (fun v u => φ (w₀ v u)) m)) (p : Equiv.Perm (V ⊕ V))
    (hp : permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p ≠ 0)
    (g : H) (hg : p = rowPerm E (G.perm g)) :
    let h := monomial hm a
    let proj := cornerProjection h.partition p
    ∃! z : rootsOfUnity (m - 1) (h.partition.idem p).Corner,
      ∀ x i, proj (a.val x i) =
        (z.val : (h.partition.idem p).Corner) *
          proj (actionLinear (mapParameters φ (G.parameters g)) x i) := by
  let h := monomial hm a
  let proj := cornerProjection h.partition p
  let s := mapParameters (proj.comp φ) (G.parameters g)
  obtain ⟨t, ht, ha⟩ := classify_corner hm hE (hw.map φ) a p hp
  have hperm : t.perm = s.perm := by
    apply Subtype.ext
    apply Equiv.ext
    intro v
    have he := congrArg (fun e : Equiv.Perm (V ⊕ V) => e.symm (.inl v)) (ht.symm.trans hg)
    exact Sum.inl.inj he
  obtain ⟨z, hz, huniq⟩ := phase_fiber v₀ (fun v => Relation.EqvGen.reflTransGen_le_eqvGen E v₀ v (hc v))
    (fun v u hEdge => (((hw v u).1 hEdge).map φ).map proj) t s hperm
  have htag (i : V ⊕ V) : tagPhase t i = z * tagPhase s i := by
    cases i <;> exact hz _
  have hperm' : pairedPerm (G.perm g).val = pairedPerm t.perm.val :=
    congrArg (fun σ : GraphAut E => pairedPerm σ.val) hperm.symm
  have hforward (x : Coordinates S V) (i : V ⊕ V) :
      proj (actionLinear (mapParameters φ (G.parameters g)) x (pairedPerm t.perm.val i)) =
        (tagPhase s i).val.val * proj (x i) := by
    rw [← hperm']
    change proj (actionLinear (mapParameters φ (G.parameters g)) x
      (pairedPerm (mapParameters φ (G.parameters g)).perm.val i)) = _
    rw [actionLinear_apply, map_mul, mapParameters_tagPhase, mapParameters_tagPhase]
    rfl
  refine ⟨z, ?_, ?_⟩
  · intro x j
    obtain ⟨i, rfl⟩ := (pairedPerm t.perm.val).surjective j
    rw [ha, hforward, htag]
    exact mul_assoc _ _ _
  · intro y hy
    apply huniq y
    intro v
    have he := hy (fun _ => 1) (pairedPerm t.perm.val (.inl v))
    rw [ha, hforward, map_one, mul_one, mul_one] at he
    exact rootsOfUnity.coe_injective he

end BaseChange

section SplitRoots

open Polynomial

variable {K I : Type*} [Field K] [Fintype I]

omit [Fintype V] [DecidableEq V] in
/-- A root of a polynomial split into distinct linear factors over the base field
has a complete idempotent partition realizing those roots in the coefficient ring. -/
theorem split_root_partition (φ : K →+* S) (r : I → K) (hr : Injective r)
    (P : K[X]) (hsplit : P = ∏ i, (X - C (r i))) (z : S) (hz : P.eval₂ φ z = 0) :
    ∃ q : I → S, CompleteOrthogonalIdempotents q ∧ ∀ i, q i * z = q i * φ (r i) := by
  classical
  let f (i : I) : K[X] := X - C (r i)
  let J (i : I) : Ideal K[X] := Ideal.span {f i}
  have hf : Pairwise (fun i j => IsCoprime (f i) (f j)) := pairwise_coprime_X_sub_C hr
  have hJ : Pairwise (fun i j => IsCoprime (J i) (J j)) :=
    fun i j hij => (Ideal.isCoprime_span_singleton_iff (f i) (f j)).mpr (hf hij)
  have hinter : (⨅ i, J i) = Ideal.span {P} := by
    rw [hsplit]
    exact Ideal.iInf_span_singleton (fun i j hij => hf hij)
  let iso : AdjoinRoot P ≃+* (∀ i, K[X] ⧸ J i) :=
    (Ideal.quotEquivOfEq hinter.symm).trans (Ideal.quotientInfRingEquivPiQuotient J hJ)
  have hmk (p : K[X]) (i : I) : iso (AdjoinRoot.mk P p) i = Ideal.Quotient.mk (J i) p := by
    change Ideal.quotientInfRingEquivPiQuotient J hJ
      (Ideal.quotEquivOfEq hinter.symm (Ideal.Quotient.mk _ p)) i = _
    rw [Ideal.quotEquivOfEq_mk, Ideal.quotientInfRingEquivPiQuotient_mk_apply]
  let L := AdjoinRoot.lift φ z hz
  let e : I → ∀ i, K[X] ⧸ J i := fun i => Pi.single i 1
  refine ⟨(L.comp iso.symm.toRingHom) ∘ e,
    (CompleteOrthogonalIdempotents.single (fun i => K[X] ⧸ J i)).map _, fun i => ?_⟩
  have he : iso.symm (e i) * AdjoinRoot.mk P X =
      iso.symm (e i) * AdjoinRoot.mk P (C (r i)) := by
    apply iso.injective
    rw [map_mul, map_mul, iso.apply_symm_apply]
    funext j
    change e i j * iso (AdjoinRoot.mk P X) j = e i j * iso (AdjoinRoot.mk P (C (r i))) j
    rw [hmk, hmk]
    by_cases hij : j = i
    · subst j
      have hEq : Ideal.Quotient.mk (J i) X = Ideal.Quotient.mk (J i) (C (r i)) :=
        Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [f, J]))
      rw [hEq]
    · simp [e, Pi.single_eq_of_ne hij]
  simpa only [Function.comp_apply, RingHom.comp_apply, map_mul, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, L, AdjoinRoot.lift_mk, eval₂_X, eval₂_C] using congrArg L he

end SplitRoots

end D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints
