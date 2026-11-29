/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full automorphism functor of the paired digraph product over commutative rings. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.DiagonalRingMonomial
import D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra
import OmegaBuild.Commands

/-!
# Automorphisms of the graph product over a commutative ring

The matrices act on column vectors. A permutation in the monomial
decomposition specifies the input column as a function of the output row.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints

open scoped BigOperators Matrix
open Function D5.S3.QuadraticForms.EvolutionAlgebras.DiagonalRingMonomial
open D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra
  (GraphAut Support pairedPerm pairedPerm_support paired_of_support)

section Diagonal

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {m : ℕ}

/-- The multilinear product specified by its constant basis products. -/
private def diagonal (b : Module.Basis ι K A) (c : ι → A) (m : ℕ) :
    MultilinearMap K (fun _ : Fin m => A) A :=
  ∑ i, (MultilinearMap.mkPiRing K (Fin m) (c i)).compLinearMap
    (fun _ => b.coord i)

private theorem diagonal_apply (b : Module.Basis ι K A) (c : ι → A) (x : Fin m → A) :
    diagonal b c m x = ∑ i, (∏ k, b.equivFun (x k) i) • c i := by
  simp [diagonal, Module.Basis.equivFun_apply,
    Module.Basis.coord_apply]

private theorem diagonal_basis (hm : 0 < m) (b : Module.Basis ι K A) (c : ι → A)
    (i : ι) :
    diagonal b c m (fun _ => b i) = c i := by
  classical
  rw [diagonal_apply, Finset.sum_eq_single i]
  · simp [b.equivFun_self]
  · intro j _ hj
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)), zero_smul]
    simp [b.equivFun_self, Ne.symm hj]
  · simp

private theorem diagonal_mixed (b : Module.Basis ι K A) (c : ι → A)
    (t : Fin m → ι) (ht : ∃ k l, t k ≠ t l) :
    diagonal b c m (b ∘ t) = 0 := by
  classical
  obtain ⟨k, l, hkl⟩ := ht
  rw [diagonal_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hzero : ∃ j, t j ≠ i := by
    by_cases h : t k = i
    · exact ⟨l, fun hh => hkl (h.trans hh.symm)⟩
    · exact ⟨k, h⟩
  obtain ⟨j, hj⟩ := hzero
  rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_smul]
  simp [b.equivFun_self, hj]

/-- The full group of linear equivalences preserving the actual multilinear map. -/
private def Aut (μ : MultilinearMap K (fun _ : Fin m => A) A) :
    Subgroup (A ≃ₗ[K] A) where
  carrier := { f | ∀ x, f (μ x) = μ (f ∘ x) }
  one_mem' := by intro x; rfl
  mul_mem' := by
    intro f g hf hg x
    change f (g (μ x)) = μ (f ∘ (g ∘ x))
    rw [hg x, hf (g ∘ x)]
  inv_mem' := by
    intro f hf x
    apply f.injective
    change f (f.symm (μ x)) = f (μ (f.symm ∘ x))
    rw [hf (f.symm ∘ x)]
    simp [Function.comp_def]

end Diagonal

section

variable {K : Type*} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
variable {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]

/-- The two tagged copies are the (e_v) and (f_v) coordinate families. -/
abbrev Coordinates (K V : Type*) := (V ⊕ V) → K

abbrev naturalBasis : Module.Basis (V ⊕ V) K (Coordinates K V) := Pi.basisFun K _

/-- The incoming-coordinate form of the adjacency operator. -/
private def adjacency (x : Coordinates K V) (w : V) : K :=
  ∑ v, if R v w then x (Sum.inl v) else 0

/-- The block operator ((x,y)mapsto((I+N)x+y,x)), with inverse
((u,v)mapsto(v,u-(I+N)v)). -/
private def block : Coordinates K V ≃ₗ[K] Coordinates K V where
  toFun x := Sum.elim (fun w => x (.inl w) + adjacency R x w + x (.inr w))
    (fun w => x (.inl w))
  invFun y := Sum.elim (fun w => y (.inr w))
    (fun w => y (.inl w) - (y (.inr w) + ∑ v, if R v w then y (.inr v) else 0))
  left_inv x := by
    funext i
    cases i with
    | inl v => rfl
    | inr v =>
      change x (.inl v) + adjacency R x v + x (.inr v) -
        (x (.inl v) + adjacency R x v) = x (.inr v)
      ring
  right_inv y := by
    funext i
    cases i with
    | inl v =>
      let z := y (.inr v) + ∑ w, if R w v then y (.inr w) else 0
      change z + (y (.inl v) - z) = y (.inl v)
      ring
    | inr v => rfl
  map_add' x y := by
    have h (w : V) : adjacency R (x + y) w = adjacency R x w + adjacency R y w := by
      simp only [adjacency, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      split <;> simp [*]
    funext i
    cases i with
    | inl w =>
      change (x (.inl w) + y (.inl w)) + adjacency R (x + y) w +
        (x (.inr w) + y (.inr w)) =
        (x (.inl w) + adjacency R x w + x (.inr w)) +
        (y (.inl w) + adjacency R y w + y (.inr w))
      rw [h]
      ring
    | inr w => rfl
  map_smul' a x := by
    have h (w : V) : adjacency R (a • x) w = a * adjacency R x w := by
      simp only [adjacency, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split <;> simp [*]
    funext i
    cases i with
    | inl w =>
      change a * x (.inl w) + adjacency R (a • x) w + a * x (.inr w) =
        a * (x (.inl w) + adjacency R x w + x (.inr w))
      rw [h]
      ring
    | inr w => rfl

/-- The constant products form a basis by transport along the explicit block inverse. -/
private def productBasis : Module.Basis (V ⊕ V) K (Coordinates K V) :=
  (naturalBasis (K := K) (V := V)).map (block R)

def graphProduct (m : ℕ) :
    MultilinearMap K (fun _ : Fin m => Coordinates K V) (Coordinates K V) :=
  diagonal naturalBasis (productBasis R) m

@[simp] private theorem naturalBasis_apply (i j : V ⊕ V) :
    (naturalBasis (K := K) i) j = if i = j then 1 else 0 := by
  simp [naturalBasis, Pi.basisFun_apply, Pi.single_apply, eq_comm]

@[simp] private theorem adjacency_inl (v w : V) :
    adjacency R (naturalBasis (K := K) (.inl v)) w = if R v w then 1 else 0 := by
  rw [adjacency, Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    by_cases hR : R u w <;> simp [hR, Ne.symm hu]
  · simp

@[simp] private theorem adjacency_inr (v w : V) :
    adjacency R (naturalBasis (K := K) (.inr v)) w = 0 := by
  apply Finset.sum_eq_zero
  intro u _
  by_cases hR : R u w <;> simp [hR]

@[simp] private theorem productBasis_ee (v w : V) :
    (productBasis (K := K) R (.inl v)) (.inl w) =
      (if v = w then 1 else 0) + (if R v w then 1 else 0) := by
  change naturalBasis (K := K) (.inl v) (.inl w) +
    adjacency R (naturalBasis (K := K) (.inl v)) w +
    naturalBasis (K := K) (.inl v) (.inr w) = _
  simp only [naturalBasis_apply, adjacency_inl, Sum.inl.injEq, Sum.inl_ne_inr,
    ite_false, add_zero]

@[simp] private theorem productBasis_ef (v w : V) :
    (productBasis (K := K) R (.inl v)) (.inr w) = if v = w then 1 else 0 := by
  change naturalBasis (K := K) (.inl v) (.inl w) = _
  simp only [naturalBasis_apply, Sum.inl.injEq]

@[simp] private theorem productBasis_fe (v w : V) :
    (productBasis (K := K) R (.inr v)) (.inl w) = if v = w then 1 else 0 := by
  change naturalBasis (K := K) (.inr v) (.inl w) +
    adjacency R (naturalBasis (K := K) (.inr v)) w +
    naturalBasis (K := K) (.inr v) (.inr w) = _
  simp only [naturalBasis_apply, adjacency_inr, Sum.inr_ne_inl, Sum.inr.injEq,
    ite_false, zero_add]

@[simp] private theorem productBasis_ff (v w : V) :
    (productBasis (K := K) R (.inr v)) (.inr w) = 0 := by
  change naturalBasis (K := K) (.inr v) (.inl w) = _
  simp only [naturalBasis_apply, Sum.inr_ne_inl, ite_false]

private theorem productBasis_coeff (hR : ∀ v, ¬ R v v) (i j : V ⊕ V) :
    productBasis (K := K) R i j = if Support R i j then 1 else 0 := by
  cases i with
  | inl v =>
    cases j with
    | inl w =>
      by_cases h : v = w
      · subst w
        simp [Support, hR]
      · by_cases h' : R v w <;> simp [Support, h, h']
    | inr w => by_cases h : v = w <;> simp [Support, h]
  | inr v =>
    cases j with
    | inl w => by_cases h : v = w <;> simp [Support, h]
    | inr w => simp [Support]

/-- The monomial coefficient equations determine the permutation and scalar
in a nonzero corner. Units are required and may live in a ring with zero divisors. -/
private theorem classify_coefficients [Nontrivial K] [Nonempty V]
    (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
    (hc : ∀ v w, Relation.ReflTransGen R v w)
    (p : Equiv.Perm (V ⊕ V)) (a : V ⊕ V → K)
    (ha : ∀ i, IsUnit (a i))
    (heq : ∀ i j, a j * (if Support R (p i) (p j) then 1 else 0) =
      a i ^ m * (if Support R i j then 1 else 0))
    (v₀ : V) :
    (∃ σ : GraphAut R, p = pairedPerm σ.val) ∧
      (∀ i, a i = a (.inl v₀)) ∧ a (.inl v₀) ^ (m - 1) = 1 := by
  have hSupport (i j : V ⊕ V) : Support R (p i) (p j) ↔ Support R i j := by
    by_cases hij : Support R i j <;> by_cases hpij : Support R (p i) (p j)
    · simp [hij, hpij]
    · exact False.elim (((ha i).pow m).ne_zero (by simpa [hij, hpij] using (heq i j).symm))
    · exact False.elim ((ha j).ne_zero (by simpa [hij, hpij] using heq i j))
    · simp [hij, hpij]
  have hweight {i j : V ⊕ V} (hij : Support R i j) : a j = a i ^ m := by
    simpa only [ite_eq_left hij, ite_eq_left ((hSupport i j).2 hij), mul_one] using heq i j
  have hself (v : V) : a (.inl v) = a (.inl v) ^ m := hweight (Or.inl rfl)
  have hpair (v : V) : a (.inr v) = a (.inl v) :=
    (hweight (i := .inl v) (j := .inr v) rfl).trans (hself v).symm
  have hstep {v w : V} (h : R v w) : a (.inl w) = a (.inl v) :=
    (hweight (i := .inl v) (j := .inl w) (Or.inr h)).trans (hself v).symm
  have hcommon (w : V) : a (.inl w) = a (.inl v₀) := by
    induction hc v₀ w with
    | refl => rfl
    | tail _ hRvw ih => exact (hstep hRvw).trans ih
  refine ⟨paired_of_support R p hSupport hR, ?_, ?_⟩
  · intro i
    cases i with
    | inl v => exact hcommon v
    | inr v => exact (hpair v).trans (hcommon v)
  · apply (ha (.inl v₀)).mul_right_cancel
    rw [← pow_succ, show m - 1 + 1 = m by omega, one_mul, ← hself]

abbrev GraphMatrix (K V : Type*) := Matrix (V ⊕ V) (V ⊕ V) K

private theorem graph_constant (hm : 0 < m) (i : V ⊕ V) :
    graphProduct (K := K) R m (fun _ => (naturalBasis (K := K) (V := V)) i) = productBasis R i :=
  diagonal_basis hm (naturalBasis (K := K) (V := V)) (productBasis (K := K) R) i

private theorem graph_mixed (t : Fin m → V ⊕ V) (ht : ∃ k l, t k ≠ t l) :
    graphProduct (K := K) R m ((naturalBasis (K := K) (V := V)) ∘ t) = 0 :=
  diagonal_mixed (naturalBasis (K := K) (V := V)) (productBasis (K := K) R) t ht

/-- Preservation in coordinates on an actual matrix of the graph product. -/
private def Preserves (A : GraphMatrix K V) : Prop :=
  ∀ x, Matrix.toLin (naturalBasis (K := K) (V := V)) (naturalBasis (K := K) (V := V)) A (graphProduct R m x) =
    graphProduct R m (Matrix.toLin (naturalBasis (K := K) (V := V)) (naturalBasis (K := K) (V := V)) A ∘ x)

variable {A B : GraphMatrix K V}

private theorem monomial (hm : 2 ≤ m) (hAB : A * B = 1)
    (hpres : Preserves (m := m) R A) : PermutationDecomposition A B :=
  product_preserving_monomial (naturalBasis (K := K) (V := V)) (productBasis (K := K) R) (graphProduct (K := K) R m)
    hm A B hAB (graph_constant (K := K) R (by omega)) (graph_mixed (K := K) R) hpres

/-- Every nonzero component has a paired graph permutation and a single
corner unit. The underlying corner is formed with identity the idempotent. -/
private theorem classify_corner [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
    (hc : ∀ v w, Relation.ReflTransGen R v w)
    (hAB : A * B = 1) (hpres : Preserves (m := m) R A)
    (p : Equiv.Perm (V ⊕ V)) (v₀ : V) (hp : permutationIdempotent A B p ≠ 0) :
    let h := monomial R hm hAB hpres
    let proj := cornerProjection h.partition p
    (∃ σ : GraphAut R, p = pairedPerm σ.val) ∧
    (∀ i, proj (A i (p i)) = proj (A (.inl v₀) (p (.inl v₀)))) ∧
    proj (A (.inl v₀) (p (.inl v₀))) ^ (m - 1) = 1 := by
  let h := monomial R hm hAB hpres
  let proj := cornerProjection h.partition p
  let C := (h.partition.idem p).Corner
  let _ : Nontrivial C := nontrivial_of_ne 1 0 (fun he => hp (congrArg Subtype.val he))
  have heq (i j : V ⊕ V) :
      proj (A j (p j)) * (if Support R (p i) (p j) then 1 else 0) =
      proj (A i (p i)) ^ m * (if Support R i j then 1 else 0) := by
    have hcoeff := projected_structure_coefficients (naturalBasis (K := K) (V := V)) (productBasis (K := K) R)
      (graphProduct (K := K) R m) hm A B hAB (graph_constant (K := K) R (by omega))
      (graph_mixed (K := K) R) hpres p j (p i)
    simp only [naturalBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
      Equiv.symm_apply_apply, productBasis_coeff R hR] at hcoeff
    have hmul (a : K) : proj (permutationIdempotent A B p * a) = proj a := by
      apply Subtype.ext
      simp only [proj, cornerProjection_val, ← mul_assoc, (h.partition.idem p).eq]
    simpa only [map_mul, map_pow, apply_ite proj, map_zero, map_one, hmul] using
      congrArg proj hcoeff
  exact classify_coefficients R hm hR hc p _ (h.corner_unit p) heq v₀

end

section

variable {K : Type*} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
variable {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]

noncomputable instance graphAutFintype : Fintype (GraphAut R) := Fintype.ofFinite _

/-- The supported column in each row of the simultaneous permutation matrix. -/
def rowPerm (σ : GraphAut R) : Equiv.Perm (V ⊕ V) := (pairedPerm σ.val).symm

private theorem rowPerm_injective : Injective (rowPerm R) := by
  intro σ τ h
  have h' := congrArg Equiv.symm h
  apply Subtype.ext
  apply Equiv.ext
  intro v
  exact Sum.inl.inj (Equiv.congr_fun h' (.inl v))

/-- The scalar and the complete partition assigning one graph permutation to each piece. -/
abbrev Parameters (K : Type*) [CommRing K] (m : ℕ) :=
  rootsOfUnity (m - 1) K × {q : GraphAut R → K // CompleteOrthogonalIdempotents q}

def actionMatrix (t : Parameters R K m) : GraphMatrix K V :=
  fun i j => (t.1.val : K) * ∑ σ : GraphAut R, if j = rowPerm R σ i then t.2.val σ else 0

private theorem sum_graph_pieces {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (V ⊕ V) → M)
    (hf : ∀ p, (∀ σ, p ≠ rowPerm R σ) → f p = 0) :
    ∑ p, f p = ∑ σ, f (rowPerm R σ) := by
  classical
  let e : GraphAut R ↪ Equiv.Perm (V ⊕ V) := ⟨rowPerm R, rowPerm_injective R⟩
  change ∑ p, f p = ∑ σ, f (e σ)
  rw [← Finset.sum_map Finset.univ e f]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  exact hf p fun σ h => hp (Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, h.symm⟩)

variable {A B : GraphMatrix K V}

/-- The global scalar is the sum of the chosen entries of the corner matrices. -/
private def assembledScalar (A B : GraphMatrix K V) (v₀ : V) : K :=
  ∑ p : Equiv.Perm (V ⊕ V), permutationIdempotent A B p * A (.inl v₀) (p (.inl v₀))

/-- A product-preserving invertible matrix has the specified global scalar
and graph-idempotent family. The conclusion retains every zero component. -/
private theorem assemble [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
    (hc : ∀ v w, Relation.ReflTransGen R v w)
    (hAB : A * B = 1) (hpres : Preserves (m := m) R A) (v₀ : V) :
    ∃ t : Parameters R K m, A = actionMatrix R t ∧
      (t.1.val : K) = assembledScalar A B v₀ ∧
      ∀ σ, t.2.val σ = permutationIdempotent A B (rowPerm R σ) := by
  let h := monomial R hm hAB hpres
  let e := permutationIdempotent A B
  let E := h.partition.ringEquivOfComm
  let w (p : Equiv.Perm (V ⊕ V)) := cornerProjection h.partition p (A (.inl v₀) (p (.inl v₀)))
  have hw (p : Equiv.Perm (V ⊕ V)) :
      (∀ i, cornerProjection h.partition p (A i (p i)) = w p) ∧
        w p ^ (m - 1) = 1 := by
    by_cases hp : e p = 0
    · have hzero (x : K) : cornerProjection h.partition p x = 0 := by
        apply Subtype.ext
        rw [cornerProjection_val]
        change e p * x = (0 : K)
        rw [hp, zero_mul]
      constructor
      · intro i
        change _ = cornerProjection h.partition p _
        rw [hzero, hzero]
      · have hone : (1 : (h.partition.idem p).Corner) = 0 :=
          Subtype.ext hp
        change (cornerProjection h.partition p _) ^ (m - 1) = 1
        rw [hzero, zero_pow (by omega), hone]
    · exact (classify_corner R hm hR hc hAB hpres p v₀ hp).2
  have hvanish (p : Equiv.Perm (V ⊕ V)) (hp : ∀ σ, p ≠ rowPerm R σ) : e p = 0 := by
    by_contra hz
    obtain ⟨σ, hσ⟩ := (classify_corner R hm hR hc hAB hpres p v₀ hz).1
    exact hp (σ⁻¹) (by rw [hσ]; rfl)
  let z := E.symm w
  have hz (p : Equiv.Perm (V ⊕ V)) : cornerProjection h.partition p z = w p :=
    congrFun (E.apply_symm_apply w) p
  have hzsum : z = assembledScalar A B v₀ := by
    change ∑ p, (w p).val = _
    simp only [w, cornerProjection_val, assembledScalar]
  have hzpow : z ^ (m - 1) = 1 := by
    apply E.injective
    funext p
    change cornerProjection h.partition p (z ^ (m - 1)) = cornerProjection h.partition p 1
    rw [map_pow, map_one, hz, (hw p).2]
  have hzunit : IsUnit z :=
    IsUnit.of_mul_eq_one _ (by rw [← pow_succ', show m - 2 + 1 = m - 1 by omega, hzpow])
  let ζ : rootsOfUnity (m - 1) K :=
    ⟨hzunit.unit, (mem_rootsOfUnity' _ _).2 (by simpa only [IsUnit.unit_spec] using hzpow)⟩
  let q (σ : GraphAut R) := e (rowPerm R σ)
  have hq : CompleteOrthogonalIdempotents q := by
    refine ⟨⟨fun σ => h.partition.idem _, ?_⟩, ?_⟩
    · intro σ τ hστ
      exact h.partition.ortho (fun he => hστ (rowPerm_injective R he))
    · change ∑ σ, e (rowPerm R σ) = 1
      rw [← sum_graph_pieces R e hvanish, h.partition.complete]
  let t : Parameters R K m := (ζ, ⟨q, hq⟩)
  refine ⟨t, ?_, ?_, fun _ => rfl⟩
  · have hval : (t.1.val : K) = z := hzunit.unit_spec
    ext i j
    calc
      A i j = ∑ p, e p * A i j := by rw [← Finset.sum_mul, h.partition.complete, one_mul]
      _ = ∑ σ, e (rowPerm R σ) * A i j :=
        sum_graph_pieces R _ fun p hp => by rw [hvanish p hp, zero_mul]
      _ = actionMatrix R t i j := by
        unfold actionMatrix
        rw [hval, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        have hentry := h.corner_entry (rowPerm R σ) i j
        change cornerProjection h.partition (rowPerm R σ) (A i j) = _ at hentry
        split_ifs at hentry ⊢ with hij
        · subst j
          change e (rowPerm R σ) * A i (rowPerm R σ i) = z * e (rowPerm R σ)
          have hv := congrArg Subtype.val (((hw (rowPerm R σ)).1 i).trans (hz _).symm)
          simpa only [cornerProjection_val, mul_comm z] using hv
        · rw [mul_zero]
          have hv := congrArg Subtype.val hentry
          rw [cornerProjection_val] at hv
          exact hv
  · exact hzunit.unit_spec.trans hzsum

end

section

variable {K : Type*} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
variable {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]

private theorem rowPerm_support (σ : GraphAut R) (i j : V ⊕ V) :
    Support R (rowPerm R σ i) (rowPerm R σ j) ↔ Support R i j :=
  pairedPerm_support R (σ⁻¹) i j

private theorem rowPerm_mul (σ τ : GraphAut R) (i : V ⊕ V) :
    rowPerm R (σ * τ) i = rowPerm R τ (rowPerm R σ i) := by
  cases i <;> rfl

private theorem action_mulVec (t : Parameters R K m) (x : Coordinates K V) (i : V ⊕ V) :
    (actionMatrix R t *ᵥ x) i = (t.1.val : K) * ∑ σ, t.2.val σ * x (rowPerm R σ i) := by
  simp only [Matrix.mulVec, dotProduct, actionMatrix, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_eq_single (rowPerm R σ i)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Projecting the explicit action to one component selects its graph permutation. -/
private theorem project_action (t : Parameters R K m) (σ : GraphAut R)
    (x : Coordinates K V) (i : V ⊕ V) :
    cornerProjection t.2.property σ ((actionMatrix R t *ᵥ x) i) =
      cornerProjection t.2.property σ (t.1.val : K) *
        cornerProjection t.2.property σ (x (rowPerm R σ i)) := by
  rw [← map_mul, action_mulVec]
  apply Subtype.ext
  simp only [cornerProjection_val]
  rw [mul_left_comm, Finset.mul_sum, Finset.sum_eq_single σ]
  · calc
      _ = (t.1.val : K) * ((t.2.val σ * t.2.val σ) * x (rowPerm R σ i)) := by ring
      _ = _ := by rw [(t.2.property.idem σ).eq, mul_left_comm]
  · intro τ _ hτσ
    rw [← mul_assoc, t.2.property.ortho hτσ.symm, zero_mul]
  · simp

private theorem graphProduct_coord (hR : ∀ v, ¬ R v v) (x : Fin m → Coordinates K V)
    (j : V ⊕ V) :
    graphProduct R m x j =
      ∑ i, (∏ k, x k i) * (if Support R i j then 1 else 0) := by
  simp only [graphProduct, diagonal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    naturalBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply, productBasis_coeff R hR]

private theorem map_graphProduct {S : Type*} [CommRing S] (hR : ∀ v, ¬ R v v)
    (g : K →+* S) (x : Fin m → Coordinates K V) (j : V ⊕ V) :
    g (graphProduct R m x j) = graphProduct R m (fun k i => g (x k i)) j := by
  simp only [graphProduct_coord R hR, map_sum, map_mul, map_prod, apply_ite g, map_one, map_zero]

private theorem root_pow_arity (hm : 2 ≤ m) (ζ : rootsOfUnity (m - 1) K) :
    (ζ.val : K) ^ m = (ζ.val : K) := by
  have hz := (mem_rootsOfUnity' _ _).1 ζ.property
  calc
    (ζ.val : K) ^ m = (ζ.val : K) ^ ((m - 1) + 1) :=
      congrArg (fun n : ℕ => (ζ.val : K) ^ n) (by omega)
    _ = (ζ.val : K) := by rw [pow_succ, hz, one_mul]

private theorem toLin_natural (A : GraphMatrix K V) (x : Coordinates K V) :
    Matrix.toLin (naturalBasis (K := K) (V := V)) (naturalBasis (K := K) (V := V)) A x =
      A *ᵥ x := by
  rw [naturalBasis, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]

/-- The parameter action preserves the full multilinear product over every ring. -/
private theorem action_preserves (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
    (t : Parameters R K m) : Preserves (m := m) R (actionMatrix R t) := by
  intro x
  funext j
  let E := t.2.property.ringEquivOfComm
  apply E.injective
  funext σ
  let p := rowPerm R σ
  let g := cornerProjection t.2.property σ
  let z := g (t.1.val : K)
  have hz : z ^ m = z := by
    rw [← map_pow, root_pow_arity hm]
  change g (Matrix.toLin (naturalBasis (K := K) (V := V))
      (naturalBasis (K := K) (V := V)) (actionMatrix R t) (graphProduct R m x) j) =
    g (graphProduct R m (Matrix.toLin (naturalBasis (K := K) (V := V))
      (naturalBasis (K := K) (V := V)) (actionMatrix R t) ∘ x) j)
  simp only [Function.comp_apply, toLin_natural, map_graphProduct R hR]
  change g ((actionMatrix R t *ᵥ graphProduct R m x) j) =
    graphProduct R m (fun k i => g ((actionMatrix R t *ᵥ x k) i)) j
  simp only [g, project_action]
  change z * g (graphProduct R m x (p j)) =
    graphProduct R m (fun k i => z * g (x k (p i))) j
  rw [map_graphProduct R hR]
  simp only [graphProduct_coord R hR, Finset.mul_sum]
  rw [← Equiv.sum_comp p (fun i => z * ((∏ k, g (x k i)) * (if Support R i (p j) then 1 else 0)))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hz, p, rowPerm_support, mul_assoc]

private theorem actionMatrix_oneVec (t : Parameters R K m) (i : V ⊕ V) :
    (actionMatrix R t *ᵥ (fun _ => 1)) i = (t.1.val : K) := by
  rw [action_mulVec]
  simp [t.2.property.complete]

/-- The matrix of the action uniquely determines the scalar and the whole partition. -/
private theorem action_injective [Nonempty V] :
    Injective (actionMatrix (K := K) (m := m) R) := by
  intro t u h
  let i₀ : V ⊕ V := .inl (Classical.choice inferInstance)
  have hz : (t.1.val : K) = (u.1.val : K) := by
    rw [← actionMatrix_oneVec R t i₀, h, actionMatrix_oneVec]
  have hroot : t.1 = u.1 := Subtype.ext (Units.ext hz)
  have hcross (σ τ : GraphAut R) (hστ : σ ≠ τ) : t.2.val σ * u.2.val τ = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, rowPerm R σ i ≠ rowPerm R τ i := by
      by_contra! hh
      exact hστ (rowPerm_injective R (Equiv.ext hh))
    let x : Coordinates K V := naturalBasis (rowPerm R σ i)
    have left : t.2.val σ * ((actionMatrix R t *ᵥ x) i) =
        t.2.val σ * ((t.1.val : K) * x (rowPerm R σ i)) := by
      rw [← cornerProjection_val t.2.property, ← cornerProjection_val t.2.property,
        map_mul, project_action]
    have right : u.2.val τ * ((actionMatrix R u *ᵥ x) i) =
        u.2.val τ * ((u.1.val : K) * x (rowPerm R τ i)) := by
      rw [← cornerProjection_val u.2.property, ← cornerProjection_val u.2.property,
        map_mul, project_action]
    have hx₁ : x (rowPerm R σ i) = 1 := by simp [x]
    have hx₂ : x (rowPerm R τ i) = 0 := by simp [x, hi]
    rw [hx₁, mul_one] at left
    rw [hx₂, mul_zero, mul_zero] at right
    apply t.1.val.isUnit.mul_right_cancel
    calc
      (t.2.val σ * u.2.val τ) * (t.1.val : K) =
          u.2.val τ * (t.2.val σ * (t.1.val : K)) := by ring
      _ = t.2.val σ * (u.2.val τ * ((actionMatrix R u *ᵥ x) i)) := by
        rw [← left, h]
        ring
      _ = 0 * (t.1.val : K) := by rw [right, mul_zero, zero_mul]
  refine Prod.ext hroot (Subtype.ext (funext fun σ => ?_))
  calc
    t.2.val σ = ∑ τ, t.2.val σ * u.2.val τ := by
      rw [← Finset.mul_sum, u.2.property.complete, mul_one]
    _ = t.2.val σ * u.2.val σ := Finset.sum_eq_single σ
      (fun τ _ hτσ => hcross σ τ hτσ.symm) (by simp)
    _ = ∑ τ, t.2.val τ * u.2.val σ := (Finset.sum_eq_single σ
      (fun τ _ hτσ => hcross τ σ hτσ) (by simp)).symm
    _ = u.2.val σ := by rw [← Finset.sum_mul, t.2.property.complete, one_mul]

end

section

variable {K : Type*} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
variable {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]

abbrev Partition (K : Type*) [CommRing K] :=
  {q : GraphAut R → K // CompleteOrthogonalIdempotents q}

/-- The partition supported by a single graph automorphism. -/
def pointPartition (τ : GraphAut R) : Partition R K := by
  classical
  refine ⟨fun σ => if σ = τ then 1 else 0, ?_⟩
  apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
  refine ⟨?_, by simp⟩
  intro σ σ' hσσ'
  by_cases h : σ = τ
  · subst σ
    simp [hσσ'.symm]
  · simp [h]

private def inversePartition (q : Partition R K) : Partition R K :=
  ⟨fun σ => q.val (σ⁻¹),
    ⟨⟨fun σ => q.property.idem (σ⁻¹), fun _ _ h => q.property.ortho (fun he => h (inv_injective he))⟩,
      (Equiv.sum_comp (Equiv.inv (GraphAut R)) q.val).trans q.property.complete⟩⟩

/-- The coefficient of υ in the convolution is the sum over σ τ = υ. -/
def convolution (q r : GraphAut R → K) (υ : GraphAut R) : K :=
  ∑ σ, q σ * r (σ⁻¹ * υ)

private theorem project_convolution (q : Partition R K) (r : GraphAut R → K)
    (σ υ : GraphAut R) :
    cornerProjection q.property σ (convolution R q.val r υ) =
      cornerProjection q.property σ (r (σ⁻¹ * υ)) := by
  apply Subtype.ext
  simp only [cornerProjection_val, convolution, Finset.mul_sum]
  rw [Finset.sum_eq_single σ]
  · rw [← mul_assoc, (q.property.idem σ).eq]
  · intro τ _ hτσ
    rw [← mul_assoc, q.property.ortho hτσ.symm, zero_mul]
  · simp

/-- Convolution preserves completeness and orthogonality. -/
private def convolve (q r : Partition R K) : Partition R K := by
  refine ⟨convolution R q.val r.val, CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩⟩
  · intro υ ω h
    apply q.property.ringEquivOfComm.injective
    funext σ
    let g := cornerProjection q.property σ
    change g (convolution R q.val r.val υ * convolution R q.val r.val ω) = g 0
    rw [map_mul]
    simp only [g, project_convolution]
    rw [← map_mul]
    rw [r.property.ortho (show σ⁻¹ * υ ≠ σ⁻¹ * ω from fun he => h (mul_left_cancel he))]
  · apply q.property.ringEquivOfComm.injective
    funext σ
    let g := cornerProjection q.property σ
    change g (∑ υ, convolution R q.val r.val υ) = g 1
    rw [map_sum]
    simp only [g, project_convolution]
    rw [← map_sum]
    change g (∑ υ, r.val ((Equiv.mulLeft (σ⁻¹)) υ)) = g 1
    rw [Equiv.sum_comp, r.property.complete]

private def identityParameters : Parameters R K m := (1, (pointPartition R 1))

private def inverseParameters (t : Parameters R K m) : Parameters R K m :=
  (t.1⁻¹, inversePartition R t.2)

private def mulParameters (t u : Parameters R K m) : Parameters R K m :=
  (t.1 * u.1, convolve R t.2 u.2)

private theorem convolve_inverse_left (q : Partition R K) :
    convolve R (inversePartition R q) q = (pointPartition R 1) := by
  classical
  apply Subtype.ext
  funext υ
  change (∑ σ, q.val (σ⁻¹) * q.val (σ⁻¹ * υ)) = if υ = 1 then 1 else 0
  by_cases h : υ = 1
  · subst υ
    simp only [mul_one, ↓reduceIte]
    simp_rw [fun σ => (q.property.idem (σ⁻¹)).eq]
    exact (Equiv.sum_comp (Equiv.inv (GraphAut R)) q.val).trans q.property.complete
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro σ _
    apply q.property.ortho
    intro he
    exact h (mul_left_cancel (he.symm.trans (mul_one _).symm))

private theorem convolve_inverse_right (q : Partition R K) :
    convolve R q (inversePartition R q) = (pointPartition R 1) := by
  have hs : inversePartition R (inversePartition R q) = q := by
    apply Subtype.ext
    funext σ
    change q.val (σ⁻¹⁻¹) = q.val σ
    rw [inv_inv]
  simpa only [hs] using convolve_inverse_left R (inversePartition R q)

private theorem inverse_mulParameters (t : Parameters R K m) :
    mulParameters R (inverseParameters R t) t = identityParameters R := by
  exact Prod.ext (inv_mul_cancel t.1) (convolve_inverse_left R t.2)

private theorem mul_inverseParameters (t : Parameters R K m) :
    mulParameters R t (inverseParameters R t) = identityParameters R := by
  exact Prod.ext (mul_inv_cancel t.1) (convolve_inverse_right R t.2)

private theorem actionMatrix_identity :
    actionMatrix R (identityParameters (K := K) (m := m) R) = 1 := by
  apply Matrix.mulVec_injective
  funext x i
  rw [action_mulVec, Matrix.one_mulVec]
  change (1 : K) * ∑ σ : GraphAut R, (if σ = 1 then 1 else 0) * x (rowPerm R σ i) = x i
  classical
  rw [one_mul, Finset.sum_eq_single 1]
  · have hi : rowPerm R (1 : GraphAut R) i = i := by cases i <;> rfl
    simp [hi]
  · intro σ _ hσ
    simp [hσ]
  · simp

/-- Matrix composition is the product of scalars and convolution of idempotents. -/
private theorem actionMatrix_mul (t u : Parameters R K m) :
    actionMatrix R (mulParameters R t u) = actionMatrix R t * actionMatrix R u := by
  apply Matrix.mulVec_injective
  funext x i
  rw [← Matrix.mulVec_mulVec, action_mulVec, action_mulVec]
  simp_rw [action_mulVec]
  change ((t.1.val : K) * (u.1.val : K)) *
      (∑ υ, convolution R t.2.val u.2.val υ * x (rowPerm R υ i)) =
    (t.1.val : K) * ∑ σ, t.2.val σ * ((u.1.val : K) *
      ∑ τ, u.2.val τ * x (rowPerm R τ (rowPerm R σ i)))
  simp_rw [mul_left_comm (t.2.val _) (u.1.val : K), ← Finset.mul_sum, mul_assoc]
  congr 2
  simp only [convolution, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)
    (fun υ => t.2.val σ * u.2.val (σ⁻¹ * υ) * x (rowPerm R υ i))]
  apply Finset.sum_congr rfl
  intro τ _
  change t.2.val σ * u.2.val (σ⁻¹ * (σ * τ)) * x (rowPerm R (σ * τ) i) = _
  rw [inv_mul_cancel_left, rowPerm_mul, mul_assoc]

end

section

variable {K : Type*} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
variable {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]

abbrev Automorphisms (K : Type*) [CommRing K] (m : ℕ) :=
  Aut (K := K) (A := Coordinates K V) (m := m) (graphProduct (K := K) R m)

def automorphismMatrix (f : Automorphisms R K m) : GraphMatrix K V :=
  LinearMap.toMatrix' f.val.toLinearMap

private theorem automorphismMatrix_mulVec (f : Automorphisms R K m) (x : Coordinates K V) :
    automorphismMatrix R f *ᵥ x = f.val x :=
  LinearMap.toMatrix'_mulVec _ _

theorem automorphismMatrix_injective : Injective (automorphismMatrix (K := K) (m := m) R) := by
  intro f g h
  apply Subtype.ext
  ext x i
  change f.val x i = g.val x i
  rw [← automorphismMatrix_mulVec R f, ← automorphismMatrix_mulVec R g, h]

theorem automorphismMatrix_one : automorphismMatrix R (1 : Automorphisms R K m) = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [automorphismMatrix_mulVec, Matrix.one_mulVec]
  rfl

theorem automorphismMatrix_mul (f g : Automorphisms R K m) :
    automorphismMatrix R (f * g) = automorphismMatrix R f * automorphismMatrix R g := by
  apply Matrix.mulVec_injective
  funext x
  rw [automorphismMatrix_mulVec, ← Matrix.mulVec_mulVec, automorphismMatrix_mulVec,
    automorphismMatrix_mulVec]
  rfl

private theorem automorphismMatrix_preserves (f : Automorphisms R K m) :
    Preserves (m := m) R (automorphismMatrix R f) := by
  intro x
  simpa only [toLin_natural, automorphismMatrix_mulVec, Function.comp_def] using f.property x

/-- The actual linear automorphism constructed from the scalar and the partition. -/
def actionAut (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v) (t : Parameters R K m) :
    Automorphisms R K m := by
  have hl : actionMatrix R (inverseParameters R t) * actionMatrix R t = 1 := by
    rw [← actionMatrix_mul, inverse_mulParameters, actionMatrix_identity]
  have hr : actionMatrix R t * actionMatrix R (inverseParameters R t) = 1 := by
    rw [← actionMatrix_mul, mul_inverseParameters, actionMatrix_identity]
  refine ⟨Matrix.toLin'OfInv hl hr, ?_⟩
  intro x
  change Matrix.toLin' (actionMatrix R t) (graphProduct R m x) =
    graphProduct R m (fun k => Matrix.toLin' (actionMatrix R t) (x k))
  simpa only [Matrix.toLin'_apply, toLin_natural, Function.comp_def] using
    action_preserves R hm hR t x

theorem actionAut_matrix (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v) (t : Parameters R K m) :
    automorphismMatrix R (actionAut R hm hR t) = actionMatrix R t := by
  change LinearMap.toMatrix' (Matrix.toLin' (actionMatrix R t)) = actionMatrix R t
  exact LinearMap.toMatrix'_toLin' _

theorem actionAut_apply (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v) (t : Parameters R K m)
    (x : Coordinates K V) (i : V ⊕ V) :
    (actionAut R hm hR t).val x i =
      (t.1.val : K) * ∑ σ, t.2.val σ * x (rowPerm R σ i) := by
  rw [← automorphismMatrix_mulVec R (actionAut R hm hR t), actionAut_matrix, action_mulVec]

/-- Existence and uniqueness for actual linear automorphisms. -/
def automorphismEquiv [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
    (hc : ∀ v w, Relation.ReflTransGen R v w) :
    Parameters R K m ≃ Automorphisms R K m :=
  Equiv.ofBijective (actionAut R hm hR) (by
    constructor
    · intro t u h
      exact action_injective R (by simpa only [actionAut_matrix] using congrArg (automorphismMatrix R) h)
    · intro f
      have hAB : automorphismMatrix R f * automorphismMatrix R f⁻¹ = 1 := by
        rw [← automorphismMatrix_mul, mul_inv_cancel, automorphismMatrix_one]
      obtain ⟨t, ht, _, _⟩ := assemble R hm hR hc hAB (automorphismMatrix_preserves R f)
        (Classical.choice inferInstance)
      refine ⟨t, automorphismMatrix_injective R ?_⟩
      rw [actionAut_matrix, ht])

private theorem actionAut_mul (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v) (t u : Parameters R K m) :
    actionAut R hm hR (mulParameters R t u) =
      actionAut R hm hR t * actionAut R hm hR u := by
  apply automorphismMatrix_injective R
  rw [automorphismMatrix_mul, actionAut_matrix, actionAut_matrix, actionAut_matrix, actionMatrix_mul]

/-- The group on the classified pairs. Its multiplication is the scalar product
and the idempotent convolution, as proved in `parameter_mul`. -/
@[instance_reducible]
def parameterGroup [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
    (hc : ∀ v w, Relation.ReflTransGen R v w) : Group (Parameters R K m) :=
  (automorphismEquiv (K := K) R hm hR hc).group

section Group

variable [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
  (hc : ∀ v w, Relation.ReflTransGen R v w)

def automorphismMulEquiv :
    letI := parameterGroup (K := K) R hm hR hc
    Parameters R K m ≃* Automorphisms R K m := by
  letI := parameterGroup (K := K) R hm hR hc
  exact { toEquiv := automorphismEquiv R hm hR hc
          map_mul' := fun _ _ => (automorphismEquiv R hm hR hc).apply_symm_apply _ }

theorem parameter_mul (t u : Parameters R K m) :
    letI := parameterGroup (K := K) R hm hR hc
    t * u = mulParameters R t u := by
  let := parameterGroup (K := K) R hm hR hc
  apply (automorphismEquiv R hm hR hc).injective
  change automorphismMulEquiv R hm hR hc (t * u) = actionAut R hm hR (mulParameters R t u)
  rw [map_mul, actionAut_mul]
  rfl

end Group

end

section FieldSpecialization

universe v

variable {V : Type v} [Fintype V] [DecidableEq V] {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]
variable [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
  (hc : ∀ v w, Relation.ReflTransGen R v w)

/-- The construction specializes to the given field construction. -/
private theorem graphProduct_field {F : Type*} [Field F] :
    graphProduct (K := F) R m =
      PairedDigraphEvolutionAlgebra.graphProduct (K := F) R m := rfl

/-- The exact field specialization, including the action of each scalar and graph permutation. -/
def fieldSpecialization {F : Type*} [Field F] :
    { e : Automorphisms R F m ≃* PairedDigraphEvolutionAlgebra.Aut
        (PairedDigraphEvolutionAlgebra.graphProduct (K := F) R m) //
      ∀ (ζ : rootsOfUnity (m - 1) F) (σ : GraphAut R),
        e (actionAut R hm hR (ζ, pointPartition R σ)) =
          (PairedDigraphEvolutionAlgebra.automorphismMulEquiv R hm hR hc).val (ζ, σ) } := by
  let e : Automorphisms R F m ≃* PairedDigraphEvolutionAlgebra.Aut
      (PairedDigraphEvolutionAlgebra.graphProduct (K := F) R m) := by
    unfold Automorphisms
    rw [graphProduct_field]
    exact MulEquiv.refl _
  refine ⟨e, ?_⟩
  intro ζ σ
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  change (actionAut R hm hR (ζ, pointPartition R σ)).val x i =
    ((PairedDigraphEvolutionAlgebra.automorphismMulEquiv R hm hR hc).val (ζ, σ)).val x i
  rw [actionAut_apply,
    (PairedDigraphEvolutionAlgebra.automorphismMulEquiv R hm hR hc).property.1]
  congr 1
  rw [Finset.sum_eq_single σ]
  · simp [pointPartition, rowPerm]
  · intro τ _ ht
    simp [pointPartition, ht]
  · simp


end FieldSpecialization

end D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints
