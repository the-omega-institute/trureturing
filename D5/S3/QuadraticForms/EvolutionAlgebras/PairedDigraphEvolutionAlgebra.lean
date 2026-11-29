/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A paired digraph gives a simple perfect m-ary evolution algebra with an explicit field-valued automorphism group. -/

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.Ring
import D5.S3.FiniteGroups.SuccessorQuotient
import OmegaBuild.Commands

/-!
# The paired digraph m-ary evolution algebra

On the two copies of each vertex, the constant products are
`e_v + f_v + ∑_{v → w} e_w` and `e_v`, respectively. The full group of
product-preserving linear equivalences over a field is given by simultaneous
vertex permutations and common scalar roots of unity.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra

open scoped BigOperators
open Function

section Diagonal

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {m : ℕ}

/-- The multilinear product specified by its constant basis products. -/
def diagonal (b : Module.Basis ι K A) (c : ι → A) (m : ℕ) :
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
def Aut (μ : MultilinearMap K (fun _ : Fin m => A) A) :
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

/-- An automorphism of a diagonal product with independent constant products
is monomial over any field. The permutation sends input indices to output indices. -/
theorem monomial (hm : 2 ≤ m) (b : Module.Basis ι K A) (c : ι → A)
    (hc : LinearIndependent K c) (f : Aut (diagonal b c m)) :
    ∃ (p : Equiv.Perm ι) (a : ι → K), (∀ i, a i ≠ 0) ∧
      ∀ i, f.val (b i) = a i • b (p i) := by
  classical
  let pentry (r i : ι) := b.equivFun (f.val (b i)) r
  have row_unique (r : ι) {i j : ι} (hi : pentry r i ≠ 0) (hj : pentry r j ≠ 0) :
      i = j := by
    by_contra hij
    let k₀ : Fin m := ⟨0, by omega⟩
    let k₁ : Fin m := ⟨1, by omega⟩
    have h₁₀ : k₁ ≠ k₀ := by
      intro h
      cases congrArg Fin.val h
    let t (k : Fin m) := if k = k₀ then i else j
    have ht : ∃ k l, t k ≠ t l := ⟨k₀, k₁, by simpa [t, h₁₀]⟩
    have hf := f.property (b ∘ t)
    change f.val (diagonal b c m (b ∘ t)) =
      diagonal b c m (f.val ∘ (b ∘ t)) at hf
    rw [diagonal_mixed b c t ht, map_zero, diagonal_apply] at hf
    have hcoef := (Fintype.linearIndependent_iff.mp hc) _ hf.symm r
    have hn : (∏ k : Fin m, pentry r (t k)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k _
      by_cases hk : k = k₀
      · simpa [t, hk] using hi
      · simpa [t, hk] using hj
    exact hn hcoef
  have row_exists (r : ι) : ∃ i, pentry r i ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : (b.coord r).comp f.val.toLinearMap = 0 := by
      apply b.ext
      intro i
      simpa [pentry, Module.Basis.coord_apply, Module.Basis.equivFun_apply] using h i
    obtain ⟨x, hx⟩ := f.val.surjective (b r)
    have hz := LinearMap.congr_fun hzero x
    change b.coord r (f.val x) = 0 at hz
    simp [hx] at hz
  have col_exists (i : ι) : ∃ r, pentry r i ≠ 0 := by
    by_contra h
    push Not at h
    have hz : b.equivFun (f.val (b i)) = b.equivFun 0 := by
      ext r
      simpa [pentry] using h r
    have hz' : f.val (b i) = f.val 0 := by
      simpa using b.equivFun.injective hz
    exact b.linearIndependent.ne_zero i (f.val.injective hz')
  let row (r : ι) := Classical.choose (row_exists r)
  have hrow (r : ι) : pentry r (row r) ≠ 0 := Classical.choose_spec (row_exists r)
  have hs : Surjective row := by
    intro i
    obtain ⟨r, hr⟩ := col_exists i
    exact ⟨r, row_unique r (hrow r) hr⟩
  let q : Equiv.Perm ι := Equiv.ofBijective row ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  have hq (r : ι) : q r = row r := rfl
  refine ⟨q.symm, fun i => pentry (q.symm i) i, ?_, ?_⟩
  · intro i
    simpa only [← hq, q.apply_symm_apply] using hrow (q.symm i)
  · intro i
    apply b.equivFun.injective
    ext r
    change pentry r i = b.equivFun (pentry (q.symm i) i • b (q.symm i)) r
    by_cases hr : r = q.symm i
    · subst r
      simp
    · have hz : pentry r i = 0 := by
        by_contra hne
        apply hr
        apply q.injective
        rw [q.apply_symm_apply, hq]
        exact row_unique r (hrow r) hne
      simp [hz, Ne.symm hr]

end Diagonal

section MonomialCoefficients

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {m : ℕ}

private theorem monomial_coord (b : Module.Basis ι K A) (f : A ≃ₗ[K] A)
    (p : Equiv.Perm ι) (a : ι → K) (h : ∀ i, f (b i) = a i • b (p i))
    (x : A) (j : ι) :
    b.equivFun (f x) (p j) = a j * b.equivFun x j := by
  classical
  conv_lhs => rw [← b.sum_equivFun x]
  simp only [map_sum, map_smul, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    b.equivFun_self, p.injective.eq_iff]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i _ hij
    simp [hij]
  · simp

private theorem monomial_structure_eq (hm : 0 < m) (b : Module.Basis ι K A) (c : ι → A)
    (f : Aut (diagonal b c m)) (p : Equiv.Perm ι) (a : ι → K)
    (h : ∀ i, f.val (b i) = a i • b (p i)) (i j : ι) :
    a j * b.equivFun (c i) j = a i ^ m * b.equivFun (c (p i)) (p j) := by
  have hf := f.property (fun _ => b i)
  change f.val (diagonal b c m (fun _ => b i)) =
    diagonal b c m (fun _ => f.val (b i)) at hf
  rw [diagonal_basis hm, h i, MultilinearMap.map_smul_univ, diagonal_basis hm] at hf
  have hcoord := congr_fun (congrArg b.equivFun hf) (p j)
  simpa [monomial_coord b f.val p a h, Finset.prod_const] using hcoord

end MonomialCoefficients

section Graph

variable {m : ℕ}
variable {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

/-- The two tagged copies are the (e_v) and (f_v) coordinate families. -/
abbrev Coordinates (K V : Type*) := (V ⊕ V) → K

abbrev naturalBasis : Module.Basis (V ⊕ V) K (Coordinates K V) := Pi.basisFun K _

/-- The incoming-coordinate form of the adjacency operator. -/
private def adjacency (x : Coordinates K V) (w : V) : K :=
  ∑ v, if R v w then x (Sum.inl v) else 0

/-- The block operator sends `(x, y)` to `((I + N)x + y, x)`.
Its inverse sends `(u, v)` to `(v, u - (I + N)v)`. -/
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

/-- The paired digraph multiplication with `m` slots. -/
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

/-- The support of the specified constant products in the paired natural basis. -/
private def Support (i j : V ⊕ V) : Prop :=
  match i, j with
  | .inl v, .inl w => v = w ∨ R v w
  | .inl v, .inr w => v = w
  | .inr v, .inl w => v = w
  | .inr _, .inr _ => False

private instance : DecidableRel (Support R) := fun i j =>
  match i, j with
  | .inl _, .inl _ => inferInstanceAs (Decidable (_ ∨ _))
  | .inl _, .inr _ => inferInstanceAs (Decidable (_ = _))
  | .inr _, .inl _ => inferInstanceAs (Decidable (_ = _))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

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

theorem graphProduct_e (hm : 0 < m) (v : V) :
    graphProduct (K := K) R m (fun _ => naturalBasis (.inl v)) =
      naturalBasis (.inl v) + naturalBasis (.inr v) +
        ∑ w ∈ Finset.univ.filter (R v), naturalBasis (.inl w) := by
  rw [graphProduct, diagonal_basis hm]
  funext i
  cases i with
  | inl u =>
    simp only [productBasis_ee, Pi.add_apply, Finset.sum_apply, naturalBasis_apply,
      Sum.inl.injEq, Sum.inr_ne_inl, ↓reduceIte, add_zero]
    rw [Finset.sum_ite_eq' _ _ (fun _ => (1 : K))]
    simp
  | inr u =>
    simp only [productBasis_ef, Pi.add_apply, Finset.sum_apply, naturalBasis_apply,
      Sum.inl_ne_inr, Sum.inr.injEq, ite_false, Finset.sum_const_zero, zero_add, add_zero]

theorem graphProduct_f (hm : 0 < m) (v : V) :
    graphProduct (K := K) R m (fun _ => naturalBasis (.inr v)) =
      naturalBasis (.inl v) := by
  rw [graphProduct, diagonal_basis hm]
  funext i
  cases i <;> simp

omit [DecidableEq V] in
theorem perfect (hm : 0 < m) :
    Submodule.span K (Set.range (graphProduct (K := K) R m)) = ⊤ := by
  let b := productBasis (K := K) R
  have h : Set.range b ⊆ Set.range (graphProduct (K := K) R m) := by
    rintro x ⟨i, hi⟩
    refine ⟨fun _ => naturalBasis (K := K) i, ?_⟩
    exact (diagonal_basis hm (naturalBasis (K := K)) b i).trans hi
  exact top_unique (b.span_eq ▸ Submodule.span_mono (R := K) h)

/-- The graph group consists of all vertex permutations preserving the directed relation. -/
abbrev GraphAut := D5.S3.FiniteGroups.SuccessorQuotient.relationAut R

/-- A graph automorphism permutes the two basis families by the same vertex permutation. -/
def pairedPerm (σ : Equiv.Perm V) : Equiv.Perm (V ⊕ V) := Equiv.sumCongr σ σ

omit [Fintype V] [DecidableEq V] [DecidableRel R] in
private theorem pairedPerm_support (σ : GraphAut R) (i j : V ⊕ V) :
    Support R (pairedPerm σ.val i) (pairedPerm σ.val j) ↔ Support R i j := by
  have h (v w : V) : R (σ.val v) (σ.val w) ↔ R v w := σ.property v w
  cases i <;> cases j <;>
    simp [Support, pairedPerm, σ.val.injective.eq_iff, h]

omit [DecidableRel R] in
private theorem paired_of_support (p : Equiv.Perm (V ⊕ V))
    (hp : ∀ i j, Support R (p i) (p j) ↔ Support R i j)
    (hR : ∀ v, ¬ R v v) :
    ∃ σ : GraphAut R, p = pairedPerm σ.val := by
  classical
  have eImage (v : V) : ∃ w, p (.inl v) = .inl w := by
    have h := (hp (.inl v) (.inl v)).2 (by simp [Support])
    cases hval : p (.inl v) with
    | inl w => exact ⟨w, rfl⟩
    | inr w => simp [hval, Support] at h
  have fImage (v : V) : ∃ w, p (.inr v) = .inr w := by
    cases hval : p (.inr v) with
    | inl w =>
      have h := (hp (.inr v) (.inr v)).1 (by simp [hval, Support])
      exact False.elim h
    | inr w => exact ⟨w, rfl⟩
  let g (v : V) := Classical.choose (eImage v)
  have hg (v : V) : p (.inl v) = .inl (g v) := Classical.choose_spec (eImage v)
  have gi : Injective g := by
    intro v w h
    apply Sum.inl_injective (β := V)
    apply p.injective
    rw [hg, hg, h]
  let σ : Equiv.Perm V := Equiv.ofBijective g ⟨gi, Finite.injective_iff_surjective.mp gi⟩
  have hσ (v : V) : σ v = g v := rfl
  have hGraph (v w : V) : R (σ v) (σ w) ↔ R v w := by
    by_cases h : v = w
    · subst w
      simp [hR]
    · have h' : σ v ≠ σ w := fun hσvw => h (σ.injective hσvw)
      have hh := hp (.inl v) (.inl w)
      rw [hg, hg, ← hσ, ← hσ] at hh
      simpa [Support, h, h'] using hh
  refine ⟨⟨σ, hGraph⟩, Equiv.ext ?_⟩
  intro i
  cases i with
  | inl v => exact hg v
  | inr v =>
    obtain ⟨w, hw⟩ := fImage v
    have hh := (hp (.inl v) (.inr v)).2 (by simp [Support])
    rw [hg, hw] at hh
    change g v = w at hh
    exact hw.trans (congrArg Sum.inr hh.symm)

/-- Classification of each actual linear automorphism on the paired natural basis. -/
private theorem classify [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
    (hc : ∀ v w, Relation.ReflTransGen R v w)
    (f : Aut (graphProduct (K := K) R m)) :
    ∃ (ζ : rootsOfUnity (m - 1) K) (σ : GraphAut R),
      ∀ i, f.val (naturalBasis i) =
        ((ζ.val : Kˣ) : K) • naturalBasis (K := K) (pairedPerm σ.val i) := by
  obtain ⟨p, a, ha, h⟩ :=
    monomial (K := K) hm (naturalBasis (K := K)) (productBasis (K := K) R)
      (productBasis (K := K) R).linearIndependent f
  have heq (i j : V ⊕ V) :
      a j * (if Support R i j then 1 else 0) =
      a i ^ m * (if Support R (p i) (p j) then 1 else 0) := by
    have hh := monomial_structure_eq (K := K) (by omega : 0 < m) (naturalBasis (K := K))
      (productBasis (K := K) R) f p a h i j
    simp only [naturalBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
      productBasis_coeff R hR] at hh
    exact hh
  have hSupport (i j : V ⊕ V) : Support R (p i) (p j) ↔ Support R i j := by
    by_cases hij : Support R i j <;> by_cases hpij : Support R (p i) (p j)
    · simp [hij, hpij]
    · exact False.elim (ha j (by simpa [hij, hpij] using heq i j))
    · exact False.elim (pow_ne_zero m (ha i) (by simpa [hij, hpij] using (heq i j).symm))
    · simp [hij, hpij]
  have hweight {i j : V ⊕ V} (hij : Support R i j) : a j = a i ^ m := by
    simpa only [ite_eq_left hij, ite_eq_left ((hSupport i j).2 hij), mul_one] using heq i j
  have hself (v : V) : a (.inl v) = a (.inl v) ^ m := hweight (Or.inl rfl)
  have hpair (v : V) : a (.inr v) = a (.inl v) :=
    (hweight (i := .inl v) (j := .inr v) rfl).trans (hself v).symm
  have hstep {v w : V} (h : R v w) : a (.inl w) = a (.inl v) :=
    (hweight (i := .inl v) (j := .inl w) (Or.inr h)).trans (hself v).symm
  let v₀ : V := Classical.choice inferInstance
  have hcommon (w : V) : a (.inl w) = a (.inl v₀) := by
    induction hc v₀ w with
    | refl => rfl
    | tail _ hRvw ih => exact (hstep hRvw).trans ih
  have hz : a (.inl v₀) ^ (m - 1) = 1 := by
    apply mul_right_cancel₀ (ha (.inl v₀))
    rw [← pow_succ, show m - 1 + 1 = m by omega, one_mul, ← hself]
  let ζ : rootsOfUnity (m - 1) K :=
    ⟨Units.mk0 _ (ha (.inl v₀)), (mem_rootsOfUnity' _ _).2 hz⟩
  obtain ⟨σ, hp⟩ := paired_of_support R p hSupport hR
  refine ⟨ζ, σ, ?_⟩
  intro i
  rw [h, hp]
  change a i • naturalBasis (K := K) (pairedPerm σ.val i) =
    a (.inl v₀) • naturalBasis (K := K) (pairedPerm σ.val i)
  congr 1
  cases i with
  | inl v => exact hcommon v
  | inr v => exact (hpair v).trans (hcommon v)

/-- The scalar action composed with the simultaneous graph permutation. -/
private def actionLinear (ζ : rootsOfUnity (m - 1) K) (σ : GraphAut R) :
    Coordinates K V ≃ₗ[K] Coordinates K V :=
  (LinearEquiv.funCongrLeft K K (pairedPerm σ.val).symm).trans (LinearEquiv.smulOfUnit ζ.val)

omit [Fintype V] [DecidableEq V] [DecidableRel R] in
private theorem actionLinear_apply (ζ : rootsOfUnity (m - 1) K) (σ : GraphAut R)
    (x : Coordinates K V) (j : V ⊕ V) :
    actionLinear R ζ σ x j = (ζ.val : K) * x ((pairedPerm σ.val).symm j) := rfl

omit [DecidableRel R] in
private theorem actionLinear_basis (ζ : rootsOfUnity (m - 1) K) (σ : GraphAut R)
    (i : V ⊕ V) :
    actionLinear R ζ σ (naturalBasis (K := K) i) =
      (ζ.val : K) • naturalBasis (K := K) (pairedPerm σ.val i) := by
  funext j
  let p := pairedPerm σ.val
  have he : i = (pairedPerm σ.val).symm j ↔ pairedPerm σ.val i = j := by
    change i = p.symm j ↔ p i = j
    constructor
    · intro h
      simp [h]
    · intro h
      rw [← h, p.symm_apply_apply]
  simp only [actionLinear_apply, naturalBasis_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : p i = j
  · rw [ite_eq_left (he.mpr h), ite_eq_left h]
  · rw [ite_eq_right (he.not.mpr h), ite_eq_right h]

omit [DecidableEq V] in
private theorem graphProduct_apply (x : Fin m → Coordinates K V) (j : V ⊕ V) :
    graphProduct R m x j = ∑ i, (∏ k, x k i) * productBasis (K := K) R i j := by
  simp only [graphProduct, diagonal_apply, naturalBasis, Pi.basisFun_equivFun,
    LinearEquiv.refl_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem actionLinear_preserves (hm : 0 < m) (hR : ∀ v, ¬ R v v)
    (ζ : rootsOfUnity (m - 1) K) (σ : GraphAut R) :
    actionLinear R ζ σ ∈ Aut (graphProduct (K := K) R m) := by
  let p := pairedPerm σ.val
  let a : K := ζ.val
  have ha : a ^ m = a := by
    have hz : a ^ (m - 1) = 1 := (mem_rootsOfUnity' _ _).1 ζ.property
    calc
      a ^ m = a ^ (m - 1) * a := by nth_rw 1 [show m = m - 1 + 1 by omega]; rw [pow_succ]
      _ = a := by rw [hz, one_mul]
  have hcoeff (i j : V ⊕ V) :
      productBasis (K := K) R (p i) (p j) = productBasis (K := K) R i j := by
    simp only [productBasis_coeff R hR, p, pairedPerm_support]
  intro x
  funext j
  obtain ⟨j, rfl⟩ := p.surjective j
  change a * graphProduct R m x (p.symm (p j)) =
    graphProduct R m (fun k => actionLinear R ζ σ (x k)) (p j)
  rw [p.symm_apply_apply, graphProduct_apply, graphProduct_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp p (fun i =>
    (∏ k, actionLinear R ζ σ (x k) i) * productBasis (K := K) R i (p j))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [actionLinear_apply]
  change a * ((∏ k, x k i) * productBasis (K := K) R i j) =
    (∏ k, a * x k (p.symm (p i))) * productBasis (K := K) R (p i) (p j)
  simp only [p.symm_apply_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ha, hcoeff, mul_assoc]

omit [Fintype V] [DecidableEq V] in
private theorem pairedPerm_one :
    pairedPerm (1 : Equiv.Perm V) = 1 := by
  ext i
  cases i <;> rfl

omit [Fintype V] [DecidableEq V] in
private theorem pairedPerm_mul (σ τ : Equiv.Perm V) :
    pairedPerm (σ * τ) = pairedPerm σ * pairedPerm τ := by
  ext i
  cases i <;> rfl

/-- The homomorphism from the direct product induced by the two actual actions. -/
private def actionHom (hm : 0 < m) (hR : ∀ v, ¬ R v v) :
    (rootsOfUnity (m - 1) K × GraphAut R) →*
      Aut (graphProduct (K := K) R m) where
  toFun z := ⟨actionLinear R z.1 z.2, actionLinear_preserves R hm hR z.1 z.2⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    funext i
    change actionLinear R 1 1 x i = x i
    rw [actionLinear_apply]
    change (1 : K) * x ((pairedPerm (1 : Equiv.Perm V)).symm i) = x i
    rw [pairedPerm_one]
    exact one_mul _
  map_mul' z w := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    funext i
    change actionLinear R (z.1 * w.1) (z.2 * w.2) x i =
      actionLinear R z.1 z.2 (actionLinear R w.1 w.2 x) i
    simp only [actionLinear_apply, Subgroup.coe_mul, Units.val_mul, pairedPerm_mul]
    rw [mul_assoc]
    rfl

private theorem actionHom_injective [Nonempty V] (hm : 0 < m) (hR : ∀ v, ¬ R v v) :
    Injective (actionHom R hm hR (K := K)) := by
  intro z w h
  have hBasis (i : V ⊕ V) :
      (z.1.val : K) • naturalBasis (K := K) (pairedPerm z.2.val i) =
       (w.1.val : K) • naturalBasis (K := K) (pairedPerm w.2.val i) := by
    have hi := congrArg (fun f : Aut (graphProduct (K := K) R m) => f.val
      (naturalBasis (K := K) i)) h
    change actionLinear R z.1 z.2 (naturalBasis i) =
      actionLinear R w.1 w.2 (naturalBasis i) at hi
    simpa only [actionLinear_basis] using hi
  have hp (i : V ⊕ V) : pairedPerm w.2.val i = pairedPerm z.2.val i := by
    by_contra hne
    have hi := congr_fun (hBasis i) (pairedPerm z.2.val i)
    simp only [Pi.smul_apply, smul_eq_mul, naturalBasis_apply, ite_true,
      ite_eq_right hne, mul_one, mul_zero] at hi
    exact z.1.val.ne_zero hi
  have hζ : z.1 = w.1 := by
    let v₀ : V := Classical.choice inferInstance
    let i : V ⊕ V := .inl v₀
    apply Subtype.ext
    apply Units.ext
    have hi := congr_fun (hBasis i) (pairedPerm z.2.val i)
    simpa only [Pi.smul_apply, smul_eq_mul, naturalBasis_apply, hp i, ite_true, mul_one]
      using hi
  have hσ : z.2 = w.2 := by
    apply Subtype.ext
    apply Equiv.ext
    intro v
    exact (Sum.inl.inj (hp (.inl v))).symm
  exact Prod.ext hζ hσ

/-- The multiplicative equivalence onto the full automorphism group, together
with its action in coordinates and on both families of natural basis vectors. -/
def automorphismMulEquiv [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
    (hc : ∀ v w, Relation.ReflTransGen R v w) :
    { e : (rootsOfUnity (m - 1) K × GraphAut R) ≃* Aut (graphProduct (K := K) R m) //
      (∀ (ζ : rootsOfUnity (m - 1) K) (σ : GraphAut R) (x : Coordinates K V) (j : V ⊕ V),
        (e (ζ, σ)).val x j = (ζ.val : K) * x ((pairedPerm σ.val).symm j)) ∧
      (∀ (ζ : rootsOfUnity (m - 1) K) (σ : GraphAut R) (i : V ⊕ V),
        (e (ζ, σ)).val (naturalBasis (K := K) i) =
          (ζ.val : K) • naturalBasis (K := K) (pairedPerm σ.val i)) } := by
  have hm₀ : 0 < m := by omega
  have hsurj : Surjective (actionHom R hm₀ hR (K := K)) := by
    intro f
    obtain ⟨ζ, σ, h⟩ := classify R hm hR hc f
    refine ⟨(ζ, σ), Subtype.ext ?_⟩
    apply LinearEquiv.toLinearMap_injective
    apply (naturalBasis (K := K) (V := V)).ext
    intro i
    change actionLinear R ζ σ (naturalBasis i) = f.val (naturalBasis i)
    exact (actionLinear_basis R ζ σ i).trans (h i).symm
  refine ⟨MulEquiv.ofBijective (actionHom R hm₀ hR)
    ⟨actionHom_injective R hm₀ hR, hsurj⟩, ?_, ?_⟩
  · exact actionLinear_apply R
  · exact actionLinear_basis R

omit [DecidableEq V] in
theorem graphProduct_mixed (t : Fin m → V ⊕ V) (ht : ∃ k l, t k ≠ t l) :
    graphProduct (K := K) R m (naturalBasis ∘ t) = 0 :=
  diagonal_mixed (naturalBasis (K := K)) (productBasis (K := K) R) t ht

omit [DecidableEq V] in
theorem graphProduct_symmetric (σ : Equiv.Perm (Fin m)) (x : Fin m → Coordinates K V) :
    graphProduct R m (x ∘ σ) = graphProduct R m x := by
  funext j
  simp only [graphProduct_apply, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Equiv.prod_comp σ (fun k => x k i)]

/-- An ideal is a linear subspace absorbing every product with a slot in the subspace. -/
def IsIdeal (m : ℕ) (I : Submodule K (Coordinates K V)) : Prop :=
  ∀ x : Fin m → Coordinates K V, (∃ k, x k ∈ I) → graphProduct R m x ∈ I

/-- An m-ary algebra is simple when it has nonzero product span and only trivial ideals. -/
def IsSimple (m : ℕ) : Prop :=
  Submodule.span K (Set.range (graphProduct (K := K) R m)) ≠ ⊥ ∧
  ∀ I : Submodule K (Coordinates K V), IsIdeal R m I → I = ⊥ ∨ I = ⊤

private theorem graphProduct_isolate (hm : 2 ≤ m) (x : Coordinates K V) (i : V ⊕ V) :
    graphProduct R m (fun k => if k = ⟨0, by omega⟩ then x
      else naturalBasis (K := K) i) = x i • productBasis (K := K) R i := by
  let k₀ : Fin m := ⟨0, by omega⟩
  let k₁ : Fin m := ⟨1, by omega⟩
  have h₁₀ : k₁ ≠ k₀ := by
    intro h
    cases congrArg Fin.val h
  funext j
  change graphProduct R m (fun k => if k = k₀ then x
    else naturalBasis (K := K) i) j = _
  rw [graphProduct_apply, Finset.sum_eq_single i]
  · have hprod :
        (∏ k : Fin m, (if k = k₀ then x else naturalBasis (K := K) i) i) = x i := by
      rw [Finset.prod_eq_single k₀]
      · rw [ite_eq_left rfl]
      · intro k _ hk
        simp only [ite_eq_right hk, naturalBasis_apply, ite_true]
      · simp
    rw [hprod]
    rfl
  · intro r _ hr
    have hzero : (if k₁ = k₀ then x else naturalBasis (K := K) i) r = 0 := by
      simp only [ite_eq_right h₁₀, naturalBasis_apply, ite_eq_right (Ne.symm hr)]
    rw [Finset.prod_eq_zero (Finset.mem_univ k₁) hzero, zero_mul]
  · simp

/-- Strong connectivity of the original digraph makes the paired algebra simple. -/
theorem simple [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
    (hc : ∀ v w, Relation.ReflTransGen R v w) : IsSimple (K := K) R m := by
  refine ⟨?_, ?_⟩
  · rw [perfect R (by omega : 0 < m)]
    have : Nonempty (V ⊕ V) := ⟨.inl (Classical.choice inferInstance)⟩
    exact top_ne_bot
  intro I hI
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hx, hxn⟩ := I.ne_bot_iff.mp hbot
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hxn (funext h)
  have isolate {y : Coordinates K V} (hy : y ∈ I) {j : V ⊕ V} (hj : y j ≠ 0) :
      productBasis (K := K) R j ∈ I := by
    let k₀ : Fin m := ⟨0, by omega⟩
    let t (k : Fin m) := if k = k₀ then y else naturalBasis (K := K) j
    have hmem : graphProduct R m t ∈ I := hI t ⟨k₀, by simpa [t] using hy⟩
    change graphProduct R m (fun k => if k = k₀ then y
      else naturalBasis (K := K) j) ∈ I at hmem
    rw [graphProduct_isolate R hm y j] at hmem
    exact (I.smul_mem_iff hj).mp hmem
  have step {i j : V ⊕ V} (hij : Support R i j)
      (h : productBasis (K := K) R i ∈ I) : productBasis (K := K) R j ∈ I :=
    isolate h (by rw [productBasis_coeff R hR, ite_eq_left hij]; exact one_ne_zero)
  obtain ⟨v, hv⟩ : ∃ v, productBasis (K := K) R (.inl v) ∈ I := by
    cases i with
    | inl v => exact ⟨v, isolate hx hi⟩
    | inr v => exact ⟨v, step (i := .inr v) (j := .inl v) rfl (isolate hx hi)⟩
  have allE (w : V) : productBasis (K := K) R (.inl w) ∈ I := by
    induction hc v w with
    | refl => exact hv
    | @tail u w _ huw ih => exact step (i := .inl u) (j := .inl w) (Or.inr huw) ih
  have all (j : V ⊕ V) : productBasis (K := K) R j ∈ I := by
    cases j with
    | inl w => exact allE w
    | inr w => exact step (i := .inl w) (j := .inr w) rfl (allE w)
  apply top_unique
  have hs := (productBasis (K := K) R).span_eq
  rw [← hs]
  exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact all j)

end Graph

end D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra
