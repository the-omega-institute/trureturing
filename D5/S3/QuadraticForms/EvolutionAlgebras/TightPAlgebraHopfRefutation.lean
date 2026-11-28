/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.claim; result=D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.result; claim=D5/S3/QuadraticForms/EvolutionAlgebras/TightPAlgebraHopfRefutation.claim
   digest: Five coordinate idempotents over F2 refute the tight p-algebra Hopf identification. -/

module

import OmegaBuild.Commands
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! For Question 38 of the evolution algebra survey, the coordinate algebra over
ZMod 2 in dimension five separates tight universal p-algebras from Hopf algebras
representing the full automorphism functor. The obstruction uses the tight
property of Definition 3.2 and the four-coefficient product of Section 4. -/

compile_only_with_mathlib

namespace D5.S3.QuadraticForms.EvolutionAlgebras.TightPAlgebraHopfRefutation

open scoped BigOperators TensorProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

section Tight

universe u

variable {K : Type} [Field K]
variable {A : Type} [NonUnitalNonAssocRing A] [Module K A]

section Product

variable {B : Type u} [NonUnitalCommRing B] [Module K B]

/-- An involution of a commutative algebra, with the underlying multiplication. -/
public structure Involution (K : Type) (B : Type u) [Field K] [NonUnitalCommRing B]
    [Module K B] where
  hom : B →ₙₐ[K] B
  involutive : Function.Involutive hom

/-- The ordered four-term product associated to the coefficients p. -/
@[expose] public def pProduct (p : Fin 4 → K) (s : Involution K B) (x y : B) : B :=
  p 0 • (x * y) + p 1 • (x * s.hom y) +
    p 2 • (s.hom x * y) + p 3 • (s.hom x * s.hom y)

/-- A linear map represents multiplication by the specified p-product. -/
@[expose] public def RepresentsProduct (p : Fin 4 → K) (s : Involution K B)
    (ρ : A →ₗ[K] B) : Prop :=
  ∀ a b, ρ (a * b) = pProduct p s (ρ a) (ρ b)

end Product

variable {B C : Type} [NonUnitalCommRing B] [Module K B]
  [NonUnitalCommRing C] [Module K C]

/-- The representing map and the tight universal mapping property. -/
@[expose] public def IsTight [IsScalarTower K B B] [SMulCommClass K B B]
    (p : Fin 4 → K) (s : Involution K B) (ρ : A →ₗ[K] B) : Prop :=
  RepresentsProduct p s ρ ∧
    ∀ (C : Type) [NonUnitalCommRing C] [Module K C]
      [IsScalarTower K C C] [SMulCommClass K C C]
      (t : Involution K C) (σ : A →ₗ[K] C),
      RepresentsProduct p t σ → ∃! f : B →ₙₐ[K] C,
        (∀ x, f (s.hom x) = t.hom (f x)) ∧ ∀ a, f (ρ a) = σ a

/-- The algebra has an injective associative commutative representation for some p. -/
@[expose] public def AdmitsFaithfulRepresentation (K A : Type) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] : Prop :=
  ∃ (p : Fin 4 → K) (B : Type) (_ : NonUnitalCommRing B) (_ : Module K B)
    (_ : IsScalarTower K B B) (_ : SMulCommClass K B B)
    (s : Involution K B) (ρ : A →ₗ[K] B),
    RepresentsProduct p s ρ ∧ Function.Injective ρ

private theorem pProduct_map (p : Fin 4 → K) (s : Involution K B) (t : Involution K C)
    (f : B →ₙₐ[K] C) (hf : ∀ x, f (s.hom x) = t.hom (f x)) (x y : B) :
    f (pProduct p s x y) = pProduct p t (f x) (f y) := by
  simp [pProduct, hf]

end Tight

section Claim

variable {K : Type} [Field K]
variable {A : Type} [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Natural equivalence of the functor of points with the full automorphism functor. -/
public structure RepresentsAut (K A H : Type) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [CommRing H] [HopfAlgebra K H] where
  points : ∀ (R : Type) [CommRing R] [Algebra K R],
    (H →ₐ[K] R) ≃ {g : R ⊗[K] A →ₙₐ[R] R ⊗[K] A // Function.Bijective g}
  map_mul : ∀ (R : Type) [CommRing R] [Algebra K R] (χ ψ : H →ₐ[K] R)
    (x : R ⊗[K] A),
    (points R ((WithConv.toConv χ * WithConv.toConv ψ).ofConv)).val x =
      (points R χ).val ((points R ψ).val x)
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (χ : H →ₐ[K] R) (x : R ⊗[K] A),
    let baseChange := TensorProduct.map f.toLinearMap (LinearMap.id : A →ₗ[K] A)
    (points S (f.comp χ)).val (baseChange x) = baseChange ((points R χ).val x)

/-- The products span the entire algebra. -/
@[expose] public def IsPerfect (K A : Type) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] : Prop :=
  Submodule.span K (Set.range fun pair : A × A => pair.1 * pair.2) = ⊤

/-- The affirmative existence interpretation of the first sentence.
The comparison uses a bijective nonunital K-algebra map.
Such a map pulls the unit of H back to T. -/
@[expose] public def claim : Prop :=
  ∀ (K A : Type) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (n : ℕ) (b : Module.Basis (Fin n) K A),
    (∀ i j, i ≠ j → b i * b j = 0 ∧ b j * b i = 0) →
    IsPerfect K A → AdmitsFaithfulRepresentation K A →
    ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra K H)
      (_ : RepresentsAut K A H)
      (p : Fin 4 → K) (T : Type) (_ : NonUnitalCommRing T) (_ : Module K T)
      (_ : IsScalarTower K T T) (_ : SMulCommClass K T T)
      (s : Involution K T) (ρ : A →ₗ[K] T),
      IsTight p s ρ ∧ Function.Injective ρ ∧
        ∃ f : T →ₙₐ[K] H, Function.Bijective f

end Claim

section Witness

private abbrev Automorphisms (R V : Type) [CommSemiring R] [NonUnitalNonAssocSemiring V]
    [Module R V] := {f : V →ₙₐ[R] V // Function.Bijective f}

private abbrev K := ZMod 2
private abbrev A := Fin 5 → K
private abbrev V := K × K

private noncomputable def basis : Module.Basis (Fin 5) K A := Pi.basisFun K (Fin 5)

private theorem basis_mul_self (i : Fin 5) : basis i * basis i = basis i := by
  simp [basis, Pi.basisFun_apply, ← Pi.single_mul]

private theorem basis_mul_other (i j : Fin 5) (h : i ≠ j) : basis i * basis j = 0 := by
  simp [basis, Pi.basisFun_apply, ← Pi.single_mul_left, h]

private theorem perfect : IsPerfect K A := by
  apply top_unique
  rw [← basis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply Submodule.subset_span
  exact ⟨(basis i, basis i), basis_mul_self i⟩

private def ordinary : Fin 4 → K := Pi.single 0 1

private def identityInvolution : Involution K A :=
  ⟨NonUnitalAlgHom.id K A, fun _ => rfl⟩

private theorem identity_represents :
    RepresentsProduct ordinary identityInvolution (LinearMap.id : A →ₗ[K] A) := by
  intro a b
  simp [pProduct, ordinary]

private theorem admitsFaithful : AdmitsFaithfulRepresentation K A :=
  ⟨ordinary, A, inferInstance, inferInstance, inferInstance, inferInstance,
    identityInvolution, LinearMap.id, identity_represents, Function.injective_id⟩

private def swap : Involution K V where
  hom := (NonUnitalAlgHom.snd K K K).prod (NonUnitalAlgHom.fst K K K)
  involutive := fun _ => Prod.ext rfl rfl

variable {T : Type} [NonUnitalCommRing T] [Module K T]

private def paired (s : Involution K T) (χ : T →ₙₐ[K] K) : T →ₙₐ[K] V :=
  χ.prod (χ.comp s.hom)

private theorem paired_star (s : Involution K T) (χ : T →ₙₐ[K] K) (x : T) :
    paired s χ (s.hom x) = swap.hom (paired s χ x) := by
  change (χ (s.hom x), χ (s.hom (s.hom x))) = (χ (s.hom x), χ x)
  rw [s.involutive x]

private noncomputable def tuple (s : Involution K T) (ρ : A →ₗ[K] T) (χ : T →ₙₐ[K] K) : Fin 5 → V :=
  fun i => paired s χ (ρ (basis i))

private theorem pair_represents {p : Fin 4 → K} {s : Involution K T} {ρ : A →ₗ[K] T}
    (hρ : RepresentsProduct p s ρ) (χ : T →ₙₐ[K] K) :
    RepresentsProduct p swap ((paired s χ : T →ₗ[K] V).comp ρ) := by
  intro a b
  change paired s χ (ρ (a * b)) = pProduct p swap (paired s χ (ρ a)) (paired s χ (ρ b))
  rw [hρ a b, pProduct_map p s swap (paired s χ) (paired_star s χ)]

private theorem tuple_injective [IsScalarTower K T T] [SMulCommClass K T T]
    {p : Fin 4 → K} {s : Involution K T} {ρ : A →ₗ[K] T} (h : IsTight p s ρ) :
    Function.Injective (tuple s ρ) := by
  intro χ ψ htuple
  let σ := (paired s χ : T →ₗ[K] V).comp ρ
  have heq : (paired s ψ : T →ₗ[K] V).comp ρ = σ := by
    apply basis.ext
    intro i
    exact (congrFun htuple i).symm
  obtain ⟨f, _, hf⟩ := h.2 V swap σ (pair_represents h.1 χ)
  have hfχ : paired s χ = f := hf _ ⟨paired_star s χ, fun _ => rfl⟩
  have hfψ : paired s ψ = f :=
    hf _ ⟨paired_star s ψ, fun a => LinearMap.congr_fun heq a⟩
  ext x
  exact congrArg (fun g : T →ₙₐ[K] V => (g x).1) (hfχ.trans hfψ.symm)

private theorem tuple_idempotent {p : Fin 4 → K} {s : Involution K T} {ρ : A →ₗ[K] T}
    (hρ : RepresentsProduct p s ρ) (χ : T →ₙₐ[K] K) (i : Fin 5) :
    pProduct p swap (tuple s ρ χ i) (tuple s ρ χ i) = tuple s ρ χ i := by
  have h := pair_represents hρ χ (basis i) (basis i)
  rw [basis_mul_self] at h
  exact h.symm

private theorem tuple_mixed {p : Fin 4 → K} {s : Involution K T} {ρ : A →ₗ[K] T}
    (hρ : RepresentsProduct p s ρ) (χ : T →ₙₐ[K] K) (i j : Fin 5) (hij : i ≠ j) :
    pProduct p swap (tuple s ρ χ i) (tuple s ρ χ j) = 0 ∧
      pProduct p swap (tuple s ρ χ j) (tuple s ρ χ i) = 0 := by
  have forward := pair_represents hρ χ (basis i) (basis j)
  have backward := pair_represents hρ χ (basis j) (basis i)
  rw [basis_mul_other i j hij, map_zero] at forward
  rw [basis_mul_other j i hij.symm, map_zero] at backward
  exact ⟨forward.symm, backward.symm⟩

/-- The induced bilinear product for the coordinate swap on K × K. -/
private def pairedProduct (p : Fin 4 → K) : V →ₗ[K] V →ₗ[K] V :=
  let mul := LinearMap.mul K V
  let star : V →ₗ[K] V := swap.hom
  p 0 • mul + p 1 • (mul.compl₂ star) +
    p 2 • (mul.comp star) + p 3 • ((mul.compl₂ star).comp star)

private theorem pairedProduct_apply (p : Fin 4 → K) (x y : V) :
    pairedProduct p x y = pProduct p swap x y := rfl

private def support (u : Fin 5 → V) : Finset (Fin 5) :=
  Finset.univ.filter fun i => u i ≠ 0

private theorem support_bound (p : Fin 4 → K) (u : Fin 5 → V)
    (hid : ∀ i, pProduct p swap (u i) (u i) = u i)
    (hmixed : ∀ i j, i ≠ j → pProduct p swap (u i) (u j) = 0 ∧
      pProduct p swap (u j) (u i) = 0) :
    (support u).card ≤ 2 := by
  classical
  -- Multiplying a relation on the left by v i isolates its i-th term.
  let v : ↥(support u) → V := fun i => u i
  have hli : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro S c hsum i hi
    have h := congrArg (pairedProduct p (v i)) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h
    · rw [map_smul, pairedProduct_apply, hid i] at h
      exact (smul_eq_zero.mp h).resolve_right (Finset.mem_filter.mp i.property).2
    · intro j _ hji
      rw [map_smul, pairedProduct_apply,
        (hmixed j i (fun e => hji (Subtype.ext e))).2, smul_zero]
    · exact fun hn => (hn hi).elim
  have hdim := hli.fintype_card_le_finrank
  simpa [Module.finrank_prod] using hdim

private def SmallTuples := {u : Fin 5 → V // (support u).card ≤ 2}

private instance : Fintype SmallTuples :=
  Fintype.ofFinset (Finset.univ.filter fun u : Fin 5 → V => (support u).card ≤ 2)
    (by
      intro u
      change u ∈ Finset.univ.filter (fun v : Fin 5 → V => (support v).card ≤ 2) ↔
        (support u).card ≤ 2
      simp)

set_option maxHeartbeats 1000000 in
-- The kernel evaluates the filtered finite type of all five-coordinate tuples.
set_option maxRecDepth 20000 in
private theorem smallTuples_card : Fintype.card SmallTuples = 106 := by
  decide +kernel

private def permutationAut (π : Equiv.Perm (Fin 5)) : A ≃ₐ[K] A :=
  AlgEquiv.piCongrLeft' K (fun _ : Fin 5 => K) π

private theorem permutationAut_injective : Function.Injective permutationAut := by
  intro π τ h
  apply Equiv.ext
  intro i
  by_contra hne
  have hval := congrArg (fun f : A ≃ₐ[K] A => f (basis i) (π i)) h
  have hτ : i ≠ τ.symm (π i) := fun e => hne (by
    have := congrArg τ e
    simpa using this.symm)
  simp [permutationAut, basis, Pi.basisFun_apply, hτ] at hval

private abbrev BaseA := K ⊗[K] A

private noncomputable def basePermutation (π : Equiv.Perm (Fin 5)) : Automorphisms K BaseA :=
  let lid := Algebra.TensorProduct.lid K A
  let f := (lid.trans (permutationAut π)).trans lid.symm
  ⟨f.toAlgHom.toNonUnitalAlgHom, f.bijective⟩

private theorem basePermutation_injective : Function.Injective basePermutation := by
  intro π τ h
  apply permutationAut_injective
  ext a i
  let lid := Algebra.TensorProduct.lid K A
  have he := congrArg (fun f : Automorphisms K BaseA => lid (f.val (lid.symm a)) i) h
  change lid (lid.symm (permutationAut π (lid (lid.symm a)))) i =
    lid (lid.symm (permutationAut τ (lid (lid.symm a)))) i at he
  simpa only [AlgEquiv.apply_symm_apply] using he

private theorem no_isomorphism_of_points [IsScalarTower K T T] [SMulCommClass K T T]
    {H : Type} [CommRing H] [Algebra K H]
    (points : (H →ₐ[K] K) ≃ Automorphisms K BaseA)
    {p : Fin 4 → K} {s : Involution K T} {ρ : A →ₗ[K] T} (ht : IsTight p s ρ) :
    ¬ ∃ f : T →ₙₐ[K] H, Function.Bijective f := by
  rintro ⟨f, hf⟩
  let point (π : Equiv.Perm (Fin 5)) : H →ₐ[K] K := points.symm (basePermutation π)
  have hp : Function.Injective point := points.symm.injective.comp basePermutation_injective
  let character (π : Equiv.Perm (Fin 5)) : T →ₙₐ[K] K :=
    (point π).toNonUnitalAlgHom.comp f
  have hc : Function.Injective character := by
    intro π τ h
    apply hp
    ext x
    obtain ⟨t, rfl⟩ := hf.surjective x
    exact congrArg (fun g : T →ₙₐ[K] K => g t) h
  let encode (π : Equiv.Perm (Fin 5)) : SmallTuples :=
    ⟨tuple s ρ (character π), support_bound p _ (tuple_idempotent ht.1 (character π))
      (tuple_mixed ht.1 (character π))⟩
  have he : Function.Injective encode :=
    fun _ _ h => hc (tuple_injective ht (congrArg Subtype.val h))
  have hcard := Fintype.card_le_of_injective encode he
  rw [Fintype.card_perm, Fintype.card_fin, smallTuples_card] at hcard
  exact (by decide : ¬120 ≤ 106) hcard

/-- The coordinate algebra over ZMod 2 in dimension five refutes the claim. -/
public theorem result : ¬ claim := by
  intro affirmative
  obtain ⟨H, _, _, represents, p, T, _, _, _, _, s, ρ, ht, _, hiso⟩ :=
    affirmative K A 5 basis (fun i j hij => ⟨basis_mul_other i j hij,
      basis_mul_other j i hij.symm⟩) perfect admitsFaithful
  exact no_isomorphism_of_points (represents.points K) ht hiso

end Witness

end D5.S3.QuadraticForms.EvolutionAlgebras.TightPAlgebraHopfRefutation
