/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite symmetric multilinear algorithms characterize Hamel evolution embeddings, with a finite-field obstruction. -/

import Mathlib.Algebra.Module.ULift
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis
import OmegaBuild.Commands

/-!
# Symmetric multilinear algorithms and evolution embeddings

The algorithm identity is due to Randriambololona, Appendix A.5
(https://arxiv.org/html/1312.0022v3#Ax1.entry5). Appendix A.7 gives the finite-field
algorithm criterion. The transfer here uses finite Hamel supports and a linear left
inverse in one direction, and adds zero-weight basis coordinates in the other.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution

open scoped BigOperators

universe u v e i

/-- A multilinear product on a module. -/
abbrev Product (K : Type*) [CommSemiring K] (m : ℕ)
    (V : Type*) [AddCommMonoid V] [Module K V] :=
  MultilinearMap K (fun _ : Fin m => V) V

/-- Invariance of a multilinear map under permutations of its input slots. -/
def IsSymmetric {K V W : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] {m : ℕ}
    (μ : MultilinearMap K (fun _ : Fin m => V) W) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → V), μ (x ∘ σ) = μ x

/-- Each basis tuple using distinct indices in two slots has zero product. -/
def IsNaturalBasis {K V ι : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    {m : ℕ} (ν : Product K m V) (b : Module.Basis ι K V) : Prop :=
  ∀ t : Fin m → ι, (∃ k l, t k ≠ t l) → ν (b ∘ t) = 0

/-- A linear map intertwines the multilinear products on every input tuple. -/
def PreservesProduct {K A E : Type*} [CommSemiring K]
    [AddCommMonoid A] [Module K A] [AddCommMonoid E] [Module K E]
    {m : ℕ} (μ : Product K m A) (ν : Product K m E) (f : A →ₗ[K] E) : Prop :=
  ∀ x : Fin m → A, f (μ x) = ν (f ∘ x)

/-- A finite algorithm using the same linear form in each input slot of a summand. -/
def HasAlgorithm {K V W : Type*} [CommSemiring K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] {m : ℕ}
    (μ : MultilinearMap K (fun _ : Fin m => V) W) : Prop :=
  ∃ (r : ℕ) (ℓ : Fin r → (V →ₗ[K] K)) (w : Fin r → W),
    ∀ x : Fin m → V, μ x = ∑ j, (∏ k, ℓ j (x k)) • w j

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] {m : ℕ}

section HamelTarget

variable {E : Type e} {ι : Type i} [AddCommGroup E] [Module K E]

/-- Expand over a finite set containing all the Hamel coordinate supports. -/
private theorem naturalBasis_expansion_of_pos (hm : 0 < m)
    (ν : Product K m E) (b : Module.Basis ι K E) (hnat : IsNaturalBasis ν b)
    (s : Finset ι) (x : Fin m → E) (hs : ∀ k, (b.repr (x k)).support ⊆ s) :
    ν x = ∑ j ∈ s, (∏ k, b.repr (x k) j) • ν (fun _ => b j) := by
  classical
  have expand (k : Fin m) : ∑ j ∈ s, b.repr (x k) j • b j = x k := by
    calc
      _ = ∑ j ∈ (b.repr (x k)).support, b.repr (x k) j • b j := by
        symm
        apply Finset.sum_subset (hs k)
        intro j _ hj
        rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
      _ = x k := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
          b.linearCombination_repr (x k)
  let k₀ : Fin m := ⟨0, hm⟩
  let diagonal : ι ↪ (Fin m → ι) :=
    ⟨fun j _ => j, fun _ _ h => congrFun h k₀⟩
  have hsubset : s.map diagonal ⊆ Fintype.piFinset (fun _ : Fin m => s) := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ht
    exact Fintype.mem_piFinset.mpr (fun _ => hj)
  calc
    ν x = ν (fun k => ∑ j ∈ s, b.repr (x k) j • b j) := by simp only [expand]
    _ = ∑ t ∈ Fintype.piFinset (fun _ : Fin m => s),
          (∏ k, b.repr (x k) (t k)) • ν (b ∘ t) := by
      rw [ν.map_sum_finset]
      simp only [ν.map_smul_univ, Function.comp_def]
    _ = ∑ t ∈ s.map diagonal, (∏ k, b.repr (x k) (t k)) • ν (b ∘ t) := by
      symm
      apply Finset.sum_subset hsubset
      intro t ht hdiag
      have hnonconstant : ∃ k l, t k ≠ t l := by
        by_contra h
        push Not at h
        apply hdiag
        exact Finset.mem_map.mpr ⟨t k₀, Fintype.mem_piFinset.mp ht k₀, funext (h k₀)⟩
      rw [hnat t hnonconstant, smul_zero]
    _ = _ := Finset.sum_map s diagonal _

/-- The union of the supports of the images of a finite source basis is sufficient for
all inputs. A linear left inverse of the embedding recovers source-valued weights. -/
theorem hasAlgorithm_of_embedding [FiniteDimensional K V] (hm : 2 ≤ m)
    {μ : Product K m V} {ν : Product K m E} {b : Module.Basis ι K E}
    (hnat : IsNaturalBasis ν b) (f : V →ₗ[K] E) (hf : Function.Injective f)
    (hmul : PreservesProduct μ ν f) : HasAlgorithm μ := by
  classical
  let a := Module.finBasis K V
  let s : Finset ι := Finset.univ.biUnion (fun j => (b.repr (f (a j))).support)
  have hs (x : V) : (b.repr (f x)).support ⊆ s := by
    intro j hj
    by_contra hj'
    have hcoord : (b.coord j).comp f = 0 := by
      apply a.ext
      intro k
      have hk : j ∉ (b.repr (f (a k))).support :=
        fun h => hj' (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h⟩)
      exact Finsupp.notMem_support_iff.mp hk
    exact (Finsupp.mem_support_iff.mp hj) (LinearMap.congr_fun hcoord x)
  let g := f.leftInverse
  have hgf (x : V) : g (f x) = x :=
    f.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hf) x
  let reindex := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s,
    fun j => (b.coord (reindex j).val).comp f,
    fun j => g (ν fun _ => b (reindex j).val), ?_⟩
  intro x
  calc
    μ x = g (ν (f ∘ x)) := by rw [← hmul x, hgf]
    _ = ∑ j ∈ s, (∏ k, b.repr (f (x k)) j) • g (ν fun _ => b j) := by
      rw [naturalBasis_expansion_of_pos (by omega) ν b hnat s (f ∘ x) (fun k => hs (x k))]
      simp only [Function.comp_apply, map_sum, map_smul]
    _ = _ := by
      rw [← Finset.sum_coe_sort s]
      exact (Equiv.sum_comp reindex
        (fun j : ↥s => (∏ k, b.repr (f (x k)) j.val) • g (ν fun _ => b j.val))).symm

end HamelTarget

section FiniteTarget

variable [FiniteDimensional K V]

/-- An algorithm of length `r` gives a target with `r + finrank K V` coordinates.
The appended basis coordinates have zero product weights. -/
theorem finite_envelope_of_algorithm (hm : 2 ≤ m) {μ : Product K m V}
    {r : ℕ} (ℓ : Fin r → V →ₗ[K] K) (w : Fin r → V)
    (hμ : ∀ x : Fin m → V, μ x = ∑ j, (∏ k, ℓ j (x k)) • w j) :
    let I := Fin r ⊕ Fin (Module.finrank K V)
    ∃ (ν : Product K m (I → K)) (f : V →ₗ[K] I → K),
      IsSymmetric ν ∧ IsNaturalBasis ν (Pi.basisFun K I) ∧
      Function.Injective f ∧ PreservesProduct μ ν f ∧
      Submodule.span K (Set.range ν) ≤ LinearMap.range f ∧
      (∀ x j, f x (Sum.inl j) = ℓ j x) ∧
      (∀ x j, f x (Sum.inr j) = (Module.finBasis K V).coord j x) ∧
      (∀ j, ν (fun _ => Pi.basisFun K I (Sum.inr j)) = 0) := by
  classical
  dsimp only
  let I := Fin r ⊕ Fin (Module.finrank K V)
  let a := Module.finBasis K V
  let f : V →ₗ[K] I → K := LinearMap.pi (Sum.elim ℓ a.coord)
  let ν : Product K m (I → K) :=
    ∑ j : Fin r, (MultilinearMap.mkPiRing K (Fin m) (f (w j))).compLinearMap
      (fun _ => LinearMap.proj (Sum.inl j))
  have eval (x : Fin m → I → K) :
      ν x = ∑ j : Fin r, (∏ k, x k (Sum.inl j)) • f (w j) := by
    simp [ν]
  refine ⟨ν, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ x
    simp only [eval, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Equiv.prod_comp σ (fun k => x k (Sum.inl j))]
  · intro t h
    obtain ⟨k, l, hkl⟩ := h
    rw [eval]
    apply Finset.sum_eq_zero
    intro j _
    have hz (d : Fin m) (hd : t d ≠ Sum.inl j) :
        ((Pi.basisFun K I ∘ t) d) (Sum.inl j) = 0 := by
      simp [Function.comp_apply, Pi.basisFun_apply, Pi.single_eq_of_ne hd.symm]
    have hp : (∏ d : Fin m, ((Pi.basisFun K I ∘ t) d) (Sum.inl j)) = 0 := by
      by_cases hk : t k = Sum.inl j
      · exact Finset.prod_eq_zero (Finset.mem_univ l) (hz l (fun hl => hkl (hk.trans hl.symm)))
      · exact Finset.prod_eq_zero (Finset.mem_univ k) (hz k hk)
    rw [hp, zero_smul]
  · intro x y hxy
    apply a.repr.injective
    ext j
    exact congrFun hxy (Sum.inr j)
  · intro x
    rw [hμ x, eval]
    simp only [map_sum, map_smul, Function.comp_apply]
    rfl
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    refine ⟨∑ j : Fin r, (∏ k, x k (Sum.inl j)) • w j, ?_⟩
    rw [eval]
    simp only [map_sum, map_smul]
  · intro x j
    rfl
  · intro x j
    rfl
  · intro j
    rw [eval]
    apply Finset.sum_eq_zero
    intro l _
    have hzero : (∏ k : Fin m, Pi.basisFun K I (Sum.inr j) (Sum.inl l)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin m))
      simp [Pi.basisFun_apply]
    rw [hzero, zero_smul]

end FiniteTarget


/-- Existence of a natural-basis target is equivalent to existence of a finite algorithm.
The carrier level can be lifted above the field independently of the basis-index level.
The unrestricted implication for any given carrier level is `hasAlgorithm_of_embedding`. -/
theorem hasAlgorithm_iff_embedding [FiniteDimensional K V] (hm : 2 ≤ m)
    (μ : Product K m V) :
    HasAlgorithm μ ↔
      ∃ (E : Type (max u e)) (_ : AddCommGroup E) (_ : Module K E) (ν : Product K m E),
        IsSymmetric ν ∧
        (∃ (ι : Type i) (b : Module.Basis ι K E), IsNaturalBasis ν b) ∧
        ∃ f : V →ₗ[K] E, Function.Injective f ∧ PreservesProduct μ ν f := by
  constructor
  · rintro ⟨r, ℓ, w, hμ⟩
    let I := Fin r ⊕ Fin (Module.finrank K V)
    obtain ⟨ν, f, hsym, hnat, hf, hmul, _, _, _, _⟩ :=
      finite_envelope_of_algorithm hm ℓ w hμ
    let lift : (I → K) ≃ₗ[K] ULift.{e} (I → K) := ULift.moduleEquiv.symm
    let index : I ≃ ULift.{i} I := Equiv.ulift.symm
    let b := ((Pi.basisFun K I).map lift).reindex index
    let ν' := lift.toLinearMap.compMultilinearMap (ν.compLinearMap fun _ => lift.symm.toLinearMap)
    let f' := lift.toLinearMap.comp f
    have eval (x : Fin m → ULift.{e} (I → K)) : ν' x = lift (ν (lift.symm ∘ x)) := rfl
    refine ⟨_, inferInstance, inferInstance, ν', ?_, ⟨_, b, ?_⟩,
      f', lift.injective.comp hf, ?_⟩
    · intro σ x
      rw [eval, eval]
      exact congrArg lift (hsym σ (lift.symm ∘ x))
    · intro t ht
      obtain ⟨k, l, hkl⟩ := ht
      have hmix : ∃ k l, (index.symm ∘ t) k ≠ (index.symm ∘ t) l :=
        ⟨k, l, fun h => hkl (index.symm.injective h)⟩
      simpa [eval, b, Module.Basis.reindex_apply, Module.Basis.map_apply, Function.comp_def]
        using congrArg lift (hnat (index.symm ∘ t) hmix)
    · intro x
      simpa [f', eval, Function.comp_def] using congrArg lift (hmul x)
  · rintro ⟨E, _, _, ν, _, ⟨ι, b, hnat⟩, f, hf, hmul⟩
    exact hasAlgorithm_of_embedding hm hnat f hf hmul

/-- Place `q` copies of `u`, one copy of `v`, and the remaining inputs `z`
in the slots specified by `e`. -/
def exchangeTuple {V : Type*} {m q r : ℕ}
    (e : Fin m ≃ Fin q ⊕ (Unit ⊕ Fin r)) (u v : V) (z : Fin r → V) : Fin m → V :=
  Sum.elim (fun _ => u) (Sum.elim (fun _ => v) z) ∘ e

/-- Exchange the value of the repeated entry with the value of the singleton entry.
The choice of slot decomposition does not matter for symmetric maps. -/
def FrobeniusExchange {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {m : ℕ}
    (q : ℕ) (μ : MultilinearMap K (fun _ : Fin m => V) W) : Prop :=
  ∀ (r : ℕ) (e : Fin m ≃ Fin q ⊕ (Unit ⊕ Fin r)) (u v : V) (z : Fin r → V),
    μ (exchangeTuple e u v z) = μ (exchangeTuple e v u z)

/-- Applying a map slotwise commutes with assembling an exchange tuple. -/
theorem comp_exchangeTuple {V V' : Type*} {m q r : ℕ}
    (e : Fin m ≃ Fin q ⊕ (Unit ⊕ Fin r)) (u v : V) (z : Fin r → V) (b : V → V') :
    b ∘ exchangeTuple e u v z = exchangeTuple e (b u) (b v) (b ∘ z) := by
  funext k
  unfold exchangeTuple
  simp only [Function.comp_apply]
  rcases e k with a | (a | a) <;> rfl

private theorem prod_exchangeTuple {K V : Type*} [CommMonoid K] {m q r : ℕ}
    (e : Fin m ≃ Fin q ⊕ (Unit ⊕ Fin r)) (u v : V) (z : Fin r → V) (ℓ : V → K) :
    (∏ k, ℓ (exchangeTuple e u v z k)) = ℓ u ^ q * ℓ v * ∏ k, ℓ (z k) := by
  simp only [exchangeTuple, Function.comp_apply, Equiv.prod_comp e
    (fun k => ℓ (Sum.elim (fun _ => u) (Sum.elim (fun _ => v) z) k))]
  simp [Fintype.prod_sum_type, mul_assoc]

/-- Appendix A.5 gives the exchange identity by reducing each scalar qth power. -/
theorem HasAlgorithm.frobeniusExchange {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {m : ℕ}
    {μ : MultilinearMap K (fun _ : Fin m => V) W} (h : HasAlgorithm μ) : FrobeniusExchange (Fintype.card K) μ := by
  obtain ⟨s, ℓ, w, halg⟩ := h
  intro r e u v z
  rw [halg, halg]
  apply Finset.sum_congr rfl
  intro j _
  simp only [prod_exchangeTuple e u v z (ℓ j), prod_exchangeTuple e v u z (ℓ j),
    FiniteField.pow_card]
  rw [mul_comm (ℓ j u) (ℓ j v)]

section Exchange

variable [Fintype K]

private theorem frobeniusExchange_of_naturalBasis {E : Type e} {ι : Type i}
    [AddCommGroup E] [Module K E] {ν : Product K m E} {b : Module.Basis ι K E}
    (hnat : IsNaturalBasis ν b) : FrobeniusExchange (Fintype.card K) ν := by
  intro n split x y z
  let left := exchangeTuple split x y z
  let right := exchangeTuple split y x z
  classical
  let s := Finset.univ.biUnion (fun k => (b.repr (left k)).support ∪ (b.repr (right k)).support)
  have hleft (k : Fin m) : (b.repr (left k)).support ⊆ s :=
    fun _ hj => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_left _ hj⟩
  have hright (k : Fin m) : (b.repr (right k)).support ⊆ s :=
    fun _ hj => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_right _ hj⟩
  have hm : 0 < m := by
    have hcard := Fintype.card_congr split
    simp [Fintype.card_sum] at hcard
    omega
  change ν left = ν right
  rw [naturalBasis_expansion_of_pos hm ν b hnat s left hleft,
    naturalBasis_expansion_of_pos hm ν b hnat s right hright]
  apply Finset.sum_congr rfl
  intro j _
  change (∏ k, b.coord j (left k)) • ν (fun _ => b j) =
    (∏ k, b.coord j (right k)) • ν (fun _ => b j)
  dsimp only [left, right]
  rw [prod_exchangeTuple, prod_exchangeTuple, FiniteField.pow_card, FiniteField.pow_card,
    mul_comm (b.coord j x) (b.coord j y)]

/-- An embedding into any Hamel natural-basis target forces Frobenius exchange.
This direction also holds when the source is infinite-dimensional. -/
theorem frobeniusExchange_of_embedding {E : Type e} {ι : Type i}
    [AddCommGroup E] [Module K E] {μ : Product K m V} {ν : Product K m E}
    {b : Module.Basis ι K E} (hnat : IsNaturalBasis ν b)
    (f : V →ₗ[K] E) (hf : Function.Injective f) (hmul : PreservesProduct μ ν f) :
    FrobeniusExchange (Fintype.card K) μ := by
  intro n split x y z
  apply hf
  rw [hmul, hmul, comp_exchangeTuple, comp_exchangeTuple]
  exact frobeniusExchange_of_naturalBasis hnat n split (f x) (f y) (f ∘ z)

end Exchange

section Obstruction

private def e₀ : (Fin 2 → K) := ![1, 0]
private def e₁ : (Fin 2 → K) := ![0, 1]

/-- The product is the first coordinate vector on basis tuples with one occurrence of
the second coordinate vector. The formula extends it multilinearly and symmetrically. -/
noncomputable def oneSecondProduct (m : ℕ) : Product K m ((Fin 2 → K)) :=
  ∑ j : Fin m, (MultilinearMap.mkPiRing K (Fin m) e₀).compLinearMap
    (fun k => LinearMap.proj (if k = j then (1 : Fin 2) else 0))

private theorem oneSecondProduct_apply (x : Fin m → (Fin 2 → K)) :
    oneSecondProduct m x =
      ∑ j : Fin m, (∏ k : Fin m, x k (if k = j then (1 : Fin 2) else 0)) • e₀ := by
  simp [oneSecondProduct]

private theorem oneSecondProduct_symmetric : IsSymmetric (oneSecondProduct (K := K) m) := by
  intro σ x
  simp only [oneSecondProduct_apply, Function.comp_apply]
  calc
    _ = ∑ j : Fin m, (∏ k : Fin m, x k (if k = σ j then 1 else 0)) • e₀ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Equiv.prod_comp σ (fun k => x k (if k = σ j then 1 else 0))]
      simp only [Equiv.apply_eq_iff_eq]
    _ = _ := Equiv.sum_comp σ (fun j => (∏ k : Fin m, x k (if k = j then 1 else 0)) • e₀)

private theorem oneSecondProduct_single (x : Fin m → (Fin 2 → K)) (j : Fin m)
    (hx : ∀ k, x k = if k = j then e₁ else e₀) :
    oneSecondProduct m x = e₀ := by
  rw [oneSecondProduct_apply, Finset.sum_eq_single j]
  · have hp : (∏ k : Fin m, x k (if k = j then (1 : Fin 2) else 0)) = 1 := by
      apply Finset.prod_eq_one
      intro k _
      rcases eq_or_ne k j with rfl | hk
      · simp [hx, e₁]
      · simp [hx, hk, e₀]
    rw [hp, one_smul]
  · intro k _ hk
    have hz : (∏ l : Fin m, x l (if l = k then (1 : Fin 2) else 0)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp [hx, hk, e₀]
    rw [hz, zero_smul]
  · simp

private theorem oneSecondProduct_two (x : Fin m → (Fin 2 → K)) (k l : Fin m)
    (hkl : k ≠ l) (hk : x k = e₁) (hl : x l = e₁) :
    oneSecondProduct m x = 0 := by
  rw [oneSecondProduct_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hz : (∏ d : Fin m, x d (if d = j then (1 : Fin 2) else 0)) = 0 := by
    by_cases hkj : k = j
    · have hlj : l ≠ j := fun h => hkl (hkj.trans h.symm)
      apply Finset.prod_eq_zero (Finset.mem_univ l)
      simp [hl, hlj, e₁]
    · apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp [hk, hkj, e₁]
  rw [hz, zero_smul]

variable [Fintype K]

private theorem oneSecondProduct_not_exchange (hm : Fintype.card K < m) :
    ¬ FrobeniusExchange (Fintype.card K) (oneSecondProduct (K := K) m) := by
  intro h
  let q := Fintype.card K
  let n := m - q - 1
  have hcard : m = q + (1 + n) := by dsimp [n, q]; omega
  let split : Fin m ≃ Fin q ⊕ (Unit ⊕ Fin n) :=
    (finCongr hcard).trans (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
        (Equiv.sumCongr finOneEquiv (Equiv.refl _)))))
  let single := split.symm (Sum.inr (Sum.inl ()))
  have left : oneSecondProduct m (exchangeTuple split e₀ e₁ (fun _ => e₀)) =
      (e₀ : Fin 2 → K) := by
    apply oneSecondProduct_single _ single
    intro k
    have heq : k = single ↔ split k = Sum.inr (Sum.inl ()) := split.eq_symm_apply
    rcases hk : split k with a | (a | a)
    · simp [exchangeTuple, heq, hk]
    · cases a
      simp [exchangeTuple, heq, hk]
    · simp [exchangeTuple, heq, hk]
  have hq : 1 < q := Fintype.one_lt_card
  let k : Fin q := ⟨0, by omega⟩
  let l : Fin q := ⟨1, hq⟩
  have right : oneSecondProduct m (exchangeTuple split e₁ e₀ (fun _ => e₀)) =
      (0 : Fin 2 → K) := by
    apply oneSecondProduct_two _ (split.symm (Sum.inl k)) (split.symm (Sum.inl l))
    · intro heq
      have hv := congrArg Fin.val (Sum.inl.inj (split.symm.injective heq))
      simp [k, l] at hv
    · simp [exchangeTuple]
    · simp [exchangeTuple]
  have hex := h n split e₀ e₁ (fun _ => e₀)
  rw [left, right] at hex
  exact one_ne_zero (congrFun hex (0 : Fin 2))

/-- The explicit symmetric product on the coordinate plane obstructs both algorithms
and embeddings whenever the arity exceeds the cardinality of the finite field. -/
theorem finite_field_obstruction (hm : Fintype.card K < m) :
    Module.finrank K (Fin 2 → K) = 2 ∧ IsSymmetric (oneSecondProduct (K := K) m) ∧
    ¬ FrobeniusExchange (Fintype.card K) (oneSecondProduct (K := K) m) ∧
    ¬ HasAlgorithm (oneSecondProduct (K := K) m) ∧
    ∀ {E : Type e} {ι : Type i} [AddCommGroup E] [Module K E]
      {ν : Product K m E} {b : Module.Basis ι K E}, IsNaturalBasis ν b →
      ∀ f : (Fin 2 → K) →ₗ[K] E, Function.Injective f →
        ¬ PreservesProduct (oneSecondProduct (K := K) m) ν f := by
  have hex := oneSecondProduct_not_exchange (K := K) hm
  refine ⟨by rw [Module.finrank_pi, Fintype.card_fin], oneSecondProduct_symmetric, hex,
    fun h => hex h.frobeniusExchange, ?_⟩
  intro E ι _ _ ν b hnat f hf hmul
  exact hex (frobeniusExchange_of_embedding hnat f hf hmul)

end Obstruction

end D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution
