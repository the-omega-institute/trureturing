/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.claim; result=D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.result; claim=D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.claim
   digest: A four-ary algebra over the three-element field has no evolution embedding. -/

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

/-!
The four-ary characteristic-three obstruction for Costoya–Fernández Ouaridi–Viruel,
Question 4.7 (arXiv:2609.32784v1), also asked in Survey Question 43
(arXiv:2610.22248v1). The target identity is the Frobenius exchange
condition of Randriambololona, Appendix A, §A.5 (https://arxiv.org/html/1312.0022v3#Ax1.entry5)
at field size three and arity four. Multilinear expansion over the finite union of the
inputs’ Hamel coordinate supports proves it for natural bases of arbitrary cardinality.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.FourAryFrobeniusObstruction

open scoped BigOperators

universe e i

private abbrev Product (K : Type*) [CommSemiring K] (m : ℕ)
    (V : Type*) [AddCommMonoid V] [Module K V] :=
  MultilinearMap K (fun _ : Fin m => V) V

private def IsSymmetric {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    {m : ℕ} (μ : Product K m V) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → V), μ (x ∘ σ) = μ x

private def IsNaturalBasis {K V ι : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    {m : ℕ} (ν : Product K m V) (b : Module.Basis ι K V) : Prop :=
  ∀ t : Fin m → ι, (∃ k l, t k ≠ t l) → ν (b ∘ t) = 0

private def PreservesProduct {K A E : Type*} [CommSemiring K]
    [AddCommMonoid A] [Module K A] [AddCommMonoid E] [Module K E]
    {m : ℕ} (μ : Product K m A) (ν : Product K m E) (f : A →ₗ[K] E) : Prop :=
  ∀ x : Fin m → A, f (μ x) = ν (f ∘ x)

private abbrev F₃ := ZMod 3
private abbrev A := Fin 2 → F₃

private def e₀ : A := ![1, 0]
private def e₁ : A := ![0, 1]

/-- In summand `j`, take coordinate 1 in slot `j` and coordinate 0 in each other slot. -/
private noncomputable def sourceProduct : Product F₃ 4 A :=
  ∑ j : Fin 4, (MultilinearMap.mkPiRing F₃ (Fin 4) e₀).compLinearMap
    (fun k => LinearMap.proj (if k = j then (1 : Fin 2) else 0))

private theorem sourceProduct_apply (x : Fin 4 → A) :
    sourceProduct x = ∑ j : Fin 4, (∏ k : Fin 4, x k (if k = j then 1 else 0)) • e₀ := by
  simp [sourceProduct]

private theorem sourceProduct_symmetric : IsSymmetric sourceProduct := by
  intro σ x
  simp only [sourceProduct_apply, Function.comp_apply]
  calc
    _ = ∑ j : Fin 4, (∏ k : Fin 4, x k (if k = σ j then 1 else 0)) • e₀ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Equiv.prod_comp σ (fun k => x k (if k = σ j then 1 else 0))]
      simp only [Equiv.apply_eq_iff_eq]
    _ = _ := Equiv.sum_comp σ (fun j => (∏ k : Fin 4, x k (if k = j then 1 else 0)) • e₀)

private theorem sourceProduct_e₀e₀e₀e₁ : sourceProduct ![e₀, e₀, e₀, e₁] = e₀ := by
  simp [sourceProduct_apply, Fin.sum_univ_four, Fin.prod_univ_four, e₀, e₁]

private theorem sourceProduct_e₀e₁e₁e₁ : sourceProduct ![e₀, e₁, e₁, e₁] = 0 := by
  simp [sourceProduct_apply, Fin.sum_univ_four, Fin.prod_univ_four, e₀, e₁]

section Target

variable {E : Type e} {ι : Type i} [AddCommGroup E] [Module F₃ E]

/-- Any finite set containing the supports of the inputs suffices for the expansion. -/
private theorem naturalBasis_expansion (ν : Product F₃ 4 E) (b : Module.Basis ι F₃ E)
    (hnat : IsNaturalBasis ν b) (s : Finset ι) (x : Fin 4 → E)
    (hs : ∀ k, (b.repr (x k)).support ⊆ s) :
    ν x = ∑ j ∈ s, (∏ k : Fin 4, b.repr (x k) j) • ν (fun _ => b j) := by
  classical
  have expand (k : Fin 4) : ∑ j ∈ s, b.repr (x k) j • b j = x k := by
    calc
      _ = ∑ j ∈ (b.repr (x k)).support, b.repr (x k) j • b j := by
        symm
        apply Finset.sum_subset (hs k)
        intro j _ hj
        rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
      _ = x k := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
          b.linearCombination_repr (x k)
  let diagonal : ι ↪ (Fin 4 → ι) :=
    ⟨fun j _ => j, fun _ _ h => congrFun h 0⟩
  have hsubset : s.map diagonal ⊆ Fintype.piFinset (fun _ : Fin 4 => s) := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ht
    exact Fintype.mem_piFinset.mpr (fun _ => hj)
  calc
    ν x = ν (fun k => ∑ j ∈ s, b.repr (x k) j • b j) := by simp only [expand]
    _ = ∑ t ∈ Fintype.piFinset (fun _ : Fin 4 => s),
          (∏ k : Fin 4, b.repr (x k) (t k)) • ν (b ∘ t) := by
      rw [ν.map_sum_finset]
      simp only [ν.map_smul_univ, Function.comp_def]
    _ = ∑ t ∈ s.map diagonal, (∏ k : Fin 4, b.repr (x k) (t k)) • ν (b ∘ t) := by
      symm
      apply Finset.sum_subset hsubset
      intro t ht hdiag
      have hnonconstant : ∃ k l, t k ≠ t l := by
        by_contra h
        push Not at h
        apply hdiag
        exact Finset.mem_map.mpr ⟨t 0, Fintype.mem_piFinset.mp ht 0, funext (h 0)⟩
      rw [hnat t hnonconstant, smul_zero]
    _ = _ := Finset.sum_map s diagonal _

/-- Frobenius exchange in any four-ary natural-basis target over `ZMod 3`. -/
private theorem target_frobenius_exchange (ν : Product F₃ 4 E) (b : Module.Basis ι F₃ E)
    (hnat : IsNaturalBasis ν b) (x y : E) :
    ν ![x, x, x, y] = ν ![x, y, y, y] := by
  classical
  let s := (b.repr x).support ∪ (b.repr y).support
  have hx : (b.repr x).support ⊆ s := Finset.subset_union_left
  have hy : (b.repr y).support ⊆ s := Finset.subset_union_right
  have hxxxy (k : Fin 4) : (b.repr (![x, x, x, y] k)).support ⊆ s := by
    fin_cases k <;> first | exact hx | exact hy
  have hxyyy (k : Fin 4) : (b.repr (![x, y, y, y] k)).support ⊆ s := by
    fin_cases k <;> first | exact hx | exact hy
  rw [naturalBasis_expansion ν b hnat s _ hxxxy, naturalBasis_expansion ν b hnat s _ hxyyy]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.prod_univ_four]
  have exchange (a b : F₃) : a * a * a * b = a * b * b * b := by
    calc
      _ = a ^ 3 * b := by ring
      _ = a * b ^ 3 := by rw [ZMod.pow_card a, ZMod.pow_card b]
      _ = _ := by ring
  change
    ((b.repr x j * b.repr x j * b.repr x j * b.repr y j) • ν (fun _ => b j)) =
    ((b.repr x j * b.repr y j * b.repr y j * b.repr y j) • ν (fun _ => b j))
  rw [exchange]

private theorem no_embedding (ν : Product F₃ 4 E)
    (b : Module.Basis ι F₃ E) (hnat : IsNaturalBasis ν b)
    (f : A →ₗ[F₃] E) (hf : Function.Injective f) :
    ¬ PreservesProduct sourceProduct ν f := by
  intro hmul
  have map_tuple (w x y z : A) :
      f ∘ ![w, x, y, z] = ![f w, f x, f y, f z] := by
    funext k
    fin_cases k <;> rfl
  have h₀ : f e₀ = ν ![f e₀, f e₀, f e₀, f e₁] := by
    simpa only [sourceProduct_e₀e₀e₀e₁, map_tuple] using
      hmul ![e₀, e₀, e₀, e₁]
  have h₁ : f 0 = ν ![f e₀, f e₁, f e₁, f e₁] := by
    simpa only [sourceProduct_e₀e₁e₁e₁, map_tuple] using
      hmul ![e₀, e₁, e₁, e₁]
  have he₀ : e₀ = 0 :=
    hf (h₀.trans ((target_frobenius_exchange ν b hnat (f e₀) (f e₁)).trans h₁.symm))
  have h : (1 : F₃) = 0 := congrFun he₀ (0 : Fin 2)
  exact one_ne_zero h

end Target

/-- The unrestricted arity claim over fields of characteristic different from two,
with fixed universe levels for the carrier and basis index of the target. -/
def claim : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (μ : Product K m V), IsSymmetric μ →
        ∃ (E : Type 1) (_ : AddCommGroup E) (_ : Module K E) (ν : Product K m E),
          IsSymmetric ν ∧
          (∃ (ι : Type 2) (b : Module.Basis ι K E), IsNaturalBasis ν b) ∧
          ∃ f : V →ₗ[K] E, Function.Injective f ∧ PreservesProduct μ ν f

theorem result : ¬ claim := by
  intro h
  have hchar : (2 : F₃) ≠ 0 := by decide
  obtain ⟨E, _, _, ν, _, ⟨ι, b, hnat⟩, f, hf, hmul⟩ :=
    h 4 (by decide) F₃ hchar A sourceProduct sourceProduct_symmetric
  exact no_embedding ν b hnat f hf hmul

end D5.S3.QuadraticForms.EvolutionAlgebras.FourAryFrobeniusObstruction
