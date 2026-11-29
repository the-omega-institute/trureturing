/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Minimum evolution envelopes of binary commutative products over the two-element field are unique over the source. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import OmegaBuild.Commands

/-! The two-dimensional case over the two-element field of Costoya, Fernández
Ouaridi and Viruel, Question 5.8 (arXiv:2609.32784v1). Their Theorems 2.1 and
3.5 supply the general existence and dimension bound. Over the two-element
field, the three nonzero coordinate restrictions force all diagonal weights. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction

namespace D5.S3.QuadraticForms.EvolutionAlgebras.F2MinimalEnvelope

abbrev F := ZMod 2

universe u v w z

variable {A : Type u} [AddCommGroup A] [Module F A]
variable {E : Type v} [AddCommGroup E] [Module F E]
variable {G : Type w} [AddCommGroup G] [Module F G]

abbrev Product (V : Type*) [AddCommGroup V] [Module F V] :=
  V →ₗ[F] V →ₗ[F] V

/-- An evolution target with a multiplicative linear injection whose range contains
the target product span. -/
def IsEnvelope (μ : Product A) (ν : Product E) (f : A →ₗ[F] E) : Prop :=
  IsEvolutionAlgebra ν ∧ Function.Injective f ∧
    (∀ x y, f (μ x y) = ν (f x) (f y)) ∧ Annihilator.square ν ≤ LinearMap.range f

private def rows : Fin 3 → Fin 2 → F :=
  ![![1, 0], ![0, 1], ![1, 1]]

private def evalRow (a x : Fin 2 → F) : F :=
  a 0 * x 0 + a 1 * x 1

private theorem evalRow_smul (a x : Fin 2 → F) (t : F) :
    evalRow a (t • x) = t * evalRow a x := by
  simp only [evalRow, Pi.smul_apply, smul_eq_mul, mul_add]
  rw [mul_left_comm (a 0) t, mul_left_comm (a 1) t]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 256 in
/-- Either a pair of source vectors gives a dual basis for the two distinct nonzero
restrictions, or the rows contain all three nonzero restrictions. -/
private theorem rowCases :
    ∀ a : Fin 3 → Fin 2 → F,
      (∀ x : Fin 2 → F, x ≠ 0 → ∃ i : Fin 3, evalRow (a i) x ≠ 0) →
      (∃ x y : Fin 2 → F,
        (∃ i : Fin 3, evalRow (a i) x = 1 ∧ evalRow (a i) y = 0) ∧
        (∃ j : Fin 3, evalRow (a j) x = 0 ∧ evalRow (a j) y = 1) ∧
        ∀ i : Fin 3, evalRow (a i) x = 0 ∨ evalRow (a i) y = 0) ∨
      (∀ j : Fin 3, ∃ i : Fin 3, ∀ k : Fin 2, a i k = rows j k) := by
  decide +kernel

private theorem rows_injective : Function.Injective rows := by
  intro i j h
  have hrows : ∀ i j : Fin 3, (∀ k : Fin 2, rows i k = rows j k) → i = j := by
    decide
  exact hrows i j (congrFun h)

private theorem product_eq_diagonal (b : Module.Basis (Fin 3) F E) (ν : Product E)
    (hoff : ∀ i j, i ≠ j → ν (b i) (b j) = 0) (x y : E) :
    ν x y = ∑ i, (b.repr x i * b.repr y i) • ν (b i) (b i) := by
  classical
  rw [← LinearMap.sum_repr_mul_repr_mul b b (B := ν) x y]
  rw [Finsupp.sum_fintype _ _ (by intro; simp)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.sum_fintype _ _ (by intro; simp), Finset.sum_eq_single i, smul_smul]
  · intro j _ hij
    simp [hoff i j (Ne.symm hij)]
  · simp

private theorem restrict_eq_evalRow (b : Module.Basis (Fin 2) F A)
    (c : Module.Basis (Fin 3) F E) (f : A →ₗ[F] E) (i : Fin 3) (x : Fin 2 → F) :
    c.repr (f (b.equivFun.symm x)) i =
      evalRow (fun k => c.repr (f (b k)) i) x := by
  rw [b.equivFun_symm_apply, Fin.sum_univ_two]
  simp [evalRow, map_add, map_smul, mul_comm]

/-- A three-dimensional envelope of a source with no natural basis has a natural basis
whose coordinate restrictions occur in the order `x₀`, `x₁`, `x₀ + x₁`. -/
private theorem normalized_natural_basis [FiniteDimensional F E]
    {μ : Product A} {ν : Product E} {f : A →ₗ[F] E}
    (comm : ∀ x y, μ x y = μ y x) (hn : ¬IsEvolutionAlgebra μ)
    (b : Module.Basis (Fin 2) F A) (hd : Module.finrank F E = 3)
    (h : IsEnvelope μ ν f) :
    ∃ c : Module.Basis (Fin 3) F E,
      (∀ i j, i ≠ j → ν (c i) (c j) = 0) ∧
      ∀ i k, c.repr (f (b k)) i = rows i k := by
  classical
  obtain ⟨ι, d, hdOff⟩ := h.1.2
  let e := d.indexEquiv (Module.finBasisOfFinrankEq F E hd)
  let c := d.reindex e
  have hcOff : ∀ i j, i ≠ j → ν (c i) (c j) = 0 := by
    intro i j hij
    simp only [c, Module.Basis.reindex_apply]
    exact hdOff _ _ (fun eq => hij (e.symm.injective eq))
  let a (i : Fin 3) (k : Fin 2) := c.repr (f (b k)) i
  have detects : ∀ x : Fin 2 → F, x ≠ 0 → ∃ i : Fin 3, evalRow (a i) x ≠ 0 := by
    intro x hx
    by_contra! hz
    apply hx
    apply b.equivFun.symm.injective
    apply h.2.1
    apply c.repr.injective
    ext i
    change c.repr (f (b.equivFun.symm x)) i = c.repr (f (b.equivFun.symm 0)) i
    rw [restrict_eq_evalRow, map_zero, map_zero, map_zero]
    exact hz i
  rcases rowCases a detects with ⟨x, y, ⟨i, hix, hiy⟩, ⟨j, _, hjy⟩, hz⟩ | hrows
  · exfalso
    apply hn
    have hy : y ≠ 0 := by
      intro he
      simp [he, evalRow] at hjy
    have hxy (t : F) : t • y ≠ x := by
      intro he
      have he' := congrArg (evalRow (a i)) he
      rw [evalRow_smul, hiy, hix, mul_zero] at he'
      exact zero_ne_one he'
    let l : (Fin 2 → F) ≃ₗ[F] A := b.equivFun.symm
    let pair : Fin 2 → (Fin 2 → F) := ![x, y]
    have hi : LinearIndependent F pair := by
      rw [linearIndependent_fin2]
      exact ⟨hy, hxy⟩
    have hi' := hi.map' l.toLinearMap (LinearMap.ker_eq_bot.mpr l.injective)
    let : FiniteDimensional F A := Module.Finite.of_injective b.equivFun.toLinearMap
      b.equivFun.injective
    let B := basisOfLinearIndependentOfCardEqFinrank hi'
      (by simpa using (Module.finrank_eq_card_basis b).symm)
    have hB0 : B 0 = l x := by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      rfl
    have hB1 : B 1 = l y := by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      rfl
    have hmixed : μ (B 0) (B 1) = 0 := by
      rw [hB0, hB1]
      apply h.2.1
      rw [map_zero, h.2.2.1, product_eq_diagonal c ν hcOff]
      apply Finset.sum_eq_zero
      intro i _
      change (c.repr (f (b.equivFun.symm x)) i * c.repr (f (b.equivFun.symm y)) i) • _ = 0
      rw [restrict_eq_evalRow, restrict_eq_evalRow]
      change (evalRow (a i) x * evalRow (a i) y) • _ = 0
      rcases hz i with hzero | hzero <;> simp [hzero]
    refine ⟨comm, Fin 2, B, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hmixed
    · rw [comm]; exact hmixed
    · exact (hij rfl).elim
  · choose pick hpick using hrows
    have hi : Function.Injective pick := by
      intro i j he
      apply rows_injective
      funext k
      rw [← hpick i k, ← hpick j k, he]
    let perm := Equiv.ofBijective pick
      ((Fintype.bijective_iff_injective_and_card pick).2 ⟨hi, rfl⟩)
    refine ⟨c.reindex perm.symm, ?_, ?_⟩
    · intro i j hij
      simpa only [Module.Basis.reindex_apply, Equiv.symm_symm] using
        hcOff (perm i) (perm j) (fun he => hij (perm.injective he))
    · intro i k
      rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
      exact hpick i k

/-- A multiplicative linear equivalence intertwining the specified embeddings. -/
def EquivalentOver (ν : Product E) (ξ : Product G) (f : A →ₗ[F] E) (g : A →ₗ[F] G) : Prop :=
  ∃ e : E ≃ₗ[F] G, (∀ x y, e (ν x y) = ξ (e x) (e y)) ∧ ∀ x, e (f x) = g x

private def transportProduct (e : E ≃ₗ[F] G) (ν : Product E) : Product G :=
  (ν.compr₂ e.toLinearMap).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap

@[simp] private theorem transportProduct_apply (e : E ≃ₗ[F] G) (ν : Product E) (x y : G) :
    transportProduct e ν x y = e (ν (e.symm x) (e.symm y)) := rfl

private theorem evolution_of_equiv (e : E ≃ₗ[F] G)
    {ν : Product E} {ξ : Product G} (hm : ∀ x y, e (ν x y) = ξ (e x) (e y))
    (hν : IsEvolutionAlgebra ν) : IsEvolutionAlgebra ξ := by
  obtain ⟨comm, ι, b, hoff⟩ := hν
  refine ⟨?_, ι, b.map e, ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← hm, ← hm, comm]
  · intro i j hij
    rw [Module.Basis.map_apply, Module.Basis.map_apply, ← hm, hoff i j hij, map_zero]

private theorem transport_envelope (e : E ≃ₗ[F] G) {μ : Product A} {ν : Product E}
    {f : A →ₗ[F] E} (h : IsEnvelope μ ν f) :
    IsEnvelope μ (transportProduct e ν) (e.toLinearMap.comp f) := by
  refine ⟨evolution_of_equiv e (by intro x y; simp) h.1, e.injective.comp h.2.1, ?_, ?_⟩
  · intro x y
    simp [h.2.2.1 x y]
  · rw [Annihilator.square, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨a, ha⟩ := h.2.2.2 (Submodule.subset_span ⟨e.symm x, e.symm y, rfl⟩)
    exact ⟨a, by simp [ha]⟩

private theorem embedding_equiv [FiniteDimensional F E] {μ : Product A} {ν : Product E}
    {f : A →ₗ[F] E} (h : IsEnvelope μ ν f) (hd : Module.finrank F A = Module.finrank F E) :
    ∃ e : A ≃ₗ[F] E, (∀ x, e x = f x) ∧ ∀ x y, e (μ x y) = ν (e x) (e y) := by
  let e := LinearEquiv.ofInjectiveOfFinrankEq f h.2.1 hd
  have he (x : A) : e x = f x := by
    change e.toLinearMap x = f x
    rw [LinearEquiv.coe_ofInjectiveOfFinrankEq]
  exact ⟨e, he, fun x y => by simpa only [he] using h.2.2.1 x y⟩

/-- In dimension two both isomorphisms come from the actual envelope embeddings. -/
private theorem equivalent_of_finrank_two [FiniteDimensional F E] [FiniteDimensional F G]
    {μ : Product A} {ν : Product E} {ξ : Product G} {f : A →ₗ[F] E} {g : A →ₗ[F] G}
    (hA : Module.finrank F A = 2) (hE : Module.finrank F E = 2)
    (hG : Module.finrank F G = 2) (hf : IsEnvelope μ ν f) (hg : IsEnvelope μ ξ g) :
    EquivalentOver ν ξ f g := by
  obtain ⟨e, he, hm⟩ := embedding_equiv hf (hA.trans hE.symm)
  obtain ⟨d, hd, hn⟩ := embedding_equiv hg (hA.trans hG.symm)
  refine ⟨e.symm.trans d, ?_, ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← hm]
    simpa using hn x y
  · intro x
    rw [← he, ← hd]
    simp

private theorem three_evaluations
    (b : Module.Basis (Fin 2) F A) (c : Module.Basis (Fin 3) F E)
    (ν : Product E) (f : A →ₗ[F] E)
    (hoff : ∀ i j, i ≠ j → ν (c i) (c j) = 0)
    (hc : ∀ i k, c.repr (f (b k)) i = rows i k) :
    ν (f (b 0)) (f (b 1)) = ν (c 2) (c 2) ∧
      ν (f (b 0)) (f (b 0)) = ν (c 0) (c 0) + ν (c 2) (c 2) ∧
      ν (f (b 1)) (f (b 1)) = ν (c 1) (c 1) + ν (c 2) (c 2) := by
  have r00 : rows 0 0 = 1 := by decide
  have r01 : rows 0 1 = 0 := by decide
  have r10 : rows 1 0 = 0 := by decide
  have r11 : rows 1 1 = 1 := by decide
  have r20 : rows 2 0 = 1 := by decide
  have r21 : rows 2 1 = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [product_eq_diagonal c ν hoff, Fin.sum_univ_three]
    simp only [hc, r00, r01, r10, r11, r20, r21, mul_zero, zero_mul, one_mul,
      zero_smul, one_smul, zero_add]
  · conv_lhs => rw [product_eq_diagonal c ν hoff, Fin.sum_univ_three]
    simp only [hc, r00, r10, r20, zero_mul, one_mul, zero_smul, one_smul, add_zero]
  · conv_lhs => rw [product_eq_diagonal c ν hoff, Fin.sum_univ_three]
    simp only [hc, r01, r11, r21, zero_mul, one_mul, zero_smul, one_smul, zero_add]

/-- In dimension three, match the coordinate restrictions and recover the basis squares
from the two source squares and the mixed product. -/
private theorem equivalent_of_finrank_three [FiniteDimensional F E] [FiniteDimensional F G]
    {μ : Product A} {ν : Product E} {ξ : Product G} {f : A →ₗ[F] E} {g : A →ₗ[F] G}
    (comm : ∀ x y, μ x y = μ y x) (hn : ¬IsEvolutionAlgebra μ)
    (b : Module.Basis (Fin 2) F A) (hE : Module.finrank F E = 3)
    (hG : Module.finrank F G = 3) (hf : IsEnvelope μ ν f) (hg : IsEnvelope μ ξ g) :
    EquivalentOver ν ξ f g := by
  obtain ⟨c, cOff, hc⟩ := normalized_natural_basis comm hn b hE hf
  obtain ⟨d, dOff, hd⟩ := normalized_natural_basis comm hn b hG hg
  let e := c.equivFun.trans d.equivFun.symm
  have e_basis (i : Fin 3) : e (c i) = d i := by
    apply d.equivFun.injective
    funext j
    change d.equivFun (d.equivFun.symm (c.equivFun (c i))) j = d.equivFun (d i) j
    rw [LinearEquiv.apply_symm_apply, c.equivFun_self, d.equivFun_self]
  have source_eq : e.toLinearMap.comp f = g := by
    apply b.ext
    intro k
    change e (f (b k)) = g (b k)
    apply d.equivFun.injective
    funext i
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      Module.Basis.equivFun_apply, hc, hd]
  have intertwine (x : A) : e (f x) = g x := LinearMap.congr_fun source_eq x
  have agree (x y : A) : e (ν (f x) (f y)) = ξ (g x) (g y) := by
    rw [← hf.2.2.1 x y, ← hg.2.2.1 x y, intertwine]
  obtain ⟨cMixed, cSq0, cSq1⟩ := three_evaluations b c ν f cOff hc
  obtain ⟨dMixed, dSq0, dSq1⟩ := three_evaluations b d ξ g dOff hd
  have weight2 : e (ν (c 2) (c 2)) = ξ (d 2) (d 2) := by
    simpa only [cMixed, dMixed] using agree (b 0) (b 1)
  have weight0 : e (ν (c 0) (c 0)) = ξ (d 0) (d 0) := by
    apply add_right_cancel (b := ξ (d 2) (d 2))
    simpa only [cSq0, dSq0, map_add, weight2] using agree (b 0) (b 0)
  have weight1 : e (ν (c 1) (c 1)) = ξ (d 1) (d 1) := by
    apply add_right_cancel (b := ξ (d 2) (d 2))
    simpa only [cSq1, dSq1, map_add, weight2] using agree (b 1) (b 1)
  have weights : ∀ i : Fin 3, e (ν (c i) (c i)) = ξ (d i) (d i) := by
    intro i
    fin_cases i
    · exact weight0
    · exact weight1
    · exact weight2
  have eq_maps : ν.compr₂ e.toLinearMap = ξ.compl₁₂ e.toLinearMap e.toLinearMap := by
    apply LinearMap.ext_basis c c
    intro i j
    change e (ν (c i) (c j)) = ξ (e (c i)) (e (c j))
    rw [e_basis, e_basis]
    by_cases hij : i = j
    · subst j
      exact weights i
    · rw [cOff i j hij, dOff i j hij, map_zero]
  exact ⟨e, fun x y => LinearMap.congr_fun (LinearMap.congr_fun eq_maps x) y, intertwine⟩

/-- The minimum compares against all finite dimensions using coordinate representatives.
`minimal_le_finrank` transfers the comparison to arbitrary finite-dimensional targets. -/
private def IsCoordinateMinimum [FiniteDimensional F E] (μ : Product A) (ν : Product E) (f : A →ₗ[F] E) : Prop :=
  IsEnvelope μ ν f ∧
    ∀ (n : ℕ) (ξ : Product (Fin n → F)) (g : A →ₗ[F] (Fin n → F)),
      IsEnvelope μ ξ g → Module.finrank F E ≤ n

/-- Every finite-dimensional competitor, in any universe, can be used in the minimum. -/
private theorem minimal_le_finrank [FiniteDimensional F E] [FiniteDimensional F G]
    {μ : Product A} {ν : Product E} {ξ : Product G} {f : A →ₗ[F] E} {g : A →ₗ[F] G}
    (h : IsCoordinateMinimum μ ν f) (hg : IsEnvelope μ ξ g) :
    Module.finrank F E ≤ Module.finrank F G := by
  let b := Module.finBasis F G
  exact h.2 _ _ _ (transport_envelope b.equivFun hg)

/-- The full envelope has least dimension among all finite-dimensional envelopes,
with the competitor carrier in an independently chosen universe. -/
def IsMinimalEnvelope [FiniteDimensional F E]
    (μ : Product A) (ν : Product E) (f : A →ₗ[F] E) : Prop :=
  IsEnvelope μ ν f ∧
    ∀ (H : Type z) [AddCommGroup H] [Module F H] [FiniteDimensional F H]
      (ξ : Product H) (g : A →ₗ[F] H), IsEnvelope μ ξ g →
        Module.finrank F E ≤ Module.finrank F H

/-- Choosing coordinates preserves the comparison against arbitrary finite competitors. -/
private theorem isMinimalEnvelope_iff [FiniteDimensional F E]
    {μ : Product A} {ν : Product E} {f : A →ₗ[F] E} :
    IsCoordinateMinimum μ ν f ↔ IsMinimalEnvelope.{u, v, z} μ ν f := by
  constructor
  · intro h
    exact ⟨h.1, fun H _ _ _ ξ g hg => minimal_le_finrank h hg⟩
  · rintro ⟨h, hmin⟩
    refine ⟨h, fun n ξ g hg => ?_⟩
    let lift : (Fin n → F) ≃ₗ[F] ULift.{z} (Fin n → F) := ULift.moduleEquiv.symm
    let : FiniteDimensional F (ULift.{z} (Fin n → F)) :=
      Module.Finite.of_injective lift.symm.toLinearMap lift.symm.injective
    calc
      Module.finrank F E ≤ Module.finrank F (ULift.{z} (Fin n → F)) :=
        hmin _ _ _ (transport_envelope lift hg)
      _ = n := by rw [← lift.finrank_eq]; simp

private theorem identity_envelope {μ : Product A} (h : IsEvolutionAlgebra μ) :
    IsEnvelope μ μ LinearMap.id :=
  ⟨h, fun _ _ eq => eq, fun _ _ => rfl, by simp⟩

/-- The binary instance of the CFV pair construction. Its image coordinates are
the two source coordinates and their sum. -/
private theorem exists_finrank_three {μ : Product A} (hA : Module.finrank F A = 2)
    (comm : ∀ x y, μ x y = μ y x) :
    ∃ (ν : Product (Fin 3 → F)) (f : A →ₗ[F] (Fin 3 → F)), IsEnvelope μ ν f := by
  let : FiniteDimensional F A := Module.finite_of_finrank_pos (by
    rw [hA]
    decide)
  let b := Module.finBasisOfFinrankEq F A hA
  let coordinate (i : Fin 2) : (Fin 2 → F) →ₗ[F] F := LinearMap.proj i
  let f : A →ₗ[F] (Fin 3 → F) :=
    (LinearMap.pi ![coordinate 0, coordinate 1, coordinate 0 + coordinate 1]).comp
      b.equivFun.toLinearMap
  have f_apply (x : A) : f x = ![b.equivFun x 0, b.equivFun x 1,
      b.equivFun x 0 + b.equivFun x 1] := by
    funext i
    fin_cases i <;> rfl
  have hf : Function.Injective f := by
    intro x y h
    apply b.equivFun.injective
    funext i
    rw [f_apply, f_apply] at h
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  let mixed := μ (b 0) (b 1)
  let c := Pi.basisFun F (Fin 3)
  let decode := c.constr F ![μ (b 0) (b 0) - mixed, μ (b 1) (b 1) - mixed, mixed]
  let ν : Product (Fin 3 → F) := (LinearMap.mul F (Fin 3 → F)).compr₂ (f.comp decode)
  have ν_apply (x y : Fin 3 → F) : ν x y = f (decode (x * y)) := rfl
  have decode_apply (z : Fin 3 → F) :
      decode z = z 0 • (μ (b 0) (b 0) - mixed) +
        z 1 • (μ (b 1) (b 1) - mixed) + z 2 • mixed := by
    simp [decode, Module.Basis.constr_apply_fintype, c, Fin.sum_univ_three]
  have hc (i : Fin 3) : c i = Pi.single i 1 := Pi.basisFun_apply _ _ _
  have off (i j : Fin 3) (hij : i ≠ j) : ν (c i) (c j) = 0 := by
    have zero_product : c i * c j = 0 := by
      funext k
      rw [Pi.mul_apply, hc, hc, Pi.single_apply, Pi.single_apply]
      by_cases hki : k = i
      · subst k
        simp [hij]
      · simp [hki]
    rw [ν_apply, zero_product, map_zero, map_zero]
  have f_zero : f (b 0) = ![1, 0, 1] := by
    rw [f_apply]
    simp [Module.Basis.equivFun_self]
  have f_one : f (b 1) = ![0, 1, 1] := by
    rw [f_apply]
    simp [Module.Basis.equivFun_self]
  have square_zero : f (b 0) * f (b 0) = ![1, 0, 1] := by
    rw [f_zero]
    decide
  have square_one : f (b 1) * f (b 1) = ![0, 1, 1] := by
    rw [f_one]
    decide
  have mixed_product : f (b 0) * f (b 1) = ![0, 0, 1] := by
    rw [f_zero, f_one]
    decide
  have mul_basis (i j : Fin 2) : f (μ (b i) (b j)) = ν (f (b i)) (f (b j)) := by
    fin_cases i <;> fin_cases j <;> change _ = f (decode (_ * _))
    · change f (μ (b 0) (b 0)) = f (decode (f (b 0) * f (b 0)))
      rw [square_zero, decode_apply]
      simp
    · change f (μ (b 0) (b 1)) = f (decode (f (b 0) * f (b 1)))
      rw [mixed_product, decode_apply]
      simp [mixed]
    · change f (μ (b 1) (b 0)) = f (decode (f (b 1) * f (b 0)))
      rw [mul_comm (f (b 1)) (f (b 0)), mixed_product, decode_apply, comm (b 1) (b 0)]
      simp [mixed]
    · change f (μ (b 1) (b 1)) = f (decode (f (b 1) * f (b 1)))
      rw [square_one, decode_apply]
      simp
  have mul_maps : μ.compr₂ f = ν.compl₁₂ f f := LinearMap.ext_basis b b mul_basis
  refine ⟨ν, f, ⟨fun x y => by rw [ν_apply, ν_apply, mul_comm x y], Fin 3, c, off⟩,
    hf, fun x y => LinearMap.congr_fun (LinearMap.congr_fun mul_maps x) y, ?_⟩
  rw [Annihilator.square, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  exact ⟨decode (x * y), (ν_apply x y).symm⟩

/-- A minimum-dimensional full evolution envelope exists on a finite coordinate space. -/
private theorem exists_minimal_envelope {μ : Product A} (hA : Module.finrank F A = 2)
    (comm : ∀ x y, μ x y = μ y x) :
    ∃ (n : ℕ) (ν : Product (Fin n → F)) (f : A →ₗ[F] (Fin n → F)),
      IsCoordinateMinimum μ ν f := by
  classical
  let admissible (n : ℕ) :=
    ∃ (ξ : Product (Fin n → F)) (g : A →ₗ[F] (Fin n → F)), IsEnvelope μ ξ g
  have hex : ∃ n, admissible n := ⟨3, exists_finrank_three hA comm⟩
  obtain ⟨ν, f, hf⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ν, f, hf, ?_⟩
  intro n ξ g hg
  simpa using (Nat.find_min' hex (show admissible n from ⟨ξ, g, hg⟩))

/-- Any two minimum-dimensional full evolution envelopes are isomorphic over the source. -/
private theorem minimal_envelopes_equivalent [FiniteDimensional F A] [FiniteDimensional F E]
    [FiniteDimensional F G] {μ : Product A} {ν : Product E} {ξ : Product G}
    {f : A →ₗ[F] E} {g : A →ₗ[F] G} (hA : Module.finrank F A = 2)
    (comm : ∀ x y, μ x y = μ y x)
    (hf : IsCoordinateMinimum μ ν f) (hg : IsCoordinateMinimum μ ξ g) :
    EquivalentOver ν ξ f g := by
  have lower : 2 ≤ Module.finrank F E := calc
    2 = Module.finrank F A := hA.symm
    _ ≤ Module.finrank F E := LinearMap.finrank_le_finrank_of_injective hf.1.2.1
  obtain ⟨ν₃, f₃, h₃⟩ := exists_finrank_three hA comm
  have upper := hf.2 3 ν₃ f₃ h₃
  have equal := le_antisymm (minimal_le_finrank hf hg.1) (minimal_le_finrank hg hf.1)
  by_cases hE : Module.finrank F E = 2
  · exact equivalent_of_finrank_two hA hE (equal.symm.trans hE) hf.1 hg.1
  · have hE₃ : Module.finrank F E = 3 := by omega
    have hn : ¬ IsEvolutionAlgebra μ := by
      intro he
      have hle := minimal_le_finrank hf (identity_envelope he)
      omega
    exact equivalent_of_finrank_three comm hn (Module.finBasisOfFinrankEq F A hA)
      hE₃ (equal.symm.trans hE₃) hf.1 hg.1

/-- Every two-dimensional commutative bilinear algebra over the two-element field has
a minimum evolution envelope. Any two minimum envelopes are isomorphic by a linear
multiplicative equivalence intertwining the given embeddings. -/
theorem result (μ : Product A) (hA : Module.finrank F A = 2) (comm : ∀ x y, μ x y = μ y x) :
    (∃ (n : ℕ) (ν : Product (Fin n → F)) (f : A →ₗ[F] (Fin n → F)),
      IsMinimalEnvelope.{u, 0, z} μ ν f) ∧
    ∀ (E : Type v) [AddCommGroup E] [Module F E] [FiniteDimensional F E]
      (G : Type w) [AddCommGroup G] [Module F G] [FiniteDimensional F G]
      (ν : Product E) (ξ : Product G) (f : A →ₗ[F] E) (g : A →ₗ[F] G),
      IsMinimalEnvelope.{u, v, z} μ ν f → IsMinimalEnvelope.{u, w, z} μ ξ g →
        EquivalentOver ν ξ f g := by
  let : FiniteDimensional F A := Module.finite_of_finrank_pos (by
    rw [hA]
    decide)
  obtain ⟨n, ν, f, h⟩ := exists_minimal_envelope hA comm
  refine ⟨⟨n, ν, f, isMinimalEnvelope_iff.mp h⟩, fun E _ _ _ G _ _ _ ν ξ f g hf hg => ?_⟩
  exact minimal_envelopes_equivalent hA comm (isMinimalEnvelope_iff.mpr hf)
    (isMinimalEnvelope_iff.mpr hg)

end D5.S3.QuadraticForms.EvolutionAlgebras.F2MinimalEnvelope
