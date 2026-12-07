/- GID: D5/S3/LinearAlgebra/Onsager/LeeDiagonalizability
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Onsager/LeeDiagonalizability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Lie.LieTheorem]
   utility: none
   digest: Lee's four Onsager families act diagonalizably on irreducible modules. -/

import D5.S3.LinearAlgebra.Onsager.PolynomialForm
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Diagonalizability of Lee's four Onsager families

The kernel of evaluation at the regular roots of a finite polynomial quotient
is solvable. The trace-free action factors through those evaluations, where
the adjoint action of each family element has spanning eigenspaces.
-/

open Polynomial LieAlgebra Module.End
open scoped DirectSum Polynomial

namespace LeeOnsager

section ChineseRemainder

variable {F ι : Type*} [Field F] [Finite ι]

/-- Interpolate arbitrary values at a finite injectively indexed family of field elements. -/
private theorem exists_polynomial_eval_eq (a : ι → F) (ha : Function.Injective a) (v : ι → F) :
    ∃ p : F[X], ∀ i, p.eval (a i) = v i := by
  let I (i : ι) : Ideal F[X] := Ideal.span {X - C (a i)}
  have hI : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (pairwise_coprime_X_sub_C ha hij)
  obtain ⟨p, hp⟩ := Ideal.pi_quotient_surjective hI
    (fun i => Ideal.Quotient.mk (I i) (C (v i)))
  refine ⟨p, fun i => ?_⟩
  have h : p - C (v i) ∈ I i :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hp, sub_self])
  have hroot := dvd_iff_isRoot.mp (Ideal.mem_span_singleton.mp h)
  apply sub_eq_zero.mp
  simpa [Polynomial.IsRoot] using hroot

end ChineseRemainder

namespace Form

variable {F R : Type*} [CommRing F] [CommRing R] [Algebra F R] {z : R}

private theorem lie_coeff_mem (I : Ideal R) {x y : Form z}
    (hprod : ∀ j k, x j * y k ∈ I) (i : Fin 3) : ⁅x, y⁆ i ∈ I := by
  have h (j k : Fin 3) : x j * y k - x k * y j ∈ I := I.sub_mem (hprod j k) (hprod k j)
  fin_cases i
  · change -4 * z * (x 0 * y 2 - x 2 * y 0) - 4 * (x 1 * y 2 - x 2 * y 1) ∈ I
    exact I.sub_mem (I.mul_mem_left _ (h 0 2)) (I.mul_mem_left _ (h 1 2))
  · change 4 * (x 0 * y 2 - x 2 * y 0) + 4 * z * (x 1 * y 2 - x 2 * y 1) ∈ I
    exact I.add_mem (I.mul_mem_left _ (h 0 2)) (I.mul_mem_left _ (h 1 2))
  · exact h 0 1

/-- The Lie ideal of forms with every coefficient in the coefficient ideal `I`. -/
private def coeffIdeal (I : Ideal R) : LieIdeal F (Form z) where
  carrier := {x | ∀ i, x i ∈ I}
  zero_mem' i := I.zero_mem
  add_mem' hx hy i := I.add_mem (hx i) (hy i)
  smul_mem' a x hx i := by
    rw [smul_apply, Algebra.smul_def]
    exact I.mul_mem_left _ (hx i)
  lie_mem {x y} hy i := lie_coeff_mem I (fun j k => I.mul_mem_left (x j) (hy k)) i

/-- Bracketing multiplies the coefficient ideals. -/
private theorem lie_coeffIdeal_le (I J : Ideal R) :
    ⁅coeffIdeal (F := F) (z := z) I, coeffIdeal (F := F) (z := z) J⁆ ≤ coeffIdeal (I * J) := by
  apply (LieSubmodule.lie_le_iff _ _ _).mpr
  intro x hx y hy i
  exact lie_coeff_mem (I * J) (fun j k => Ideal.mul_mem_mul (hx j) (hy k)) i

/-- The derived series doubles the coefficient-ideal exponent at each step. -/
private theorem derivedSeriesOfIdeal_coeffIdeal_le (I : Ideal R) (n : ℕ) :
    derivedSeriesOfIdeal F (Form z) n (coeffIdeal I) ≤ coeffIdeal (I ^ (2 ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [derivedSeriesOfIdeal_succ, pow_succ (2 : ℕ), Nat.mul_two, pow_add]
    exact (LieSubmodule.mono_lie ih ih).trans (lie_coeffIdeal_le _ _)

/-- A nilpotent coefficient ideal gives a solvable Lie ideal. -/
private theorem isSolvable_coeffIdeal {I : Ideal R} (hI : IsNilpotent I) :
    IsSolvable (coeffIdeal (F := F) (z := z) I) := by
  obtain ⟨n, hn⟩ := hI
  apply IsSolvable.mk (R := F) (k := n)
  rw [LieIdeal.derivedSeries_eq_bot_iff, eq_bot_iff]
  refine (derivedSeriesOfIdeal_coeffIdeal_le I n).trans ?_
  have hpower : I ^ (2 ^ n) = ⊥ :=
    le_bot_iff.mp ((Ideal.pow_le_pow_right (Nat.lt_two_pow_self (n := n)).le).trans_eq hn)
  rw [hpower]
  intro x hx
  rw [LieSubmodule.mem_bot]
  exact Form.ext fun i => Ideal.mem_bot.mp (hx i)

end Form

section PolynomialQuotient

variable {F : Type*} [Field F] {q : F[X]}

/-- In a split monic polynomial quotient, vanishing at every root implies nilpotence. -/
private theorem isNilpotent_of_root_evaluations_zero (hq : q.Monic) (hs : q.Splits)
    (r : AdjoinRoot q)
    (hr : ∀ z : F, ∀ hz : q.eval z = 0, AdjoinRoot.liftAlgHom q (AlgHom.id F F) z hz r = 0) :
    IsNilpotent r := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  refine ⟨q.roots.card, ?_⟩
  rw [← map_pow, AdjoinRoot.mk_eq_zero]
  have hd : (q.roots.map (X - C ·)).prod ∣
      (q.roots.map (Function.const F p)).prod := by
    apply Multiset.prod_dvd_prod_of_dvd
    intro z hz
    exact dvd_iff_isRoot.mpr (hr z ((mem_roots hq.ne_zero).mp hz))
  rwa [← hs.eq_prod_roots_of_monic hq, Multiset.map_const, Multiset.prod_replicate] at hd

/-- The distinct roots left after discarding the fibers at `1` and `-1`. -/
private noncomputable def regularRoots (q : F[X]) : Finset F := by
  classical
  exact q.roots.toFinset.filter (fun z => z ^ 2 ≠ 1)

private theorem mem_regularRoots {z : F} (hq : q ≠ 0) :
    z ∈ regularRoots q ↔ q.eval z = 0 ∧ z ^ 2 ≠ 1 := by
  classical
  simp [regularRoots, mem_roots hq, Polynomial.IsRoot]

variable [CharZero F] [IsAlgClosed F]

open LieAlgebra.SpecialLinear

/-- Each regular root contributes one copy of `sl₂`. -/
private abbrev RegularFactors (q : F[X]) := ⨁ _ : ↥(regularRoots q), sl (Fin 2) F

/-- The Lie equivalence used to identify the fiber at a regular root with `sl₂`. -/
private noncomputable def regularFiberEquiv (hq : q.Monic) (i : ↥(regularRoots q)) :
    Form (i : F) ≃ₗ⁅F⁆ sl (Fin 2) F :=
  (nonempty_fiberEquivSl2 ((mem_regularRoots hq.ne_zero).mp i.2).2).some

omit [CharZero F] [IsAlgClosed F] in
private theorem regularRoot_sq_ne_one (hq : q.Monic) (i : ↥(regularRoots q)) : (i : F) ^ 2 ≠ 1 :=
  ((mem_regularRoots hq.ne_zero).mp i.2).2

private noncomputable def regularEval (hq : q.Monic) (i : ↥(regularRoots q)) :
    Form (AdjoinRoot.root q) →ₗ⁅F⁆ sl (Fin 2) F :=
  (regularFiberEquiv hq i).toLieHom.comp
    (specializeQuotient F ((mem_regularRoots hq.ne_zero).mp i.2).1)

/-- Simultaneous specialization of the quotient at its distinct regular roots. -/
private noncomputable def regularQuotient (hq : q.Monic) :
    Form (AdjoinRoot.root q) →ₗ⁅F⁆ RegularFactors q := by
  classical
  let e := DirectSum.linearEquivFunOnFintype F ↥(regularRoots q) (fun _ => sl (Fin 2) F)
  refine ⟨e.symm.toLinearMap.comp (LinearMap.pi fun i => (regularEval hq i).toLinearMap), ?_⟩
  intro x y
  apply e.injective
  change e (e.symm (fun i => regularEval hq i ⁅x, y⁆)) =
    e ⁅e.symm (fun i => regularEval hq i x), e.symm (fun i => regularEval hq i y)⁆
  rw [e.apply_symm_apply]
  funext i
  exact ((regularEval hq i).map_lie x y).trans (by
    change ⁅regularEval hq i x, regularEval hq i y⁆ =
      ⁅e.symm (fun j => regularEval hq j x) i, e.symm (fun j => regularEval hq j y) i⁆
    rw [show e.symm (fun j => regularEval hq j x) i = regularEval hq i x from
      congrFun (e.apply_symm_apply (fun j => regularEval hq j x)) i]
    rw [show e.symm (fun j => regularEval hq j y) i = regularEval hq i y from
      congrFun (e.apply_symm_apply (fun j => regularEval hq j y)) i])

private theorem regularQuotient_apply (hq : q.Monic) (x : Form (AdjoinRoot.root q))
    (i : ↥(regularRoots q)) : regularQuotient hq x i = regularEval hq i x := by
  classical
  exact congrFun ((DirectSum.linearEquivFunOnFintype F ↥(regularRoots q)
    (fun _ => sl (Fin 2) F)).apply_symm_apply (fun j => regularEval hq j x)) i

/-- The component of a reduced polynomial form is its evaluation at that root. -/
private theorem regularQuotient_reduce_apply (hq : q.Monic) (x : Loop F) (i : ↥(regularRoots q)) :
    regularQuotient hq (reduce q x) i = regularFiberEquiv hq i (specialize F (i : F) x) := by
  rw [regularQuotient_apply]
  rfl

/-- The finite family of regular evaluations is jointly surjective by CRT. -/
private theorem regularQuotient_surjective (hq : q.Monic) :
    Function.Surjective (regularQuotient hq) := by
  classical
  intro v
  let e := regularFiberEquiv hq
  choose p hp using fun j : Fin 3 =>
    exists_polynomial_eval_eq (fun i : ↥(regularRoots q) => (i : F)) Subtype.val_injective
      (fun i => (e i).symm (v i) j)
  refine ⟨reduce q p, DFinsupp.ext fun i => ?_⟩
  rw [regularQuotient_apply]
  change e i (specializeQuotient F _ (reduce q p)) = v i
  rw [← (e i).apply_symm_apply (v i)]
  apply congrArg (e i)
  apply Form.ext
  exact fun j => hp j i

/-- After two derived steps, regular and exceptional evaluations all vanish on the kernel. -/
private theorem derived_two_le_coeff_nilradical (hq : q.Monic) :
    derivedSeriesOfIdeal F (Form (AdjoinRoot.root q)) 2 (regularQuotient hq).ker ≤
      Form.coeffIdeal (nilradical (AdjoinRoot q)) := by
  classical
  let K := (regularQuotient hq).ker
  intro x hx j
  apply mem_nilradical.mpr
  apply isNilpotent_of_root_evaluations_zero hq (IsAlgClosed.splits q)
  intro z hz
  change specializeQuotient F hz x j = 0
  by_cases he : z ^ 2 = 1
  · let f := (specializeQuotient F hz).comp K.incl
    have hmap : (derivedSeries F K 2).map f ≤ derivedSeries F (Form z) 2 :=
      LieIdeal.derivedSeries_map_le 2
    rw [Form.derivedSeries_two_eq_bot he] at hmap
    have hmem : f ⟨x, derivedSeriesOfIdeal_le_self K 2 hx⟩ ∈
        (derivedSeries F K 2).map f := LieIdeal.mem_map (by
      rwa [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap])
    have hz0 := hmap hmem
    rw [LieSubmodule.mem_bot] at hz0
    exact congrArg (fun a : Form z => a j) hz0
  · let i : ↥(regularRoots q) := ⟨z, (mem_regularRoots hq.ne_zero).mpr ⟨hz, he⟩⟩
    have hK : regularQuotient hq x = 0 := derivedSeriesOfIdeal_le_self K 2 hx
    have hi := congrArg (fun a : RegularFactors q => a i) hK
    rw [regularQuotient_apply] at hi
    let e : Form z ≃ₗ⁅F⁆ sl (Fin 2) F := (nonempty_fiberEquivSl2 he).some
    have hzero : specializeQuotient F hz x = 0 := e.injective (by
      rw [map_zero]
      exact hi)
    exact congrArg (fun a : Form z => a j) hzero

/-- The map to the sum of regular `sl₂` fibers has solvable kernel. -/
private theorem regularQuotient_ker_isSolvable (hq : q.Monic) :
    IsSolvable (regularQuotient hq).ker := by
  let R := AdjoinRoot q
  let : Module.Finite F R := hq.finite_adjoinRoot
  let : IsNoetherianRing R := IsNoetherianRing.of_finite F R
  let I : LieIdeal F (Form (AdjoinRoot.root q)) := Form.coeffIdeal (nilradical R)
  let : IsSolvable I := Form.isSolvable_coeffIdeal (IsNoetherianRing.isNilpotent_nilradical R)
  obtain ⟨n, hn⟩ := IsSolvable.solvable F I
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  apply IsSolvable.mk (R := F) (k := n + 2)
  rw [LieIdeal.derivedSeries_eq_bot_iff, derivedSeriesOfIdeal_add, eq_bot_iff, ← hn]
  exact derivedSeriesOfIdeal_mono (derived_two_le_coeff_nilradical hq) n

end PolynomialQuotient

section Descent

variable {F L Q M : Type*} [Field F]
variable [LieRing L] [LieAlgebra F L] [LieRing Q] [LieAlgebra F Q]
variable [LieRing M] [LieAlgebra F M]

/-- A Lie homomorphism descends along a surjective homomorphism whose kernel it kills. -/
private theorem exists_lieHom_factor (f : L →ₗ⁅F⁆ Q) (hf : Function.Surjective f) (g : L →ₗ⁅F⁆ M)
    (hker : f.ker ≤ g.ker) : ∃ t : Q →ₗ⁅F⁆ M, t.comp f = g := by
  let e : (L ⧸ f.ker) ≃ₗ[F] Q := f.toLinearMap.quotKerEquivOfSurjective hf
  have hlin : f.ker.toSubmodule ≤ g.toLinearMap.ker := hker
  let lift := f.ker.toSubmodule.liftQ g.toLinearMap hlin
  let t := lift.comp e.symm.toLinearMap
  have ht (x : L) : t (f x) = g x := by
    change lift (e.symm (f x)) = g x
    have he : e (f.ker.toSubmodule.mkQ x) = f x := rfl
    rw [← he, e.symm_apply_apply]
    rfl
  refine ⟨{ t with map_lie' := ?_ }, LieHom.ext ht⟩
  intro u v
  obtain ⟨x, rfl⟩ := hf u
  obtain ⟨y, rfl⟩ := hf v
  change t ⁅f x, f y⁆ = ⁅t (f x), t (f y)⁆
  rw [← f.map_lie, ht, ht, ht, g.map_lie]

end Descent

section ScalarAction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F L V : Type*} [Field F] [CharZero F] [IsAlgClosed F]
variable [LieRing L] [LieAlgebra F L]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]

variable [LieRingModule L V] [LieModule F L V]

/-- A solvable ideal acts by a single weight on a finite-dimensional irreducible module. -/
private theorem exists_scalar_action_of_isSolvable_ideal
    (hsimple : ∀ W : LieSubmodule F L V, Nontrivial W → W = ⊤)
    (I : LieIdeal F L) [IsSolvable I] [Nontrivial V] :
    ∃ χ : Module.Dual F I, ∀ y : I, ∀ v : V, ⁅(y : L), v⁆ = χ y • v := by
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable (k := F) (L := I) (V := V)
  let W : LieSubmodule F L V := LieModule.weightSpaceOfIsLieTower F V χ
  have htop : W = ⊤ := hsimple W hχ
  refine ⟨χ, fun y v => ?_⟩
  have hv : v ∈ W := htop ▸ LieSubmodule.mem_top v
  exact (LieModule.mem_weightSpace χ v).mp hv y

end ScalarAction

section Trace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F V : Type*} [Field F] [CharZero F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V]

/-- The trace divided by the positive dimension of the representation. -/
private noncomputable def traceScalar : Module.End F V →ₗ[F] F :=
  ((Module.finrank F V : F)⁻¹) • LinearMap.trace F V

@[simp] private theorem traceScalar_smul_one (c : F) :
    traceScalar (V := V) (c • (1 : Module.End F V)) = c := by
  have hd : (Module.finrank F V : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Module.finrank_pos)
  simp only [traceScalar, LinearMap.smul_apply, smul_eq_mul, map_smul, LinearMap.trace_one]
  field_simp

/-- Removing the trace scalar is a Lie homomorphism on endomorphisms. -/
private noncomputable def traceZeroPart : Module.End F V →ₗ⁅F⁆ Module.End F V where
  toLinearMap := LinearMap.id - (LinearMap.toSpanSingleton F _ 1).comp traceScalar
  map_lie' := by
    intro x y
    have htrace : traceScalar (V := V) ⁅x, y⁆ = 0 := by
      simp [traceScalar, Ring.lie_def, LinearMap.trace_mul_comm F x y]
    have hcentral (z : Module.End F V) : ⁅(1 : Module.End F V), z⁆ = 0 := by
      simp [Ring.lie_def]
    have hcentral' (z : Module.End F V) : ⁅z, (1 : Module.End F V)⁆ = 0 := by
      simp [Ring.lie_def]
    change ⁅x, y⁆ - traceScalar ⁅x, y⁆ • 1 =
      ⁅x - traceScalar x • 1, y - traceScalar y • 1⁆
    simp [htrace, lie_sub, sub_lie, lie_smul, smul_lie, hcentral, hcentral']

omit [CharZero F] [Module.Finite F V] [Nontrivial V] in
private theorem traceZeroPart_apply (x : Module.End F V) :
    traceZeroPart x = x - traceScalar x • 1 := rfl

end Trace

section Irreducible

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F V : Type*} [Field F] [CharZero F] [IsAlgClosed F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V]
variable [LieRingModule (Loop F) V] [LieModule F (Loop F) V]
variable [IsSimpleOrder (LieSubmodule F (Loop F) V)]

/-- Up to its trace scalar, every finite-dimensional irreducible action of the
Onsager algebra factors through the sum of the regular evaluations. -/
private theorem exists_irreducible_action_factorization :
    ∃ (q : F[X]) (hq : q.Monic), (Polynomial.X ^ 2 - 1) ∣ q ∧
      ∃ τ : RegularFactors q →ₗ⁅F⁆ Module.End F V,
        ∀ x : Loop F, LieModule.toEnd F (Loop F) V x =
          τ (regularQuotient hq (reduce q x)) +
            traceScalar (LieModule.toEnd F (Loop F) V x) • 1 := by
  let ρ := LieModule.toEnd F (Loop F) V
  obtain ⟨q, hq, hdiv, _, σ, hσ⟩ := exists_finite_polynomial_factorization ρ
  let Q := Form (AdjoinRoot.root q)
  let : LieRingModule Q V := LieRingModule.compLieHom V σ
  let : LieModule F Q V := LieModule.compLieHom V σ
  have hact (x : Loop F) (v : V) : ⁅reduce q x, v⁆ = ⁅x, v⁆ :=
    congrArg (fun f : Loop F →ₗ⁅F⁆ Module.End F V => f x v) hσ
  let K := (regularQuotient hq).ker
  let : IsSolvable K := regularQuotient_ker_isSolvable hq
  have hsimple (W : LieSubmodule F Q V) (hW : Nontrivial W) : W = ⊤ := by
    let U : LieSubmodule F (Loop F) V :=
      { W.toSubmodule with
        lie_mem := fun {x v} hv => (hact x v) ▸ W.lie_mem (x := reduce q x) hv }
    have hU : Nontrivial U := hW
    have hu : U = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top U).resolve_left (by
      intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : U)
      apply hv
      apply Subtype.ext
      have hv0 : (v.val : V) = 0 := by
        have hmem : (v.val : V) ∈ (⊥ : LieSubmodule F (Loop F) V) := h ▸ v.property
        rwa [LieSubmodule.mem_bot] at hmem
      exact hv0)
    apply eq_top_iff.mpr
    intro v _
    change v ∈ U
    rw [hu]
    exact LieSubmodule.mem_top v
  obtain ⟨χ, hχ⟩ := exists_scalar_action_of_isSolvable_ideal hsimple K
  let g := (traceZeroPart (F := F) (V := V)).comp σ
  have hk : K ≤ g.ker := by
    intro y hy
    have he (v : V) : σ y v = χ ⟨y, hy⟩ • v := hχ ⟨y, hy⟩ v
    have hs : σ y = χ ⟨y, hy⟩ • (1 : Module.End F V) := LinearMap.ext he
    change traceZeroPart (σ y) = 0
    rw [traceZeroPart_apply, hs, traceScalar_smul_one, sub_self]
  obtain ⟨τ, hτ⟩ := exists_lieHom_factor (regularQuotient hq)
    (regularQuotient_surjective hq) g hk
  refine ⟨q, hq, hdiv, τ, fun x => ?_⟩
  have h₁ := LieHom.congr_fun hτ (reduce q x)
  have h₂ := LieHom.congr_fun hσ x
  change τ (regularQuotient hq (reduce q x)) = traceZeroPart (σ (reduce q x)) at h₁
  change σ (reduce q x) = ρ x at h₂
  rw [h₁, h₂, traceZeroPart_apply, sub_add_cancel]

end Irreducible

namespace Form

section Adjoint

variable {F : Type*} [Field F] {z : F}

private lemma lie_apply_zero (x y : Form z) :
    ⁅x, y⁆ 0 = -4 * z * (x 0 * y 2 - x 2 * y 0) - 4 * (x 1 * y 2 - x 2 * y 1) := rfl
private lemma lie_apply_one (x y : Form z) :
    ⁅x, y⁆ 1 = 4 * (x 0 * y 2 - x 2 * y 0) + 4 * z * (x 1 * y 2 - x 2 * y 1) := rfl
private lemma lie_apply_two (x y : Form z) :
    ⁅x, y⁆ 2 = x 0 * y 1 - x 1 * y 0 := rfl

private def quadratic (x : Form z) : F :=
  x 0 ^ 2 + x 1 ^ 2 + 2 * z * x 0 * x 1 + 4 * (z ^ 2 - 1) * x 2 ^ 2

/-- The cubic relation for the adjoint of any element of the polynomial form's fiber. -/
private theorem ad_cube (x : Form z) :
    (ad F (Form z) x) ^ 3 = (4 * quadratic x) • ad F (Form z) x := by
  apply LinearMap.ext
  intro y
  change ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = (4 * quadratic x) • ⁅x, y⁆
  apply Form.ext
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [lie_apply_zero, lie_apply_one, lie_apply_two, quadratic,
      Form.smul_apply, smul_eq_mul] <;> ring

private lemma ad_isSemisimple_of_quadratic_ne_zero [CharZero F] (x : Form z)
    (hx : quadratic x ≠ 0) : (ad F (Form z) x).IsSemisimple := by
  let c := 4 * quadratic x
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) hx
  let p : F[X] := X * (X ^ 2 - Polynomial.C c)
  have hcoprime : IsCoprime (X : F[X]) (X ^ 2 - Polynomial.C c) := by
    use Polynomial.C c⁻¹ * X, -Polynomial.C c⁻¹
    calc
      Polynomial.C c⁻¹ * X * X + -Polynomial.C c⁻¹ * (X ^ 2 - Polynomial.C c) =
          Polynomial.C c⁻¹ * Polynomial.C c := by ring
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  have hsep : p.Separable := separable_X.mul
    (separable_X_pow_sub_C c (by norm_num : ((2 : ℕ) : F) ≠ 0) hc) hcoprime
  apply isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
  let T := ad F (Form z) x
  change aeval T (X * (X ^ 2 - Polynomial.C c)) = 0
  rw [map_mul, map_sub, map_pow, aeval_X, aeval_C, mul_sub, ← Algebra.commutes,
    ← Algebra.smul_def, ← pow_succ', show (2 + 1 : ℕ) = 3 by decide, ad_cube, sub_self]

/-- At a regular root, each of Lee's four families has semisimple adjoint action. -/
private theorem family_ad_isSemisimple [CharZero F] (hz : z ^ 2 ≠ 1) (k : ℕ) :
    let (a, b, psi) := families (z := z) (2⁻¹ : F) k
    (ad F (Form z) a).IsSemisimple ∧ (ad F (Form z) b).IsSemisimple ∧
      (ad F (Form z) psi).IsSemisimple ∧
      (ad F (Form z) (tildeFamily (z := z) (2⁻¹ : F) k)).IsSemisimple := by
  have hhalf : 2 * (2⁻¹ : F) = 1 := by norm_num
  have hne : 1 + z ≠ 0 := by
    intro he
    apply hz
    linear_combination (z - 1) * he
  dsimp only
  rw [families_eq hhalf, tildeFamily_eq hhalf]
  dsimp only
  simp only [map_smul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply IsSemisimple_smul <;>
    apply ad_isSemisimple_of_quadratic_ne_zero
  · simp [quadratic, A]
  · simp [quadratic, B]
  · convert pow_ne_zero 2 hne using 1
    simp [quadratic, A, B, C, smul_eq_mul]
    ring
  · convert pow_ne_zero 2 hne using 1
    simp [quadratic, A, B, C, smul_eq_mul]
    ring

end Adjoint

end Form

section AdjointDirectSum

variable {F ι : Type*} [Field F] [IsAlgClosed F]
variable {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra F (L i)]
variable [Finite ι] [∀ i, Module.Finite F (L i)]

/-- The adjoint eigenvectors span a finite direct sum when they span every factor. -/
private theorem iSup_eigenspace_ad_directSum_eq_top (x : ⨁ i, L i)
    (h : ∀ i, (ad F (L i) (x i)).IsSemisimple) :
    (⨆ μ : F, (ad F (⨁ i, L i) x).eigenspace μ) = ⊤ := by
  classical
  let E := ⨆ μ : F, (ad F (⨁ i, L i) x).eigenspace μ
  apply eq_top_iff.mpr
  intro y _
  change y ∈ E
  have hcomponent (i : ι) : ∀ v : L i, DirectSum.of L i v ∈ E := by
    have hle : (⨆ μ : F, (ad F (L i) (x i)).eigenspace μ) ≤
        E.comap (DirectSum.lof F ι L i) := by
      apply iSup_le
      intro μ v hv
      apply Submodule.mem_iSup_of_mem μ
      apply mem_eigenspace_iff.mpr
      have he := mem_eigenspace_iff.mp hv
      change ⁅x, DirectSum.of L i v⁆ = μ • DirectSum.of L i v
      ext j
      change ⁅x j, DirectSum.of L i v j⁆ = μ • DirectSum.of L i v j
      by_cases hji : j = i
      · subst j
        simpa [DirectSum.of_eq_same] using he
      · simp [DirectSum.of_eq_of_ne _ _ _ hji]
    rw [(h i).iSup_eigenspace_eq_top] at hle
    exact fun v => hle (Submodule.mem_top (x := v))
  let := Fintype.ofFinite ι
  rw [← DirectSum.sum_univ_of y]
  exact E.sum_mem fun i _ => hcomponent i (y i)

end AdjointDirectSum

section Eigenvectors

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F L Q V : Type*} [Field F] [IsAlgClosed F]
variable [LieRing L] [LieAlgebra F L] [LieRing Q] [LieAlgebra F Q]
variable [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V]
variable [LieRingModule L V] [LieModule F L V]
variable [IsSimpleOrder (LieSubmodule F L V)]

/-- An adjoint eigenbasis in the quotient forces an eigenbasis on an
irreducible module whose action factors through that quotient up to scalars. -/
private theorem iSup_eigenspace_eq_top_of_ad_quotient
    (f : L →ₗ⁅F⁆ Q) (τ : Q →ₗ⁅F⁆ Module.End F V) (c : L → F)
    (ha : ∀ a : L, LieModule.toEnd F L V a = τ (f a) + c a • 1)
    (x : L) (hx : (⨆ μ : F, (ad F Q (f x)).eigenspace μ) = ⊤) :
    (⨆ μ : F, (LieModule.toEnd F L V x).eigenspace μ) = ⊤ := by
  let T := LieModule.toEnd F L V x
  let E := ⨆ ν : F, T.eigenspace ν
  have hshift (y : Q) (μ : F) (hy : y ∈ (ad F Q (f x)).eigenspace μ)
      (v : V) (ν : F) (hv : v ∈ T.eigenspace ν) :
      τ y v ∈ T.eigenspace (μ + ν) := by
    apply mem_eigenspace_iff.mpr
    have hcomm : T * τ y - τ y * T = μ • τ y := by
      change ⁅T, τ y⁆ = μ • τ y
      change ⁅LieModule.toEnd F L V x, τ y⁆ = _
      rw [ha x, add_lie, smul_lie, show ⁅(1 : Module.End F V), τ y⁆ = 0 by
        simp [Ring.lie_def], smul_zero, add_zero, ← τ.map_lie]
      change τ (ad F Q (f x) y) = μ • τ y
      rw [mem_eigenspace_iff.mp hy, map_smul]
    have he := LinearMap.congr_fun hcomm v
    change T (τ y v) - τ y (T v) = μ • τ y v at he
    rw [mem_eigenspace_iff.mp hv, map_smul] at he
    rw [add_smul, ← he, sub_add_cancel]
  have hpres (y : Q) (v : V) (hv : v ∈ E) : τ y v ∈ E := by
    have hmem : y ∈ ⨆ μ : F, (ad F Q (f x)).eigenspace μ := hx ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun y => τ y v ∈ E) hmem ?_ ?_ ?_
    · intro μ y hy
      refine Submodule.iSup_induction _ (motive := fun v => τ y v ∈ E) hv ?_ ?_ ?_
      · intro ν v hv
        exact Submodule.mem_iSup_of_mem (μ + ν) (hshift y μ hy v ν hv)
      · rw [map_zero]
        exact E.zero_mem
      · intro a b ha hb
        rw [map_add]
        exact E.add_mem ha hb
    · rw [map_zero, LinearMap.zero_apply]
      exact E.zero_mem
    · intro a b ha hb
      rw [map_add, LinearMap.add_apply]
      exact E.add_mem ha hb
  let W : LieSubmodule F L V :=
    { E with
      lie_mem := by
        intro a v hv
        change (LieModule.toEnd F L V a) v ∈ E
        rw [ha a, LinearMap.add_apply]
        exact E.add_mem (hpres (f a) v hv) (E.smul_mem (c a) hv) }
  have htop : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left (by
    intro h
    obtain ⟨ν, hν⟩ := exists_hasEigenvalue_of_genEigenspace_eq_top ⊤
      (iSup_maxGenEigenspace_eq_top T)
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hν
    have hmem : v ∈ W := Submodule.mem_iSup_of_mem ν hv
    exact hv0 ((LieSubmodule.eq_bot_iff W).mp h v hmem))
  exact congrArg LieSubmodule.toSubmodule htop

end Eigenvectors

section LeeFamilies

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type*} [Field F] [CharZero F]

private theorem specialize_families (z : F) (k : ℕ) :
    let (a, b, psi) := Form.families (z := (X : F[X])) (Polynomial.C (2⁻¹ : F)) k
    (specialize F z a, specialize F z b, specialize F z psi,
      specialize F z (Form.tildeFamily (Polynomial.C (2⁻¹ : F)) k)) =
    let (a, b, psi) := Form.families (z := z) (2⁻¹ : F) k
    (a, b, psi, Form.tildeFamily (2⁻¹ : F) k) := by
  have hF : 2 * (2⁻¹ : F) = 1 := by norm_num
  have hP : 2 * Polynomial.C (2⁻¹ : F) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul, hF, map_one]
  have hscale (p : F[X]) (x : Loop F) :
      specialize F z (p • x) = p.eval z • specialize F z x :=
    Form.ext fun i => eval_mul
  have hA : specialize F z Form.A = Form.A := by
    apply Form.ext
    intro i
    fin_cases i <;> simp [specialize, Form.A]
  have hB : specialize F z Form.B = Form.B := by
    apply Form.ext
    intro i
    fin_cases i <;> simp [specialize, Form.B]
  have hC : specialize F z Form.C = Form.C := by
    apply Form.ext
    intro i
    fin_cases i <;> simp [specialize, Form.C]
  dsimp only
  rw [Form.families_eq hP, Form.tildeFamily_eq hP, Form.families_eq hF, Form.tildeFamily_eq hF]
  simp [hscale, hA, hB, hC]

variable [IsAlgClosed F]

private theorem family_specializations_ad_isSemisimple {q : F[X]} (hq : q.Monic)
    (x : Loop F) (hx : ∀ i : ↥(regularRoots q),
      (ad F (Form (i : F)) (specialize F (i : F) x)).IsSemisimple) :
    (⨆ μ : F, (ad F (RegularFactors q) (regularQuotient hq (reduce q x))).eigenspace μ) = ⊤ := by
  classical
  apply iSup_eigenspace_ad_directSum_eq_top
  intro i
  rw [regularQuotient_reduce_apply]
  let e := regularFiberEquiv hq i
  let a := specialize F (i : F) x
  have he : e.toLinearEquiv.toLinearMap ∘ₗ (ad F _ a) =
      (ad F _ (e a)) ∘ₗ e.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro y
    exact e.map_lie a y
  exact (LinearEquiv.isSemisimple_iff _ _ e.toLinearEquiv he).mp (hx i)

variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V]
variable [LieRingModule (Loop F) V] [LieModule F (Loop F) V]
variable [IsSimpleOrder (LieSubmodule F (Loop F) V)]

/-- All four elements in Lee's (62) act diagonalizably at every index on any
finite-dimensional irreducible Onsager module over an algebraically closed field
of characteristic zero. Each equality says that the eigenspaces span the module. -/
private theorem families_act_diagonalizably (k : ℕ) :
    let (a, b, psi) := Form.families (z := (X : F[X])) (Polynomial.C (2⁻¹ : F)) k
    let rho := LieModule.toEnd F (Loop F) V
    (⨆ μ : F, (rho a).eigenspace μ) = ⊤ ∧
      (⨆ μ : F, (rho b).eigenspace μ) = ⊤ ∧
      (⨆ μ : F, (rho psi).eigenspace μ) = ⊤ ∧
      (⨆ μ : F, (rho (Form.tildeFamily (Polynomial.C (2⁻¹ : F)) k)).eigenspace μ) = ⊤ := by
  dsimp only
  obtain ⟨q, hq, _, τ, ha⟩ := exists_irreducible_action_factorization (F := F) (V := V)
  let f := (regularQuotient hq).comp (reduce q)
  have haction (x : Loop F) (hx : ∀ i : ↥(regularRoots q),
      (ad F (Form (i : F)) (specialize F (i : F) x)).IsSemisimple) :
      (⨆ μ : F, (LieModule.toEnd F (Loop F) V x).eigenspace μ) = ⊤ :=
    iSup_eigenspace_eq_top_of_ad_quotient f τ _ ha x
      (family_specializations_ad_isSemisimple hq x hx)
  have hlocal (i : ↥(regularRoots q)) :
      let (a, b, psi) := Form.families (z := (X : F[X])) (Polynomial.C (2⁻¹ : F)) k
      let T := (ad F (Form (i : F))).comp (specialize F (i : F))
      (T a).IsSemisimple ∧ (T b).IsSemisimple ∧ (T psi).IsSemisimple ∧
        (T (Form.tildeFamily (Polynomial.C (2⁻¹ : F)) k)).IsSemisimple := by
    have h := Form.family_ad_isSemisimple (regularRoot_sq_ne_one hq i) k
    have he := specialize_families (F := F) (i : F) k
    dsimp only [LieHom.comp_apply] at he h ⊢
    simp only [Prod.mk.injEq] at he
    obtain ⟨h₁, h₂, h₃, h₄⟩ := he
    rw [h₁, h₂, h₃, h₄]
    exact h
  exact ⟨haction _ (fun i => (hlocal i).1),
    haction _ (fun i => (hlocal i).2.1),
    haction _ (fun i => (hlocal i).2.2.1),
    haction _ (fun i => (hlocal i).2.2.2)⟩

end LeeFamilies

section LaurentSource

open scoped Matrix LaurentPolynomial
open LaurentPolynomial (T)

attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : Type*) [Field F] [CharZero F]

/-- The Laurent matrix Lie algebra generated by the matrices in Lee's (27). -/
noncomputable abbrev SourceAlgebra :=
  LieSubalgebra.lieSpan F (Matrix (Fin 2) (Fin 2) F[T;T⁻¹])
    {!![0, 1; 1, 0], !![0, T 1; T (-1), 0]}

/-- Lee's Laurent embedding with its codomain restricted to the generated algebra. -/
private noncomputable def sourceEquiv : Loop F ≃ₗ⁅F⁆ SourceAlgebra F := by
  let f := laurentEmbedding F
  let g : Loop F →ₗ⁅F⁆ SourceAlgebra F :=
    (LieSubalgebra.inclusion (laurentEmbedding_range F).le).comp f.rangeRestrict
  refine LieEquiv.ofBijective g ⟨fun x y h => laurentEmbedding_injective F
    (congrArg Subtype.val h), ?_⟩
  intro y
  have hy : (y : Matrix (Fin 2) (Fin 2) F[T;T⁻¹]) ∈ f.range := by
    rw [laurentEmbedding_range F]
    exact y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

variable {F} [IsAlgClosed F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V]
variable [LieRingModule (SourceAlgebra F) V] [LieModule F (SourceAlgebra F) V]
variable [IsSimpleOrder (LieSubmodule F (SourceAlgebra F) V)]

/-- The four families in Lee's (62) act diagonalizably on every finite-dimensional
irreducible module for the Laurent matrix Lie algebra in (27). -/
theorem source_families_act_diagonalizably (k : ℕ) :
    let H := LaurentPolynomial.C (2⁻¹ : F)
    let w := (-(1 + laurentZ F) * H) ^ k
    let t : F[T;T⁻¹] := T 1
    let u : F[T;T⁻¹] := T (-1)
    let ρ := LieModule.toEnd F (SourceAlgebra F) V
    ∃ a b psi tilde : SourceAlgebra F,
      (a : Matrix (Fin 2) (Fin 2) F[T;T⁻¹]) = w • !![0, 1; 1, 0] ∧
      (b : Matrix (Fin 2) (Fin 2) F[T;T⁻¹]) = w • !![0, t; u, 0] ∧
      (psi : Matrix (Fin 2) (Fin 2) F[T;T⁻¹]) =
        (w * H) • !![(t - u) * H, 1 + t; 1 + u, (u - t) * H] ∧
      (tilde : Matrix (Fin 2) (Fin 2) F[T;T⁻¹]) =
        (w * H) • !![(u - t) * H, 1 + t; 1 + u, (t - u) * H] ∧
      (⨆ μ : F, (ρ a).eigenspace μ) = ⊤ ∧
      (⨆ μ : F, (ρ b).eigenspace μ) = ⊤ ∧
      (⨆ μ : F, (ρ psi).eigenspace μ) = ⊤ ∧
      (⨆ μ : F, (ρ tilde).eigenspace μ) = ⊤ := by
  let e := (sourceEquiv F).toLieHom
  let : LieRingModule (Loop F) V := LieRingModule.compLieHom V e
  let : LieModule F (Loop F) V := LieModule.compLieHom V e
  let : IsSimpleOrder (LieSubmodule F (Loop F) V) :=
    { toNontrivial := nontrivial_of_ne ⊥ ⊤ (by
        intro h
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        refine hv ((LieSubmodule.eq_bot_iff _).mp h.symm v (LieSubmodule.mem_top v)))
      eq_bot_or_eq_top := by
        intro W
        let U : LieSubmodule F (SourceAlgebra F) V :=
          { W.toSubmodule with
            lie_mem := by
              intro x v hv
              obtain ⟨y, rfl⟩ := (sourceEquiv F).surjective x
              exact W.lie_mem (x := y) hv }
        rcases IsSimpleOrder.eq_bot_or_eq_top U with h | h
        · have he := congrArg (fun S : LieSubmodule F (SourceAlgebra F) V => S.toSubmodule) h
          exact Or.inl (LieSubmodule.toSubmodule_injective he)
        · have he := congrArg (fun S : LieSubmodule F (SourceAlgebra F) V => S.toSubmodule) h
          exact Or.inr (LieSubmodule.toSubmodule_injective he) }
  let fam := Form.families (z := (X : F[X])) (Polynomial.C (2⁻¹ : F)) k
  let a := fam.1
  let b := fam.2.1
  let psi := fam.2.2
  let tilde : Loop F := Form.tildeFamily (Polynomial.C (2⁻¹ : F)) k
  have hm := laurentEmbedding_families F k
  dsimp only at hm
  simp only [Prod.mk.injEq] at hm
  obtain ⟨ha, hb, hp, ht⟩ := hm
  obtain ⟨hA, hB, hPsi, hTilde⟩ := families_act_diagonalizably (F := F) (V := V) k
  exact ⟨e a, e b, e psi, e tilde, ha, hb, hp, ht, hA, hB, hPsi, hTilde⟩

end LaurentSource

end LeeOnsager
