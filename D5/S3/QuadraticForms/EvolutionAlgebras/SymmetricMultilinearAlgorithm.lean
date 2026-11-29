/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Field-size and individual Frobenius criteria for multilinear evolution embeddings. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.MultilinearEvolution
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OmegaBuild.Commands

/-!
# Symmetric multilinear algorithms

Randriambololona's Appendix A.5 defines Frobenius exchange and A.7 proves the
finite-field algorithm criterion. The homogeneous projective vanishing relations
in A.8 are due to Mercier and Rolland. Here the degreewise relation is proved by
reducing positive exponents modulo the field size minus one and connecting
equal reductions by transfers at fixed total degree.

The interpolation uses one coordinate per basis multiset, or per reduced
exponent vector over a finite field, with weights in an arbitrary target module.
The algorithm criteria and the Hamel transfer give the field-size threshold for
evolution embeddings and the exact criterion for an individual symmetric product.
See https://arxiv.org/html/1312.0022v3#Ax1.entry5.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.SymmetricMultilinearAlgorithm

open scoped BigOperators
open Function Module MultilinearEvolution

universe u

private def counts {S ι : Type*} [Fintype S] [DecidableEq ι] (t : S → ι) (i : ι) : ℕ :=
  Fintype.card {j // t j = i}

private theorem sum_counts {S ι : Type*} [Fintype S] [Fintype ι] [DecidableEq ι]
    (t : S → ι) : ∑ i, counts t i = Fintype.card S := by
  unfold counts
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv t)

private theorem exists_perm_of_counts_eq {S ι : Type*} [Fintype S] [DecidableEq ι]
    {t u : S → ι} (h : counts t = counts u) :
    ∃ σ : Equiv.Perm S, t = u ∘ σ := by
  let e (i : ι) : {j // t j = i} ≃ {j // u j = i} :=
    Fintype.equivOfCardEq (congrFun h i)
  refine ⟨(Equiv.sigmaFiberEquiv t).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u)), funext fun j => ?_⟩
  exact (e (t j) ⟨j, rfl⟩).property.symm

private noncomputable abbrev exponents {ι : Type*} [Fintype ι] (d : ι → ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm d

private noncomputable def evaluation {K ι : Type*} [Field K] [Fintype ι]
    (x : ι → K) (d : ι → ℕ) : K :=
  ∏ i, x i ^ d i

private theorem evaluation_counts {K S ι : Type*} [Field K]
    [Fintype S] [Fintype ι] [DecidableEq ι] (x : ι → K) (t : S → ι) :
    evaluation x (counts t) = ∏ j, x (t j) := by
  simpa only [evaluation, counts, Finset.prod_const, Fintype.card] using
    (Fintype.prod_fiberwise' t x)

section EvaluationSpan

variable {K ι A : Type*} [Field K] [Fintype ι] [Fintype A]

private noncomputable def polynomial (d : A → ι → ℕ) (c : A → K) : MvPolynomial ι K :=
  ∑ a, MvPolynomial.monomial (exponents (d a)) (c a)

private theorem eval_polynomial (d : A → ι → ℕ) (c : A → K) (x : ι → K) :
    MvPolynomial.eval x (polynomial d c) = ∑ a, c a * evaluation x (d a) := by
  classical
  simp [polynomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype, evaluation]

private theorem coeff_polynomial (d : A → ι → ℕ) (hd : Injective d) (c : A → K) (a : A) :
    (polynomial d c).coeff (exponents (d a)) = c a := by
  classical
  simp [polynomial, MvPolynomial.coeff_monomial, hd.eq_iff]

/-- A linear form annihilating the evaluation vectors determines a polynomial
vanishing at all points, with one coefficient per exponent vector. -/
private theorem span_evaluations (d : A → ι → ℕ) (hd : Injective d)
    (hvanish : ∀ c : A → K, (∀ x, MvPolynomial.eval x (polynomial d c) = 0) →
      polynomial d c = 0) :
    Submodule.span K (Set.range (fun x : ι → K => fun a => evaluation x (d a))) = ⊤ := by
  classical
  by_contra hspan
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hspan)
  let c (a : A) := φ (Pi.single a (1 : K))
  have expand (v : A → K) : φ v = ∑ a, c a * v a := by
    calc
      φ v = φ (∑ a, v a • Pi.single a (1 : K)) := by
        congr 1
        ext a
        simp [Pi.single_apply]
      _ = _ := by simp [c, mul_comm]
  have hz : polynomial d c = 0 := hvanish c fun x => by
    rw [eval_polynomial, ← expand]
    exact hker (Submodule.subset_span (Set.mem_range_self x))
  apply hφ
  apply LinearMap.ext
  intro v
  rw [expand]
  have hc (a : A) : c a = 0 := by rw [← coeff_polynomial d hd c a, hz]; rfl
  simp [hc]

end EvaluationSpan

/-- A spanning family of scalar evaluation vectors interpolates arbitrary vector-valued data. -/
private theorem interpolate {K A X W : Type*} [Field K] [Fintype A]
    [AddCommGroup W] [Module K W] (row : X → A → K)
    (hspan : Submodule.span K (Set.range row) = ⊤) (value : A → W) :
    ∃ (r : ℕ) (points : Fin r → X) (weights : Fin r → W),
      ∀ a, value a = ∑ j, row (points j) a • weights j := by
  classical
  obtain ⟨u, hu, hsu, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range row)
  choose points hpoints using hu
  have hsurj : Surjective (Fintype.linearCombination K u) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hsu, hspan]
  choose coefficients hcoefficients using fun a : A => hsurj (Pi.single a (1 : K))
  refine ⟨_, points, fun j => ∑ a, coefficients a j • value a, fun a => ?_⟩
  calc
    value a = ∑ b, (Pi.single b (1 : K) : A → K) a • value b := by
      simp [Pi.single_apply]
    _ = ∑ j, row (points j) a • ∑ b, coefficients b j • value b := by
      simp only [← hcoefficients, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
        Finset.sum_smul, Finset.smul_sum, smul_smul, hpoints, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

section Algorithms

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype ι] [DecidableEq ι] {m : ℕ}

private theorem hasAlgorithm_of_evaluations (b : Basis ι K V)
    (μ : MultilinearMap K (fun _ : Fin m => V) W)
    (key : (Fin m → ι) → ι → ℕ)
    (hvalue : ∀ t u, key t = key u → μ (b ∘ t) = μ (b ∘ u))
    (heval : ∀ (x : ι → K) t, evaluation x (key t) = ∏ j, x (t j))
    (hvanish : ∀ c : Set.range key → K,
      (∀ x, MvPolynomial.eval x (polynomial Subtype.val c) = 0) →
        polynomial Subtype.val c = 0) : HasAlgorithm μ := by
  classical
  let A := Set.range key
  let : Fintype A := Set.fintypeRange key
  let representative (a : A) : Fin m → ι := a.property.choose
  let value (a : A) := μ (b ∘ representative a)
  have hspan := span_evaluations (K := K) (A := A) Subtype.val Subtype.val_injective hvanish
  obtain ⟨r, points, weights, hweights⟩ := interpolate _ hspan value
  let ℓ (j : Fin r) := b.constr K (points j)
  refine ⟨r, ℓ, weights, ?_⟩
  let ν : MultilinearMap K (fun _ : Fin m => V) W :=
    ∑ j, (MultilinearMap.mkPiRing K (Fin m) (weights j)).compLinearMap (fun _ => ℓ j)
  have heq : μ = ν := by
    apply Basis.ext_multilinear (fun _ => b)
    intro t
    let a : A := ⟨key t, Set.mem_range_self t⟩
    change μ (b ∘ t) = ν (b ∘ t)
    rw [hvalue t (representative a) a.property.choose_spec.symm]
    change value a = ν (b ∘ t)
    rw [hweights a]
    simp [ν, ℓ, heval, a, Function.comp_def]
  intro x
  rw [heq]
  simp [ν]

private theorem hasAlgorithm_of_cardinal_bound (b : Basis ι K V)
    (μ : MultilinearMap K (fun _ : Fin m => V) W)
    (hsym : IsSymmetric μ) (hm : (m : Cardinal) ≤ Cardinal.mk K) : HasAlgorithm μ := by
  classical
  refine hasAlgorithm_of_evaluations b μ counts ?_ evaluation_counts ?_
  · intro t u h
    obtain ⟨σ, hσ⟩ := exists_perm_of_counts_eq h
    rw [hσ]
    exact hsym σ (b ∘ u)
  · intro c hc
    refine MvPolynomial.IsHomogeneous.eq_zero_of_forall_eval_eq_zero_of_le_card ?_ hc hm
    apply MvPolynomial.IsHomogeneous.sum
    intro a _
    apply MvPolynomial.isHomogeneous_monomial
    obtain ⟨t, ht⟩ := a.property
    change (exponents a.val).degree = m
    rw [Finsupp.degree_eq_sum, ← ht]
    simpa using sum_counts t

end Algorithms

section ReducedExponents

/-- Positive exponents reduce to representatives in `{1, ..., q - 1}`. -/
private def reduceExponent (q n : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) % (q - 1) + 1

private theorem reduceExponent_eq_zero (q n : ℕ) : reduceExponent q n = 0 ↔ n = 0 := by
  unfold reduceExponent
  split <;> simp_all

private theorem reduceExponent_lt {q : ℕ} (hq : 1 < q) (n : ℕ) :
    reduceExponent q n < q := by
  unfold reduceExponent
  split
  · omega
  · have := Nat.mod_lt (n - 1) (show 0 < q - 1 by omega)
    omega

private theorem exponent_decomposition (q n : ℕ) :
    reduceExponent q n + (q - 1) * ((n - 1) / (q - 1)) = n := by
  by_cases hn : n = 0
  · simp [hn, reduceExponent]
  · have hm := Nat.mod_add_div (n - 1) (q - 1)
    simp only [reduceExponent, ite_eq_right hn]
    omega

private theorem pow_reduceExponent {K : Type*} [Field K] [Fintype K] (x : K) (n : ℕ) :
    x ^ reduceExponent (Fintype.card K) n = x ^ n := by
  by_cases hn : n = 0
  · simp [hn, reduceExponent]
  by_cases hx : x = 0
  · have hr : reduceExponent (Fintype.card K) n ≠ 0 := by
      rwa [ne_eq, reduceExponent_eq_zero]
    simp [hx, zero_pow hr, zero_pow hn]
  · conv_rhs =>
      rw [← exponent_decomposition (Fintype.card K) n, pow_add, pow_mul,
        FiniteField.pow_card_sub_one_eq_one x hx, one_pow, mul_one]

private theorem polynomial_eq_zero_of_bounded_exponents
    {K ι : Type u} {A : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype A]
    (d : A → ι → ℕ) (hd : ∀ a i, d a i < Fintype.card K) (c : A → K)
    (h : ∀ x, MvPolynomial.eval x (polynomial d c) = 0) : polynomial d c = 0 := by
  classical
  apply MvPolynomial.eq_zero_of_eval_eq_zero ι K _ h
  apply (MvPolynomial.mem_restrictDegree ι _ _).2
  intro e he i
  have he' : ∃ a, exponents (d a) = e := by
    by_contra! hne
    have hz : (polynomial d c).coeff e = 0 := by
      simp [polynomial, MvPolynomial.coeff_monomial, hne]
    exact (Finsupp.mem_support_iff.mp he) hz
  obtain ⟨a, rfl⟩ := he'
  exact Nat.le_sub_one_of_lt (hd a i)

end ReducedExponents

section Counts

variable {ι S T : Type*} [DecidableEq ι] [Fintype S] [Fintype T]

private theorem exists_tuple_of_counts [Fintype ι] (d : ι → ℕ) (h : ∑ i, d i = Fintype.card S) :
    ∃ t : S → ι, counts t = d := by
  let e : S ≃ Σ i, Fin (d i) := Fintype.equivOfCardEq (by
    simpa [Fintype.card_sigma] using h.symm)
  refine ⟨fun s => (e s).1, funext fun i => ?_⟩
  let fibers : {s // (e s).1 = i} ≃ Fin (d i) :=
    (Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype i)
  simpa [counts] using Fintype.card_congr fibers

private theorem counts_precompose (t : T → ι) (e : S ≃ T) : counts (t ∘ e) = counts t := by
  funext i
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))

private theorem counts_sum_elim (s : S → ι) (t : T → ι) :
    counts (Sum.elim s t) = counts s + counts t := by
  funext i
  change Fintype.card {j // Sum.elim s t j = i} = Fintype.card {j // s j = i} + _
  rw [Fintype.card_congr (@Equiv.subtypeSum S T (fun j => Sum.elim s t j = i))]
  rw [Fintype.card_sum]
  rfl

private theorem counts_const (a : ι) :
    counts (fun _ : S => a) = Pi.single a (Fintype.card S) := by
  funext i
  by_cases h : i = a
  · subst i
    simp [counts]
  · let : IsEmpty {j : S // a = i} := ⟨fun j => h j.property.symm⟩
    simp [counts, h]

end Counts

section Compositions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem remove_one {allowed : ι → Prop} {x : ι → ℕ} {n : ℕ}
    (hx : ∑ i, x i = n + 1) (hs : ∀ i, x i ≠ 0 → allowed i) :
    ∃ (i : ι) (x' : ι → ℕ), allowed i ∧
      (∀ j, x' j ≠ 0 → allowed j) ∧ (∑ j, x' j) = n ∧
        x = x' + Pi.single i 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    simp [h] at hx
  let x' := Function.update x i (x i - 1)
  have hxi : x = x' + Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst j
      simp [x', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
    · simp [x', h]
  refine ⟨i, x', hs i hi, ?_, ?_, hxi⟩
  · intro j hj
    apply hs j
    by_contra hz
    by_cases h : j = i
    · subst j
      exact hi hz
    · simp [x', h, hz] at hj
  · rw [hxi] at hx
    simpa [Pi.add_apply, Finset.sum_add_distrib] using hx

/-- A function constant under unit transfers on a fixed-total face is constant on that face. -/
private theorem eq_of_unit_transfers {A : Type*} {allowed : ι → Prop}
    (f : (ι → ℕ) → A) (n : ℕ)
    (hmove : ∀ c : ι → ℕ, (∑ k, c k) + 1 = n → (∀ k, c k ≠ 0 → allowed k) →
      ∀ i j, allowed i → allowed j → f (c + Pi.single i 1) = f (c + Pi.single j 1))
    (x y : ι → ℕ) (hx : ∑ k, x k = n) (hy : ∑ k, y k = n)
    (hsx : ∀ k, x k ≠ 0 → allowed k) (hsy : ∀ k, y k ≠ 0 → allowed k) : f x = f y := by
  classical
  induction n generalizing x y f with
  | zero =>
    have vanish {c : ι → ℕ} (hc : ∑ k, c k = 0) : c = 0 := by
      funext k
      have hle := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      change c k = 0
      omega
    rw [vanish hx, vanish hy]
  | succ n ih =>
    obtain ⟨i, x', hi, hsx', hx', rfl⟩ := remove_one hx hsx
    obtain ⟨j, y', hj, hsy', hy', rfl⟩ := remove_one hy hsy
    refine (ih (fun c => f (c + Pi.single i 1)) ?_ x' y' hx' hy' hsx' hsy').trans
      (hmove y' (by omega) hsy' i j hi hj)
    intro c hc hsc k l hk hl
    have hci : (∑ t, (c + Pi.single i 1 : ι → ℕ) t) + 1 = n + 1 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true]
      omega
    have hsi : ∀ t, (c + Pi.single i 1 : ι → ℕ) t ≠ 0 → allowed t := by
      intro t ht
      by_cases h : t = i
      · simpa [h] using hi
      · exact hsc t (by simpa [Pi.single_apply, h] using ht)
    simpa only [add_right_comm c] using hmove (c + Pi.single i 1) hci hsi k l hk hl

end Compositions

/-- Symmetry identifies the exchange condition with its instance for any one slot split. -/
theorem frobeniusExchange_iff_on_split {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {m q r : ℕ}
    {μ : MultilinearMap K (fun _ : Fin m => V) W} (hsym : IsSymmetric μ) (e : Fin m ≃ Fin q ⊕ (Unit ⊕ Fin r)) :
    FrobeniusExchange q μ ↔
      ∀ (u v : V) (z : Fin r → V), μ (exchangeTuple e u v z) = μ (exchangeTuple e v u z) := by
  constructor
  · intro h
    exact h r e
  · intro h s d u v z
    have hs : s = r := by simpa using Fintype.card_congr (d.symm.trans e)
    subst s
    let σ := d.trans e.symm
    have permute (a b : V) :
        exchangeTuple d a b z = exchangeTuple e a b z ∘ σ := by
      funext k
      simp [exchangeTuple, σ]
    rw [permute u v, permute v u, hsym σ, hsym σ]
    exact h u v z

private theorem counts_exchangeTuple {ι : Type*} [DecidableEq ι] {m q r : ℕ}
    (e : Fin m ≃ Fin q ⊕ (Unit ⊕ Fin r)) (i j : ι) (t : Fin r → ι) :
    counts (exchangeTuple e i j t) = counts t + Pi.single i q + Pi.single j 1 := by
  rw [exchangeTuple, counts_precompose, counts_sum_elim, counts_sum_elim, counts_const,
    counts_const]
  simp [add_left_comm, add_comm]

section CountValues

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype ι] [DecidableEq ι] {m : ℕ}

private noncomputable def countValue (b : Basis ι K V) (μ : MultilinearMap K (fun _ : Fin m => V) W) (d : ι → ℕ) : W :=
  if h : (∑ i, d i) = m then
    μ (b ∘ (exists_tuple_of_counts (S := Fin m) d (by simpa using h)).choose)
  else 0

private theorem countValue_counts (b : Basis ι K V) (μ : MultilinearMap K (fun _ : Fin m => V) W)
    (hsym : IsSymmetric μ) (t : Fin m → ι) : countValue b μ (counts t) = μ (b ∘ t) := by
  have h : ∑ i, counts t i = m := by simpa using sum_counts t
  rw [countValue, dite_eq_left h]
  obtain ⟨σ, hσ⟩ := exists_perm_of_counts_eq
    (exists_tuple_of_counts (S := Fin m) (counts t) (by simpa using h)).choose_spec
  rw [hσ]
  exact hsym σ (b ∘ t)

private theorem countValue_transfer (b : Basis ι K V) (μ : MultilinearMap K (fun _ : Fin m => V) W)
    (hsym : IsSymmetric μ) {q : ℕ} (hex : FrobeniusExchange q μ)
    (c : ι → ℕ) (hc : (∑ k, c k) + q + 1 = m) (i j : ι) :
    countValue b μ (c + Pi.single i q + Pi.single j 1) =
      countValue b μ (c + Pi.single j q + Pi.single i 1) := by
  let r := ∑ k, c k
  obtain ⟨t, ht⟩ := exists_tuple_of_counts (S := Fin r) c (by simp [r])
  let e : Fin m ≃ Fin q ⊕ (Unit ⊕ Fin r) :=
    Fintype.equivOfCardEq (by simp; dsimp [r]; omega)
  rw [← ht, ← counts_exchangeTuple e i j t, ← counts_exchangeTuple e j i t,
    countValue_counts b μ hsym, countValue_counts b μ hsym,
    comp_exchangeTuple, comp_exchangeTuple]
  exact hex r e (b i) (b j) (b ∘ t)

private theorem countValue_eq_of_reduced_counts (b : Basis ι K V) (μ : MultilinearMap K (fun _ : Fin m => V) W)
    (hsym : IsSymmetric μ) {q : ℕ} (hq : 1 < q) (hex : FrobeniusExchange q μ)
    (t u : Fin m → ι)
    (h : (fun i => reduceExponent q (counts t i)) = fun i => reduceExponent q (counts u i)) :
    μ (b ∘ t) = μ (b ∘ u) := by
  classical
  let reduced (i : ι) := reduceExponent q (counts t i)
  -- The unreduced exponent is its residue plus a number of blocks of size `q - 1`.
  let blocks (s : Fin m → ι) (i : ι) := (counts s i - 1) / (q - 1)
  let restore (c : ι → ℕ) (i : ι) := reduced i + (q - 1) * c i
  have hrestore (s : Fin m → ι) (hs : reduced = fun i => reduceExponent q (counts s i)) :
      restore (blocks s) = counts s := by
    funext i
    exact congrArg (fun n => n + (q - 1) * blocks s i) (congrFun hs i) |>.trans
      (exponent_decomposition q (counts s i))
  have htotal (s : Fin m → ι) (hs : reduced = fun i => reduceExponent q (counts s i)) :
      (∑ i, reduced i) + (q - 1) * (∑ i, blocks s i) = m := by
    have hs' : (∑ i, counts s i) = m := by simpa using sum_counts s
    rw [← hrestore s hs] at hs'
    simpa only [restore, Finset.sum_add_distrib, ← Finset.mul_sum] using hs'
  have hblockTotal : (∑ i, blocks u i) = ∑ i, blocks t i :=
    Nat.mul_left_cancel (by omega) (Nat.add_left_cancel ((htotal u h).trans (htotal t rfl).symm))
  have hsupport (s : Fin m → ι) (hs : reduced = fun i => reduceExponent q (counts s i)) :
      ∀ i, blocks s i ≠ 0 → reduced i ≠ 0 := by
    intro i hblock hz
    have hn := (reduceExponent_eq_zero q _).mp ((congrFun hs i).symm.trans hz)
    exact hblock (by simp [blocks, hn])
  let f : (ι → ℕ) → W := countValue b μ ∘ restore
  have hmove (c : ι → ℕ) (hc : (∑ k, c k) + 1 = ∑ k, blocks t k)
      (i j : ι) (hi : reduced i ≠ 0) (hj : reduced j ≠ 0) :
      f (c + Pi.single i 1) = f (c + Pi.single j 1) := by
    by_cases hij : i = j
    · subst j
      rfl
    -- Both coordinates retain one entry. The moving block supplies the other `q - 1`.
    let base (k : ι) := restore c k - (Pi.single i 1 : ι → ℕ) k - (Pi.single j 1 : ι → ℕ) k
    have hbase : restore c = base + Pi.single i 1 + Pi.single j 1 := by
      funext k
      change restore c k = base k + (Pi.single i 1 : ι → ℕ) k + (Pi.single j 1 : ι → ℕ) k
      by_cases hik : k = i
      · subst k
        have hpos : 0 < restore c i := by
          exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Nat.le_add_right ..)
        simp [base, Pi.single_apply, hij]
        omega
      · by_cases hjk : k = j
        · subst k
          have hpos : 0 < restore c j := by
            exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hj) (Nat.le_add_right ..)
          simp [base, Pi.single_apply, Ne.symm hij]
          omega
        · simp [base, Pi.single_apply, hik, hjk]
    have hsumRestore : (∑ k, restore c k) + (q - 1) = m := by
      have hs := htotal t rfl
      rw [← hc, Nat.mul_add, Nat.mul_one] at hs
      simpa only [restore, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc] using hs
    have hsumBase : (∑ k, base k) + q + 1 = m := by
      rw [hbase] at hsumRestore
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true] at hsumRestore
      omega
    have hrestore_add (k : ι) : restore (c + Pi.single k 1) = restore c + Pi.single k (q - 1) := by
      funext l
      by_cases hkl : l = k <;> simp [restore, hkl, Nat.mul_add, add_assoc]
    have hcombine (k l : ι) (hkl : restore c = base + Pi.single k 1 + Pi.single l 1) :
        restore (c + Pi.single k 1) = base + Pi.single k q + Pi.single l 1 := by
      rw [hrestore_add, hkl]
      calc
        _ = base + (Pi.single k 1 + Pi.single k (q - 1)) + Pi.single l 1 := by ac_rfl
        _ = _ := by
          rw [← Pi.single_add, show 1 + (q - 1) = q by omega]
    change countValue b μ (restore _) = countValue b μ (restore _)
    rw [hcombine i j hbase, hcombine j i (by rwa [add_right_comm])]
    exact countValue_transfer b μ hsym hex base hsumBase i j
  have hfinal := eq_of_unit_transfers (allowed := fun i => reduced i ≠ 0) f _
    (fun c hc _ i j hi hj => hmove c hc i j hi hj)
    (blocks t) (blocks u) rfl hblockTotal (hsupport t rfl) (hsupport u h)
  change countValue b μ (restore (blocks t)) = countValue b μ (restore (blocks u)) at hfinal
  simpa only [hrestore t rfl, hrestore u h, countValue_counts b μ hsym] using hfinal

end CountValues

private theorem hasAlgorithm_of_frobenius_exchange_basis
    {K ι : Type u} {V W : Type*} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {m : ℕ}
    (b : Basis ι K V) (μ : MultilinearMap K (fun _ : Fin m => V) W) (hsym : IsSymmetric μ)
    (hex : FrobeniusExchange (Fintype.card K) μ) : HasAlgorithm μ := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let key (t : Fin m → ι) (i : ι) := reduceExponent q (counts t i)
  refine hasAlgorithm_of_evaluations b μ key
    (countValue_eq_of_reduced_counts b μ hsym hq hex) ?_ ?_
  · intro x t
    simpa only [evaluation, key, q, pow_reduceExponent] using evaluation_counts x t
  · intro c hv
    refine polynomial_eq_zero_of_bounded_exponents Subtype.val ?_ c hv
    intro a i
    obtain ⟨t, ht⟩ := a.property
    rw [← ht]
    exact reduceExponent_lt hq _

section FiniteDimensional

variable {K : Type u} {V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] {m : ℕ}

/-- Evaluation spans in every arity over an infinite field. -/
theorem hasAlgorithm_of_infinite [Infinite K] (μ : MultilinearMap K (fun _ : Fin m => V) W)
    (hsym : IsSymmetric μ) : HasAlgorithm μ :=
  hasAlgorithm_of_cardinal_bound (Module.finBasis K V) μ hsym
    (Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp ‹Infinite K›))

/-- Over a finite field, the homogeneous evaluation argument includes arity equal to the field size. -/
theorem hasAlgorithm_of_le_card [Fintype K] (μ : MultilinearMap K (fun _ : Fin m => V) W)
    (hsym : IsSymmetric μ) (hm : m ≤ Fintype.card K) : HasAlgorithm μ := by
  apply hasAlgorithm_of_cardinal_bound (Module.finBasis K V) μ hsym
  rw [Cardinal.mk_fintype]
  exact_mod_cast hm

/-- For a finite field, Frobenius exchange is sufficient in every arity. -/
theorem hasAlgorithm_of_frobenius_exchange [Fintype K] (μ : MultilinearMap K (fun _ : Fin m => V) W)
    (hsym : IsSymmetric μ) (hex : FrobeniusExchange (Fintype.card K) μ) : HasAlgorithm μ :=
  hasAlgorithm_of_frobenius_exchange_basis
    ((Module.finBasis K V).reindex (Equiv.ulift.{u}).symm) μ hsym hex

/-- Finite-field symmetric multilinear algorithm criterion of Randriambololona A.7. -/
theorem hasAlgorithm_iff_frobenius_exchange [Fintype K] (μ : MultilinearMap K (fun _ : Fin m => V) W)
    (hsym : IsSymmetric μ) : HasAlgorithm μ ↔ FrobeniusExchange (Fintype.card K) μ :=
  ⟨HasAlgorithm.frobeniusExchange, hasAlgorithm_of_frobenius_exchange μ hsym⟩

end FiniteDimensional

section EvolutionEmbeddings

universe v e i

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m : ℕ}

/-- An embedding into a finite coordinate evolution algebra whose products lie in the
embedded source. The final coordinates record a source basis and have zero diagonal products. -/
def HasFiniteEvolutionEnvelope (μ : Product K m V) : Prop :=
  ∃ (r : ℕ) (ν : Product K m (Fin r ⊕ Fin (finrank K V) → K))
    (f : V →ₗ[K] (Fin r ⊕ Fin (finrank K V) → K)),
      IsSymmetric ν ∧ IsNaturalBasis ν (Pi.basisFun K _) ∧
      Injective f ∧ PreservesProduct μ ν f ∧
      Submodule.span K (Set.range ν) ≤ LinearMap.range f ∧
      (∀ x j, f x (Sum.inr j) = (Module.finBasis K V).coord j x) ∧
      (∀ j, ν (fun _ => Pi.basisFun K _ (Sum.inr j)) = 0)

private theorem hasFiniteEvolutionEnvelope_of_algorithm {μ : Product K m V} (hm : 2 ≤ m)
    (h : HasAlgorithm μ) : HasFiniteEvolutionEnvelope μ := by
  obtain ⟨r, forms, weights, expansion⟩ := h
  obtain ⟨ν, f, sym, natural, inj, preserves, products, _, coordinates, zeroProducts⟩ :=
    finite_envelope_of_algorithm hm forms weights expansion
  exact ⟨r, ν, f, sym, natural, inj, preserves, products, coordinates, zeroProducts⟩

/-- Every finite-dimensional symmetric product over an infinite field has a finite envelope. -/
theorem hasFiniteEvolutionEnvelope_of_infinite [Infinite K] {μ : Product K m V}
    (hm : 2 ≤ m) (hsym : IsSymmetric μ) : HasFiniteEvolutionEnvelope μ :=
  hasFiniteEvolutionEnvelope_of_algorithm hm (hasAlgorithm_of_infinite μ hsym)

/-- Finite envelopes exist uniformly up to and including arity equal to the field size. -/
theorem hasFiniteEvolutionEnvelope_of_le_card [Fintype K] {μ : Product K m V}
    (hm : 2 ≤ m) (hsym : IsSymmetric μ) (hcard : m ≤ Fintype.card K) :
    HasFiniteEvolutionEnvelope μ :=
  hasFiniteEvolutionEnvelope_of_algorithm hm (hasAlgorithm_of_le_card μ hsym hcard)

/-- Frobenius exchange exactly characterizes existence of a finite envelope in each arity. -/
theorem hasFiniteEvolutionEnvelope_iff_frobeniusExchange [Fintype K] {μ : Product K m V}
    (hm : 2 ≤ m) (hsym : IsSymmetric μ) :
    HasFiniteEvolutionEnvelope μ ↔ FrobeniusExchange (Fintype.card K) μ := by
  constructor
  · rintro ⟨_, ν, f, _, natural, inj, preserves, _, _, _⟩
    exact frobeniusExchange_of_embedding (ν := ν) natural f inj preserves
  · intro hex
    exact hasFiniteEvolutionEnvelope_of_algorithm hm (hasAlgorithm_of_frobenius_exchange μ hsym hex)

/-- The same individual criterion holds with an arbitrary Hamel natural-basis target. -/
theorem evolutionEmbedding_iff_frobeniusExchange [Fintype K] {μ : Product K m V}
    (hm : 2 ≤ m) (hsym : IsSymmetric μ) :
    (∃ (E : Type (max u e)) (_ : AddCommGroup E) (_ : Module K E) (ν : Product K m E),
      IsSymmetric ν ∧
      (∃ (ι : Type i) (b : Basis ι K E), IsNaturalBasis ν b) ∧
      ∃ f : V →ₗ[K] E, Injective f ∧ PreservesProduct μ ν f) ↔
    FrobeniusExchange (Fintype.card K) μ :=
  (hasAlgorithm_iff_embedding hm μ).symm.trans (hasAlgorithm_iff_frobenius_exchange μ hsym)

/-- Every symmetric product in arity at least two embeds over a finite field exactly
through the field size. Above that bound the coordinate plane already fails. -/
theorem all_symmetric_products_embed_iff_le_card [Fintype K] (hm : 2 ≤ m) :
    (∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (μ : Product K m V), IsSymmetric μ → HasFiniteEvolutionEnvelope μ) ↔
    m ≤ Fintype.card K := by
  constructor
  · intro hall
    by_contra! hcard
    obtain ⟨_, sym, noExchange, _, _⟩ := finite_field_obstruction.{u, u, 0} (K := K) hcard
    exact noExchange ((hasFiniteEvolutionEnvelope_iff_frobeniusExchange hm sym).mp
      (hall (Fin 2 → K) (oneSecondProduct m) sym))
  · intro hcard V _ _ _ μ sym
    exact hasFiniteEvolutionEnvelope_of_le_card hm sym hcard

end EvolutionEmbeddings

end D5.S3.QuadraticForms.EvolutionAlgebras.SymmetricMultilinearAlgorithm
