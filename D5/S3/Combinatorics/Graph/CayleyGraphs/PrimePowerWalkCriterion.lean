/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerWalkCriterion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerWalkCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Cayley]
   utility: none
   digest: Ordered tuples detect prime-power divisibility of integral Cayley spectra. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerSpectrum
import D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility

/-! A walk-count criterion for prime-power divisibility in finite integral Cayley graphs. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion

open PrimePowerSpectrum
open D5.S3.LinearAlgebra.Matrix.PrimePowerDivisibility

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable (S : Set G) [DecidablePred (· ∈ S)]
variable (h1 : (1 : G) ∉ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S)

private theorem tuple_count_cons (m : ℕ) (g : G) :
    tupleCount S (m + 1) g = ∑ s : S, tupleCount S m ((s : G)⁻¹ * g) := by
  let splitTuple :
      EndpointTuples S (m + 1) g ≃ {v : S × (Fin m → S) //
        wordProduct S v.2 = (v.1 : G)⁻¹ * g} :=
    (Fin.consEquiv (fun _ => S)).symm.subtypeEquiv (fun f => by
      change wordProduct S f = g ↔ wordProduct S (Fin.tail f) = (f 0 : G)⁻¹ * g
      simp only [wordProduct, List.ofFn_succ, List.prod_cons, Fin.tail]
      exact eq_inv_mul_iff_mul_eq.symm)
  unfold tupleCount
  rw [Fintype.card_congr (splitTuple.trans (Equiv.subtypeProdEquivSigmaSubtype (fun (s : S) (f : Fin m → S) =>
    wordProduct S f = (s : G)⁻¹ * g))),
    Fintype.card_sigma]

include h1 hi in
private theorem adj_pow_eq_tuple_count (m : ℕ) (x y : G) :
    (adj S ℤ ^ m) x y = (tupleCount S m (x⁻¹ * y) : ℤ) := by
  induction m generalizing x y with
  | zero =>
    have emptyWord (f : Fin 0 → S) : wordProduct S f = 1 := by simp [wordProduct]
    rw [pow_zero, Matrix.one_apply]
    by_cases hxy : x = y
    · subst y
      let : Unique (EndpointTuples S 0 1) :=
        { default := ⟨Fin.elim0, emptyWord _⟩
          uniq := fun _ => Subtype.ext (funext fun i => Fin.elim0 i) }
      simp [tupleCount, Fintype.card_unique]
    · have : IsEmpty (EndpointTuples S 0 (x⁻¹ * y)) :=
        ⟨fun f => hxy (inv_mul_eq_one.mp (f.property.symm.trans (emptyWord _)))⟩
      simp [tupleCount, hxy]
  | succ m ih =>
    have adj_step (s : G) : (SimpleGraph.mulCayley S).Adj x (x * s) ↔ s ∈ S := by
      rw [SimpleGraph.mulCayley_adj]
      simp only [inv_mul_cancel_left, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      constructor
      · rintro ⟨_, hs | hs⟩
        · exact hs
        · simpa using hi s⁻¹ hs
      · intro hs
        refine ⟨fun heq => h1 ?_, Or.inl hs⟩
        have : s = 1 := mul_left_cancel (show x * s = x * 1 by simpa using heq.symm)
        simpa only [this] using hs
    rw [pow_succ', Matrix.mul_apply, tuple_count_cons, Nat.cast_sum]
    simp_rw [ih]
    rw [← Equiv.sum_comp (Equiv.mulLeft x)
      (fun z => adj S ℤ x z * (tupleCount S m (z⁻¹ * y) : ℤ))]
    simp only [Equiv.coe_mulLeft, adj, SimpleGraph.adjMatrix_apply, adj_step, mul_inv_rev,
      mul_assoc, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

omit [Fintype G] in
private theorem complex_adj : complexMatrix (adj S ℤ) = adj S ℂ := by
  ext x y
  simp only [complexMatrix, adj, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  split <;> simp

include h1 hi in
/-- In a finite integral Cayley graph, a uniform prime-power divisor of the
adjacency eigenvalues is detected by divisibility of the ordered tuple counts. -/
theorem complex_cayley_prime_power_iff (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (hspec : IntegralSpectrum (adj S ℂ)) :
    let n := Fintype.card G
    let m := r * (n - 1) + 1
    let k := r * (m - n + 1)
    SpectrumDivisible (adj S ℂ) p r ↔ ∀ g : G, p ^ k ∣ tupleCount S m g := by
  let n := Fintype.card G
  let m := r * (n - 1) + 1
  let k := r * (m - n + 1)
  change SpectrumDivisible (adj S ℂ) p r ↔ ∀ g : G, p ^ k ∣ tupleCount S m g
  have hspec' : IntegralSpectrum (complexMatrix (adj S ℤ)) := by
    rwa [complex_adj S]
  have h := matrix_prime_power_iff (adj S ℤ) p r hr hspec'
  change SpectrumDivisible (complexMatrix (adj S ℤ)) p r ↔
    ∀ x y, (p : ℤ) ^ k ∣ (adj S ℤ ^ m) x y at h
  rw [complex_adj S] at h
  rw [h]
  simp_rw [adj_pow_eq_tuple_count S h1 hi, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  constructor
  · intro hw g
    simpa only [inv_one, one_mul] using hw 1 g
  · intro hw x y
    exact hw (x⁻¹ * y)

end D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion
