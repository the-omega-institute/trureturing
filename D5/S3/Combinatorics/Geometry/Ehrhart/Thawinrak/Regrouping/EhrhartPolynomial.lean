/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/EhrhartPolynomial
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Ehrhart Polynomial for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.PolynomialRegrouping

set_option autoImplicit false

open Finset Polynomial ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

variable {R A : Type} [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]

def dilatedWeights (v : A → ℕ) (t : ℕ) : R ⊕ A → ℕ :=
  Sum.elim (fun _ => t) (fun j => v j * t)

noncomputable def ehrhartPolynomial (N : R ⊕ A → Finset R) (v : A → ℕ) : ℚ[X] :=
  ∑ q : Full N, (∏ i : R, binomPoly (X+1) (q.1 (.inl i))) *
    ∏ j : A, binomPoly (C (v j : ℚ) * X) (q.1 (.inr j))

omit [DecidableEq R] [DecidableEq A] in
private theorem sum_merge (d : R → ℕ) (q : R ⊕ A → ℕ) :
    (∑ l, merge d q l) = (∑ i, d i) + ∑ l, q l := by
  simp [Fintype.sum_sum_type, merge, sum_add_distrib, add_assoc]

private def mergeFull (N : R ⊕ A → Finset R) (hN : Diagonal N) (p : Square N) : Full N :=
  ⟨merge (fun i => p.val.1 i) (values p.val.2),
    ⟨(hall_split N hN _ (fun i => Nat.le_of_lt_succ (p.val.1 i).isLt) _).mpr p.property.1,
      (sum_merge ..).trans p.property.2⟩⟩

private def SplitAt (q d : ℕ) : Prop := d ≤ q

private def splitDemand (d : R → Fin 2) (q : R ⊕ A → ℕ) : R ⊕ A → ℕ :=
  Sum.elim (fun i => q (.inl i) - (d i : ℕ)) (fun j => q (.inr j))

omit [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A] in
private theorem merge_splitDemand (d : R → Fin 2) (q : R ⊕ A → ℕ)
    (hd : ∀ i, SplitAt (q (.inl i)) (d i)) :
    merge (fun i => d i) (splitDemand d q) = q := by
  funext l
  rcases l with i | j
  · exact Nat.add_sub_of_le (hd i)
  · rfl

private noncomputable def splitFiber (N : R ⊕ A → Finset R) (hN : Diagonal N) (q : Full N) :
    {p : Square N // mergeFull N hN p = q} ≃
      (∀ i : R, {d : Fin 2 // SplitAt (q.val (.inl i)) d}) where
  toFun p i := ⟨p.val.val.1 i, by
    have he := congrArg (fun m : Full N => m.val (.inl i)) p.property
    change (p.val.val.1 i : ℕ) + (p.val.val.2 (.inl i) : ℕ) = q.val (.inl i) at he
    exact he ▸ Nat.le_add_right _ _⟩
  invFun a := by
    let d : R → Fin 2 := fun i => (a i).val
    let s := splitDemand d q.val
    have he : merge (fun i => d i) s = q.val := merge_splitDemand d _ (fun i => (a i).property)
    have hs : SquareOK N d s := by
      constructor
      · apply (hall_split N hN _ (fun i => Nat.le_of_lt_succ (d i).isLt) _).mp
        rw [he]
        exact q.property.1
      · rw [← sum_merge, he]
        exact q.property.2
    let c : Grid _ (Fintype.card R) := fun l => ⟨s l, Nat.lt_succ_of_le (squareOK_bound N d hs l)⟩
    exact ⟨⟨(d,c), hs⟩, Subtype.ext he⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext l
      apply Fin.ext
      have he := congrArg (fun m : Full N => m.val l) p.property
      rcases l with i | j
      · change (p.val.val.1 i : ℕ) + (p.val.val.2 (.inl i) : ℕ) = q.val (.inl i) at he
        change q.val (.inl i) - (p.val.val.1 i : ℕ) = (p.val.val.2 (.inl i) : ℕ)
        omega
      · exact he.symm
  right_inv a := rfl

open Classical in
private theorem choose_split (t k : ℕ) :
    (∑ d : {d : Fin 2 // SplitAt k d}, t.choose (k - d.val)) = (t+1).choose k := by
  classical
  rw [← Finset.sum_subtype (univ.filter (fun d : Fin 2 => SplitAt k d))
    (by simp) (fun d => t.choose (k - d))]
  rw [sum_filter, Fin.sum_univ_two]
  cases k with
  | zero => simp [SplitAt]
  | succ k => simp [SplitAt, Nat.choose_succ_succ, add_comm]

/-- Absorbing the singleton fillers into the matching diagonal gives the t+1 in (43). -/
theorem squareSum_dilated (N : R ⊕ A → Finset R) (hN : Diagonal N)
    (v : A → ℕ) (t : ℕ) :
    squareSum N (dilatedWeights v t) =
      ∑ q : Full N, (∏ i : R, (t+1).choose (q.1 (.inl i))) *
        ∏ j : A, (v j * t).choose (q.1 (.inr j)) := by
  classical
  unfold squareSum
  rw [← Fintype.sum_fiberwise (mergeFull N hN)]
  apply sum_congr rfl
  intro q _
  let choices (i : R) := {d : Fin 2 // SplitAt (q.val (.inl i)) d}
  let principal (i : R) (d : choices i) := t.choose (q.val (.inl i) - d.val)
  let auxiliary := ∏ j : A, (v j * t).choose (q.val (.inr j))
  have hs : (∑ p : {p : Square N // mergeFull N hN p = q},
      ∏ l, (dilatedWeights v t l).choose (p.val.val.2 l)) =
      ∑ d : ∀ i, choices i, (∏ i, principal i (d i)) * auxiliary := by
    refine Fintype.sum_equiv (splitFiber N hN q) _ _ fun p => ?_
    rw [Fintype.prod_sum_type]
    have he (l : R ⊕ A) := congrArg (fun m : Full N => m.val l) p.property
    congr 1
    · apply prod_congr rfl
      intro i _
      change t.choose (p.val.val.2 (.inl i)) =
        t.choose (q.val (.inl i) - p.val.val.1 i)
      congr 1
      have hh := congrArg (fun m : Full N => m.val (.inl i)) p.property
      change (p.val.val.1 i : ℕ) + (p.val.val.2 (.inl i) : ℕ) = q.val (.inl i) at hh
      omega
    · apply prod_congr rfl
      intro j _
      exact congrArg ((v j * t).choose) (he (.inr j))
  rw [hs, ← sum_mul, ← Fintype.prod_sum principal]
  congr 1
  apply prod_congr rfl
  intro i _
  exact choose_split t (q.val (.inl i))

theorem eval_ehrhartPolynomial (N : R ⊕ A → Finset R) (hN : Diagonal N)
    (v : A → ℕ) (t : ℕ) (postnikov14 : Postnikov14) :
    (ehrhartPolynomial N v).eval (t : ℚ) =
      (Nat.card {x : R → ℕ // Capacity N (dilatedWeights v t) x} : ℚ) := by
  rw [postnikov14, squareSum_dilated N hN v t]
  change evalRingHom (t : ℚ) (ehrhartPolynomial N v) = _
  simp only [ehrhartPolynomial, map_sum, map_mul, map_prod, coe_evalRingHom, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_prod]
  apply sum_congr rfl
  intro q _
  have hp (i : R) : (binomPoly (X + 1) (q.val (.inl i))).eval (t : ℚ) =
      ((t + 1).choose (q.val (.inl i)) : ℚ) := binomPoly_eval_nat _ _ _ _ (by simp)
  have ha (j : A) : (binomPoly (C (v j : ℚ) * X) (q.val (.inr j))).eval (t : ℚ) =
      ((v j * t).choose (q.val (.inr j)) : ℚ) := binomPoly_eval_nat _ _ _ _ (by simp)
  simp_rw [hp, ha]

/-- The denominator-free polynomial (45) agrees with the rational substitution for w ≠ 1. -/
theorem eval_rawMagic (N : R ⊕ A → Finset R) (v : A → ℕ) (w : ℚ) (hw : w ≠ 1) :
    (rawMagic N v).eval w =
      (1-w)^(Fintype.card R) * (ehrhartPolynomial N v).eval (w/(1-w)) := by
  classical
  change evalRingHom w (rawMagic N v) =
    (1-w)^(Fintype.card R) * evalRingHom (w/(1-w)) (ehrhartPolynomial N v)
  simp only [rawMagic, ehrhartPolynomial, map_sum, map_mul, map_prod, coe_evalRingHom, mul_sum]
  apply sum_congr rfl
  intro q _
  have hq : (∑ i : R, q.val (.inl i)) + (∑ j : A, q.val (.inr j)) = Fintype.card R := by
    have h := q.property.2
    rwa [Fintype.sum_sum_type] at h
  have hw' : (1-w)^(Fintype.card R) =
      (∏ i : R, (1-w)^(q.val (.inl i))) * ∏ j : A, (1-w)^(q.val (.inr j)) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add, hq]
  rw [hw', mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  simp_rw [eval_phi_scale _ _ hw, eval_psi_scale _ _ _ hw]

end ThawinrakRegroup
