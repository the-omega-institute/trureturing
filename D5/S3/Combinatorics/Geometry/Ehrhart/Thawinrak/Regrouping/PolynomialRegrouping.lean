/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/PolynomialRegrouping
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Polynomial Regrouping for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.PrunedDemands
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

open Finset Polynomial ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

variable {R A : Type} [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]

def Positive {H : Finset R} (q : Inside H ⊕ A → ℕ) : Prop := ∀ i : Inside H, 0 < q (.inl i)

abbrev HeavySquare (N : R ⊕ A → Finset R) (H : Finset R) :=
  {p : Square (residual N H) // Positive (values p.1.2)}

noncomputable def prunedEquiv (N : R ⊕ A → Finset R) (hN : Diagonal N) (H : Finset R) :
    {p : Full N // heavy (fun i => p.1 (.inl i)) = H} ≃ HeavySquare N H where
  toFun p := by
    let d := light H p.val.val p.property
    let q := excess H p.val.val
    have hs : SquareOK (residual N H) d q := by
      apply (full_restore_iff N hN H d q).mp
      rw [show restore H d q = p.val.val from restore_light_excess H _ p.property]
      exact p.val.property
    let c : Grid _ (Fintype.card (Outside H)) := fun l =>
      ⟨q l, Nat.lt_succ_of_le (squareOK_bound (residual N H) d hs l)⟩
    refine ⟨⟨(d,c), hs⟩, ?_⟩
    intro i
    have hm : i.val ∈ heavy (fun j => p.val.val (.inl j)) := by
      have hi : i.val ∈ H := i.property
      rwa [p.property]
    have hi : 2 ≤ p.val.val (.inl i.val) := by simpa [heavy] using hm
    exact Nat.sub_pos_of_lt hi
  invFun p :=
    ⟨⟨restore H p.val.val.1 (values p.val.val.2),
        (full_restore_iff N hN H _ _).mpr p.val.property⟩, heavy_restore _ _ _ p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact restore_light_excess H _ p.property
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Fin.ext
      change restore H p.val.val.1 (values p.val.val.2) (.inl i.val) = p.val.val.1 i
      simp [restore, i.property]
    · funext l
      apply Fin.ext
      change excess H (restore H p.val.val.1 (values p.val.val.2)) l = p.val.val.2 l
      rcases l with i | j
      · simp [excess, restore, values]
      · rfl

noncomputable def rawMagic (N : R ⊕ A → Finset R) (v : A → ℕ) : ℚ[X] :=
  ∑ q : Full N, (∏ i : R, phi (q.1 (.inl i))) * ∏ j : A, psi (q.1 (.inr j)) (v j)

noncomputable def prunedFactor (H : Finset R) (v : A → ℕ) (l : Inside H ⊕ A) (c : ℕ) :
    ℚ[X] :=
  match l with
  | .inl _ => if c = 0 then 0 else phi (c+1)
  | .inr j => psi c (v j)

open Classical in
noncomputable def groupedMagic (N : R ⊕ A → Finset R) (v : A → ℕ) : ℚ[X] :=
  ∑ H : Finset R, ∑ p : Square (residual N H), ∏ l, prunedFactor H v l (p.1.2 l)

private theorem phi_light (a : Fin 2) : phi (a : ℕ) = 1 := by
  fin_cases a <;> norm_num [phi]

omit [DecidableEq A] in
private theorem pruned_weight (H : Finset R) (v : A → ℕ)
    (d : Outside H → Fin 2) (q : Inside H ⊕ A → ℕ) (hq : Positive q) :
    (∏ i : R, phi (restore H d q (.inl i))) * (∏ j : A, psi (restore H d q (.inr j)) (v j)) =
      ∏ l, prunedFactor H v l (q l) := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ H)
    (fun i => phi (restore H d q (.inl i))), Fintype.prod_sum_type]
  have hl : (∏ i : Outside H, phi (restore H d q (.inl i.val))) = 1 := by
    apply prod_eq_one
    intro i _
    simpa [restore, i.2] using phi_light (d i)
  rw [hl, mul_one]
  have he : (fun i : Inside H => phi (restore H d q (.inl i.val))) =
      fun i : Inside H => prunedFactor H v (.inl i) (q (.inl i)) := by
    funext i
    simp [prunedFactor, restore, i.2, Nat.ne_of_gt (hq i)]
  rw [he]
  congr 1
  congr 1
  apply Finset.eq_univ_of_forall
  intro i
  exact @mem_univ _ (Subtype.fintype _) i

/-- The corrected (50) sums every heavy support, including the empty support. -/
theorem rawMagic_eq_grouped (N : R ⊕ A → Finset R) (hN : Diagonal N) (v : A → ℕ) :
    rawMagic N v = groupedMagic N v := by
  classical
  unfold rawMagic groupedMagic
  rw [← Fintype.sum_fiberwise (fun p : Full N => heavy (fun i => p.val (.inl i)))]
  apply sum_congr rfl
  intro H hH
  let f (p : Square (residual N H)) := ∏ l, prunedFactor H v l (p.1.2 l)
  have hf (p : Square (residual N H)) (hp : ¬ Positive (values p.1.2)) : f p = 0 := by
    unfold Positive at hp
    push Not at hp
    obtain ⟨i, hi⟩ := hp
    have hz : (p.val.2 (.inl i) : ℕ) = 0 := Nat.eq_zero_of_le_zero hi
    exact prod_eq_zero (mem_univ (.inl i)) (by simp [prunedFactor, hz])
  have hfilter : (∑ p : HeavySquare N H, f p.val) = ∑ p : Square (residual N H), f p := by
    rw [← Finset.sum_subtype (univ.filter (fun p : Square (residual N H) =>
      Positive (values p.1.2))) (by simp) f]
    exact sum_subset (filter_subset _ _) (by simpa using hf)
  rw [← hfilter]
  refine Fintype.sum_equiv (prunedEquiv N hN H) _ _ fun p => ?_
  let pp := prunedEquiv N hN H p
  have h := pruned_weight H v pp.val.val.1 (values pp.val.val.2) pp.property
  have he := congrArg (fun b => b.val.val) ((prunedEquiv N hN H).symm_apply_apply p)
  change restore H pp.val.val.1 (values pp.val.val.2) = p.val.val at he
  rwa [he] at h

private theorem kappa_sum {S : Type*} [CommSemiring S] (k B : ℕ) (hk : k ≤ B) (f : ℕ → S) :
    (∑ c : Fin (B+1), (kappa k c : S) * f c) =
      if k = 0 then f 0 else ∑ n ∈ range k, (kappa k (n+1) : S) * f (n+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun c => (kappa k c : S) * f c)]
  rw [← sum_subset (range_mono (show k+1 ≤ B+1 by omega))]
  · cases k with
    | zero => simp [kappa]
    | succ n =>
      rw [sum_range_succ' (fun c => (kappa (n+1) c : S) * f c)]
      simp [kappa]
  · intro c _ h
    rw [kappa_zero_of_lt (by simpa using h), Nat.cast_zero, zero_mul]

open Classical in
noncomputable def finalMagic (N : R ⊕ A → Finset R) (v : A → ℕ) : ℚ[X] :=
  ∑ H : Finset R, ∑ k : Grid (Inside H ⊕ A) (Fintype.card (Outside H)),
    if DemandHall (residual N H) (values k) ∧ Positive (values k) then
      (∏ i : Inside H, sourceT ((k (.inl i) : ℕ)-1)) *
        ∏ j : A, sourceS (k (.inr j)) (v j)
    else 0

/-- The factor regrouping (46) of the full polynomial (45). -/
theorem rawMagic_eq_final (N : R ⊕ A → Finset R) (hN : Diagonal N) (v : A → ℕ)
    (postnikov13 : Postnikov13) (postnikov14 : Postnikov14) :
    rawMagic N v = finalMagic N v := by
  classical
  rw [rawMagic_eq_grouped N hN v]
  unfold groupedMagic finalMagic
  apply sum_congr rfl
  intro H _
  rw [regroup_square (residual N H) postnikov13 postnikov14 (prunedFactor H v)]
  apply sum_congr rfl
  intro k _
  by_cases hhall : DemandHall (residual N H) (values k)
  · simp only [hhall, true_and, ite_true]
    by_cases hp : Positive (values k)
    · rw [ite_eq_left hp, Fintype.prod_sum_type]
      have hf (l : Inside H ⊕ A) :=
        kappa_sum (k l) _ (Nat.le_of_lt_succ (k l).isLt) (prunedFactor H v l)
      simp_rw [hf]
      congr 1
      · apply prod_congr rfl
        intro i _
        have hi := hp i
        change 0 < (k (.inl i) : ℕ) at hi
        generalize he : (k (.inl i) : ℕ) = m at *
        cases m with
        | zero => omega
        | succ m =>
          simp [prunedFactor, kappa, sourceT]
      · apply prod_congr rfl
        intro j _
        generalize (k (.inr j) : ℕ) = m
        cases m <;> simp [prunedFactor, kappa, sourceS, psi]
    · rw [ite_eq_right hp]
      unfold Positive at hp
      push Not at hp
      obtain ⟨i, hi⟩ := hp
      apply prod_eq_zero (mem_univ (.inl i))
      rw [kappa_sum _ _ (Nat.le_of_lt_succ (k (.inl i)).isLt)]
      have hz : (k (.inl i) : ℕ) = 0 := Nat.eq_zero_of_le_zero hi
      simp [hz, prunedFactor]
  · simp [hhall]

end ThawinrakRegroup
