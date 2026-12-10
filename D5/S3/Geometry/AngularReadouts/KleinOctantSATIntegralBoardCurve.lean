/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATIntegralBoardCurve
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATIntegralBoardCurve
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Clear the entire rational board curve with one positive denominator. Specialization at an integer node and at minus one gives an integer multiple of the node difference. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalBoardClearing
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseResidueBounds

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegralBoardCurve
open Finset Polynomial ThreeLiteralRookClauses
open ThreeLiteralReverseProjection (unflatten)
open KleinOctantSATTwoClauseRookCurve (BoardModel curve leaf)
open KleinOctantSATRationalBoardClearing (column denominator cleared inputBits)
open KleinOctantSATTwoClauseResidueBounds (slots radius)
set_option autoImplicit false
variable {k : ℕ}

private def slotDen (A : Matrix (Fin k) (Fin k) ℚ) (s : Fin (slots k)) : ℕ :=
  Sum.elim (fun c => (unflatten A c).den) (fun _ => 1) (finSumFinEquiv.symm s)

private noncomputable def factor (A : Matrix (Fin k) (Fin k) ℚ) (s : Fin (slots k)) : ℤ[X] :=
  Sum.elim (fun c => let q := unflatten A c
                     if q < 0 then C (-q.num)*X else C q.num)
    (fun _ => X) (finSumFinEquiv.symm s)

noncomputable def integralCurve (A : Matrix (Fin k) (Fin k) ℚ) : ℤ[X] :=
  ∑ a : BoardModel k, ∏ s, if a.val s then factor A s else C (slotDen A s : ℤ)

private theorem product_den (A : Matrix (Fin k) (Fin k) ℚ) :
    (∏ s, slotDen A s)=denominator A := by
  rw [←finSumFinEquiv.prod_comp (slotDen A),Fintype.prod_sum_type]
  simp only [slotDen,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,prod_const_one,mul_one]
  rw [←finProdFinEquiv.prod_comp (fun c : Fin (Area k) => (unflatten A c).den),
    Fintype.prod_prod_type,Finset.prod_comm]
  simp [denominator,column,unflatten]

private theorem eval_factor (A : Matrix (Fin k) (Fin k) ℚ) (s : Fin (slots k)) (z : ℤ) :
    (((factor A s).eval z : ℤ) : ℚ)=(slotDen A s : ℚ)*(leaf A s).eval (z : ℚ) := by
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective s
  cases u with
  | inl c =>
    let q := unflatten A c
    have h : q*q.den=q.num :=
      (eq_div_iff (by exact_mod_cast q.den_ne_zero)).mp (Rat.num_div_den q).symm
    simp only [factor,slotDen,leaf,Equiv.symm_apply_apply,Sum.elim_inl,SignedPermanentInterpolation.entry]
    change (((if q<0 then C (-q.num)*X else C q.num).eval z : ℤ) : ℚ)=
      ↑q.den*((if q<0 then C (-q)*X else C q).eval (z : ℚ))
    split_ifs <;> simp only [eval_mul,eval_C,eval_X,Int.cast_mul,Int.cast_neg] <;> rw [←h] <;> ring
  | inr i => simp [factor,slotDen,leaf]

theorem evaluate (A : Matrix (Fin k) (Fin k) ℚ) (z : ℤ) :
    (((integralCurve A).eval z : ℤ) : ℚ)=(denominator A : ℚ)*(curve A).eval (z : ℚ) := by
  rw [KleinOctantSATTwoClauseRookCurve.evaluate,←product_den,Nat.cast_prod,Finset.mul_sum]
  simp only [integralCurve,eval_finsetSum,Int.cast_sum,eval_prod,Int.cast_prod]
  apply sum_congr rfl
  intro a _
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro s _
  cases a.val s <;> simp [eval_factor]

theorem signed (A : Matrix (Fin k) (Fin k) ℚ) :
    (integralCurve A).eval (-1)=(cleared A).permanent := by
  have h := evaluate A (-1)
  rw [Int.cast_neg,Int.cast_one,KleinOctantSATTwoClauseRookCurve.at_signed,mul_comm,
    ←KleinOctantSATRationalBoardClearing.permanent] at h
  exact_mod_cast h

theorem difference (A : Matrix (Fin k) (Fin k) ℚ) (n : ℕ) :
    (n : ℤ)+1 ∣ (integralCurve A).eval (n : ℤ)-(cleared A).permanent := by
  simpa [signed] using Polynomial.sub_dvd_eval_sub (n : ℤ) (-1) (integralCurve A)

theorem signed_bound (A : Matrix (Fin k) (Fin k) ℚ) {b : ℕ} (hb : inputBits A≤b) :
    (cleared A).permanent.natAbs≤radius k b := by
  have h i j := (KleinOctantSATRationalBoardClearing.entry_bound A i j).trans
    (Nat.pow_le_pow_right (by decide : 0<2) hb)
  simpa only [KleinOctantSATTwoClauseResidue.partition_signed] using
    KleinOctantSATTwoClauseResidueBounds.partition_bound _ b
      (KleinOctantSATTwoClauseResidueBounds.signed_bound (cleared A) b h)

/-- Bound an unreduced integer numerator for the exact rational sample at a binary node. -/
theorem sample_bound (A : Matrix (Fin k) (Fin k) ℚ) {b n e : ℕ} (hb : inputBits A≤b)
    (hn : n≤2^e) : ((integralCurve A).eval (n : ℤ)).natAbs≤radius k (b+e) := by
  have localBits (c : Fin (Area k)) : KleinOctantSATRationalBoardClearing.entryBits (unflatten A c)≤b := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective c
    simp only [unflatten,Equiv.symm_apply_apply]
    apply le_trans _ hb
    exact (single_le_sum (f:=fun i => KleinOctantSATRationalBoardClearing.entryBits (A i j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (single_le_sum (f:=fun j => ∑ i, KleinOctantSATRationalBoardClearing.entryBits (A i j))
        (fun _ _ => Nat.zero_le _) (mem_univ j))
  have localBound (a : BoardModel k) (s : Fin (slots k)) :
      ((if a.val s then factor A s else C (slotDen A s : ℤ)).eval (n : ℤ)).natAbs≤2^(b+e) := by
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective s
    cases u with
    | inl c =>
      let q := unflatten A c
      have bits : q.num.natAbs.size+q.den.size≤b := localBits c
      have hnum := (Nat.lt_size_self q.num.natAbs).le.trans
        (Nat.pow_le_pow_right (by decide : 0<2) (show q.num.natAbs.size≤b by omega))
      have hden := (Nat.lt_size_self q.den).le.trans
        (Nat.pow_le_pow_right (by decide : 0<2) (show q.den.size≤b by omega))
      have hp : 2^b≤2^(b+e) := Nat.pow_le_pow_right (by decide) (by omega)
      have hm := Nat.mul_le_mul hnum hn
      rw [←pow_add] at hm
      cases a.val _ <;> simp only [Bool.false_eq_true,ite_false,ite_true,slotDen,factor,
        Equiv.symm_apply_apply,Sum.elim_inl,eval_C,Int.natAbs_natCast]
      · exact hden.trans hp
      · split_ifs <;> simp only [eval_mul,eval_C,eval_X,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
        · exact hm
        · exact hnum.trans hp
    | inr i =>
      have hp : 2^e≤2^(b+e) := Nat.pow_le_pow_right (by decide) (by omega)
      cases a.val _ <;> simp [factor,slotDen,Nat.one_le_two_pow,hn.trans hp]
  have term (a : BoardModel k) :
      (∏ s, (if a.val s then factor A s else C (slotDen A s : ℤ)).eval (n : ℤ)).natAbs≤
        (2^(b+e))^(slots k) := by
    change Int.natAbsHom _≤_
    rw [map_prod]
    simpa using prod_le_prod (s:=univ) (fun s _ => localBound a s)
  have count : Fintype.card (BoardModel k)≤2^(slots k) := by
    simpa using Fintype.card_le_of_injective (fun a : BoardModel k => a.val) Subtype.coe_injective
  rw [integralCurve,eval_finsetSum]
  simp_rw [eval_prod]
  apply (Int.natAbs_sum_le ..).trans
  apply (sum_le_sum (s:=univ) (fun a _ => term a)).trans
  simp only [sum_const,card_univ,nsmul_eq_mul]
  apply (Nat.mul_le_mul_right _ count).trans_eq
  rw [←pow_mul,←pow_add]
  congr 1
  unfold KleinOctantSATTwoClauseResidueBounds.exponent
  ring

end D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegralBoardCurve
