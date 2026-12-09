/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBlueIntervals
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBlueIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In the compiled CNF grid each blue numerator bit is determined by interval endpoints of linear size. The negative complementary-pair row has a separate carry at offset zero. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantMixedClausePairs

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBlueIntervals
set_option autoImplicit false

open KleinOctantClauseLayout KleinOctantClauseReduction KleinOctantClauseFiber KleinOctantClauseBits
open KleinOctantMixedClausePairs TernarySupportTransfer
variable {c n : ℕ}

theorem columnNumber (j : Fin n) (p : Bool) : (vars n (.inl (j,p))).val=2*j.val+p.toNat := by
  cases p
  · change 0+2*j.val=2*j.val+0; omega
  · change 1+2*j.val=2*j.val+1; omega

theorem rowOriginal (r : Fin c) : (rows c n (.inl (.inl r))).val=r.val := rfl
theorem rowPair (j : Fin n) (p : Bool) : (rows c n (.inl (.inr (j,p)))).val=c+2*j.val+p.toNat := by
  cases p
  · change c+(0+2*j.val)=c+2*j.val+0; omega
  · change c+(1+2*j.val)=c+2*j.val+1; omega

private theorem bitOne (h : ℕ) : Nat.testBit 1 h=decide (h=0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem bitThree (h : ℕ) : Nat.testBit 3 h=decide (h<2) := by
  change (2^2-1 : ℕ).testBit h=_
  exact Nat.testBit_two_pow_sub_one 2 h

private theorem pairMask (f : Matrix c n) (j : Fin n) (p : Bool) (k : Fin (n*2+1)) :
    clauseSet f (rows c n (.inl (.inr (j,p)))) k=decide (2*j.val≤k.val ∧ k.val<2*j.val+2) := by
  obtain ⟨⟨l,b⟩|u,rfl⟩ := (vars n).surjective k
  · simp only [clauseSet,Equiv.symm_apply_apply,selected,columnNumber,decide_eq_decide,Fin.ext_iff]
    cases b <;> simp <;> omega
  · simp only [clauseSet,Equiv.symm_apply_apply,selected]
    change false=decide (2*j.val≤n*2+u.val ∧ n*2+u.val<2*j.val+2)
    simp; omega

theorem fullPair (f : Matrix c n) (j : Fin n) (p : Bool) :
    full (clauseSet f (rows c n (.inl (.inr (j,p)))))=3*2^(2*j.val) := by
  let s := clauseSet f (rows c n (.inl (.inr (j,p))))
  apply Nat.eq_of_testBit_eq
  intro h
  rw [Nat.testBit_mul_two_pow,bitThree]
  by_cases ht : h<n*2+1
  · have d := KleinOctantPhysicalCube.middle 0 0 (ones s) (⟨h,ht⟩ : Fin (n*2+1))
    simp only [KleinOctantPhysicalCube.padded,Nat.zero_add,pow_zero,Nat.mul_zero,Nat.one_mul] at d
    change (readWord (ones s)).testBit h=_
    rw [d]
    simp only [ones,s,pairMask]
    by_cases inside : 2*j.val≤h ∧ h<2*j.val+2
    · simp [inside,show h-2*j.val<2 by omega]
    · rw [ite_eq_right (by simpa using inside)]
      change false = _
      by_cases before : 2*j.val≤h
      · simp [before,show ¬h-2*j.val<2 from by omega]
      · simp [before]
  · have e := (bound (ones s)).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : n*2+1≤h))
    change (readWord (ones s)).testBit h=_
    rw [Nat.testBit_lt_two_pow e]
    simp [show ¬h-2*j.val<2 from by omega]

private theorem low (k h : ℕ) : (2^k+1 : ℕ).testBit h=
    decide (if k=0 then h=1 else h=0 ∨ h=k) := by
  by_cases z : k=0
  · subst k
    change (2^1 : ℕ).testBit h=decide (h=1)
    rw [Nat.testBit_two_pow,decide_eq_decide]
    exact eq_comm
  · have lim : 1<2^k := Nat.one_lt_two_pow (by omega)
    have e := Nat.testBit_two_pow_mul_add 1 lim h
    simp only [Nat.mul_one,bitOne] at e
    rw [e]
    simp only [z,ite_false]
    split <;> rw [decide_eq_decide] <;> omega

/-- Set bits below k+2 come from 2^k+1; the carry coincides at k=0. -/
def negativeBit (H k h : ℕ) :=
  decide ((if k=0 then h=1 else h=0 ∨ h=k) ∨ (k+2≤h ∧ h<H))

theorem negativeBit_spec (H k h : ℕ) (room : k+2≤H) :
    (2^H-(3*2^k-1) : ℕ).testBit h=negativeBit H k h := by
  have large : 2^H=2^(k+2)*2^(H-(k+2)) := by rw [←pow_add]; congr 1; omega
  have splitPow : (2:ℕ)^(k+2)=4*2^k := by rw [pow_add]; ring
  have pos : 0<(2:ℕ)^k := Nat.two_pow_pos _
  have hi : 0<(2:ℕ)^(H-(k+2)) := Nat.two_pow_pos _
  have form : 2^H-(3*2^k-1)=2^(k+2)*(2^(H-(k+2))-1)+(2^k+1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,←large,splitPow]
    have le : 4*2^k≤(2:ℕ)^H := by rw [large,splitPow]; exact Nat.le_mul_of_pos_right _ hi
    omega
  rw [form,Nat.testBit_two_pow_mul_add _ (show 2^k+1<2^(k+2) by rw [splitPow]; omega),low,Nat.testBit_two_pow_sub_one]
  unfold negativeBit
  by_cases cut : h<k+2
  · rw [ite_eq_left cut,decide_eq_decide]; constructor
    · exact Or.inl
    · rintro (a|a); exact a; omega
  · rw [ite_eq_right cut,decide_eq_decide]
    split <;> omega

def blueBit (i : Fin (c+n*2+1)) (h : ℕ) :=
  let H := height (c+n*2) (n*2+1)
  match (rows c n).symm i with
  | .inl (.inr (j,false)) => negativeBit H (shift i+2*j.val) h
  | _ => decide (h=H)

theorem blueBit_spec (f : Matrix c n) (i : Fin (c+n*2+1)) (h : ℕ) :
    (scale (c+n*2) (n*2+1)-threshold (4^i.val) (clauseSet f i) (signs c n i)).testBit h=blueBit i h := by
  rw [←power]
  obtain ⟨(r|⟨j,p⟩)|u,rfl⟩ := (rows c n).surjective i
  · simp [signs,sign,threshold,blueBit,Nat.testBit_two_pow,eq_comm]
  · cases p with
    | true => simp [signs,sign,threshold,blueBit,Nat.testBit_two_pow,eq_comm]
    | false =>
      simp only [signs,Equiv.symm_apply_apply,sign,threshold,Bool.false_eq_true,ite_false,blueBit,fullPair]
      rw [←shift_eq,show ∀ a b : ℕ, 2^a*(3*2^b)=3*2^(a+b) by intros; rw [pow_add]; ring]
      apply negativeBit_spec
      unfold height shift
      have := (rows c n (Sum.inl (Sum.inr (j,false)))).isLt
      omega
  · simp [signs,sign,threshold,blueBit,Nat.testBit_two_pow,eq_comm]


end D5.S3.Geometry.AngularReadouts.KleinOctantBlueIntervals
