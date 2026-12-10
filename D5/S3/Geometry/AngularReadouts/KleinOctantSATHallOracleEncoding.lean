/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallOracleEncoding
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallOracleEncoding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact padded Hall answers have a common denominator given by the product of the input denominators, and their integer numerators have polynomial bit length at all sampled nodes. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleEncoding
set_option autoImplicit false

open Finset Polynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallEdgeSieve
open KleinOctantSATHallPaddedRectangles KleinOctantSATHallPaddedQueries
variable {n : ℕ}
abbrev Num (n : ℕ) := Cell n → ℤ
abbrev Den (n : ℕ) := Cell n → ℕ

def input (p : Num n) (q : Den n) : Board n := fun i j => (p (i,j):ℚ)/(q (i,j):ℚ)
def denom (q : Den n) : ℕ := ∏ c,q c
def factorNum (p : Num n) (q : Den n) (u : ℕ) (D : Mask n) (c : Cell n) : ℤ :=
  if c∈survives D then (q c:ℤ)+p c*u else q c

noncomputable def numer (p : Num n) (q : Den n) (u : ℕ) (F : Mask n) : ℤ :=
  ∑ D : Mask n,(F.card.choose (D.card+1):ℤ)*∏ c,factorNum p q u D c

theorem clear (p : Num n) (q : Den n) (positive : ∀ c,0<q c) (u : ℕ) (F : Mask n) :
    (denom q:ℚ)*answer (input p q) u F=(numer p q u F:ℚ) := by
  have piece (D : Mask n) : (denom q:ℚ)*(maskProduct (input p q) D).eval (u:ℚ)=
      ((∏ c,factorNum p q u D c:ℤ):ℚ) := by
    rw [maskProduct,eval_prod]
    simp only [eval_add,eval_one,eval_mul,eval_C,eval_X]
    have extend : (∏ c ∈ survives D,(1+input p q c.1 c.2*(u:ℚ))) =
        ∏ c : Cell n,if c∈survives D then 1+input p q c.1 c.2*(u:ℚ) else 1 := by
      rw [←prod_filter]
      congr 1
      ext; simp
    rw [extend,denom,Nat.cast_prod,←prod_mul_distrib,Int.cast_prod]
    apply prod_congr rfl
    rintro ⟨i,j⟩ _
    have nz : (q (i,j):ℚ)≠0 := by exact_mod_cast (positive (i,j)).ne'
    by_cases h : (i,j)∈survives D <;> simp [factorNum,input,h]
    field_simp
  rw [weighted,mul_sum,numer,Int.cast_sum]
  apply sum_congr rfl
  intro D _
  rw [mul_left_comm,piece,Int.cast_mul,Int.cast_natCast]

theorem magnitude (p : Num n) (q : Den n) (B u : ℕ) (F : Mask n)
    (hp : ∀ c,(p c).natAbs≤B) (hq : ∀ c,q c≤B) :
    denom q≤B^(n*n) ∧ (numer p q u F).natAbs≤2^(4*n)*(B*(u+1))^(n*n) := by
  have loc (D : Mask n) (c : Cell n) : (factorNum p q u D c).natAbs≤B*(u+1) := by
    unfold factorNum
    split_ifs
    · have h := Int.natAbs_add_le (q c:ℤ) (p c*u)
      rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at h
      have t := Nat.mul_le_mul_right u (hp c)
      linarith only [h,t,hq c]
    · simp only [Int.natAbs_natCast]
      exact (hq c).trans (Nat.le_mul_of_pos_right _ (by omega))
  have raw (D : Mask n) : (∏ c,factorNum p q u D c).natAbs≤(B*(u+1))^(n*n) := by
    change Int.natAbsHom (∏ c,factorNum p q u D c)≤_
    rw [map_prod]
    simpa [Cell] using Finset.prod_le_prod (s:=univ) (fun c _ => loc D c)
  have fc : F.card≤2*n := by simpa [Vert,two_mul] using F.card_le_univ
  have per (D : Mask n) : ((F.card.choose (D.card+1):ℤ)*∏ c,factorNum p q u D c).natAbs ≤
      2^(2*n)*(B*(u+1))^(n*n) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul ((Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) fc)) (raw D)
  constructor
  · simpa [denom,Cell] using Finset.prod_le_prod (s:=univ) (fun c _ => hq c)
  · refine (Int.natAbs_sum_le ..).trans ((sum_le_sum (fun D _ => per D)).trans_eq ?_)
    have sz : Fintype.card (Mask n)=2^(2*n) := by simp [Mask,Vert,two_mul]
    simp only [sum_const,card_univ,nsmul_eq_mul,sz]
    change 2^(2*n)*(2^(2*n)*(B*(u+1))^(n*n))=2^(4*n)*(B*(u+1))^(n*n)
    rw [←mul_assoc,←pow_add]
    congr 2
    omega

theorem query_range (A : Board n) (z : ℚ) (F : Mask n) (p : Cell (n+n)) :
    entry A z F p=0 ∨ entry A z F p=1 ∨ ∃ i j,entry A z F p= -z*A i j := by
  obtain ⟨i,hi⟩ := number.surjective p.1
  obtain ⟨j,hj⟩ := number.surjective p.2
  obtain ⟨a,b⟩ := p
  dsimp at hi hj
  subst a; subst b
  cases i with
  | inl i =>
    cases j with
    | inl j => right; right; exact ⟨i,j,by simp [entry,allowedRow,allowedCol,core]; ring⟩
    | inr j => by_cases h : Sum.inr j∈F <;> simp [entry,allowedRow,allowedCol,core,h]
  | inr i =>
    cases j with
    | inl j => by_cases h : Sum.inl i∈F <;> simp [entry,allowedRow,allowedCol,core,h]
    | inr j =>
      by_cases h : Sum.inl i∈F ∧ Sum.inr j∈F <;> simp [entry,allowedRow,allowedCol,core,h]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleEncoding
