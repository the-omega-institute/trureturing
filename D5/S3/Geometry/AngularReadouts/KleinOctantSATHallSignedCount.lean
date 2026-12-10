/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallSignedCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallSignedCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For any dense rational matrix and rational threshold, the sign of their full Hall comparison is the sign of a sum of bounded integers indexed by one pair of vertex subsets. All denominators clear simultaneously. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleEncoding

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedCount
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles
open KleinOctantSATHallThreshold KleinOctantSATHallOracleEncoding
variable {n : ℕ}

def factor (p : Num n) (q : Den n) (r : Rect n) (c : Cell n) : ℤ :=
  if c.1∈r.1 ∧ c.2∈r.2 then (q c:ℤ)-p c else q c

def block (p : Num n) (q : Den n) (r : Rect n) := ∏ c, factor p q r c

/-- Put the constant term at the empty pair; each boundary rectangle supplies one penalty. -/
def charge (p : Num n) (q : Den n) (a : ℤ) (b : ℕ) (r : Rect n) : ℤ :=
  (if r=(∅,∅) then ((b:ℤ)-a)*denom q else 0) -
    (if r.1.card+r.2.card=n+1 then (b:ℤ)*block p q r else 0)

noncomputable def value (p : Num n) (q : Den n) : ℚ :=
  aeval (fun c : Cell n => (p c:ℚ)/q c) (polynomial (bank n n))

private theorem block_clear (p : Num n) (q : Den n) (hq : ∀ c,0<q c) (r : Rect n) :
    (denom q:ℚ)*(∏ c ∈ cells r, (1-(p c:ℚ)/q c))=(block p q r:ℚ) := by
  have extend : (∏ c ∈ cells r, (1-(p c:ℚ)/q c)) =
      ∏ c : Cell n, if c∈cells r then 1-(p c:ℚ)/q c else 1 := by
    rw [←prod_filter]
    simp
  rw [extend,denom,Nat.cast_prod,←prod_mul_distrib,block,Int.cast_prod]
  apply prod_congr rfl
  intro c _
  have nz : (q c:ℚ)≠0 := by exact_mod_cast (hq c).ne'
  by_cases h : c.1∈r.1 ∧ c.2∈r.2 <;> simp [factor,cells,h]
  field_simp

theorem cleared (p : Num n) (q : Den n) (hq : ∀ c,0<q c) (a : ℤ) (b : ℕ) :
    (denom q:ℚ)*((b:ℚ)*value p q-a) = (∑ r : Rect n,charge p q a b r : ℤ) := by
  classical
  have full : bank n n=univ.filter fun r : Rect n => r.1.card+r.2.card=n+1 := by
    ext r
    have cap : radius r≤n := (min_le_left ..).trans (by simpa using r.1.card_le_univ)
    simp [bank,cap]
  have identity : (∑ r : Rect n,charge p q a b r) =
      ((b:ℤ)-a)*denom q - (b:ℤ)*∑ r ∈ bank n n,block p q r := by
    simp only [charge,sum_sub_distrib,Finset.sum_ite_eq',mem_univ,ite_true,full,
      ←sum_filter,mul_sum]
  rw [identity]
  simp only [value,polynomial,map_sub,map_sum,map_prod,map_one,aeval_X,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_sum]
  have h := congrArg (fun x : ℚ => (b:ℚ)*x)
    (show (denom q:ℚ)*(∑ r ∈ bank n n, ∏ c ∈ cells r, (1-(p c:ℚ)/q c)) =
      ∑ r ∈ bank n n,(block p q r:ℚ) by rw [mul_sum]; exact sum_congr rfl fun r _ => block_clear p q hq r)
  linarith only [h]

theorem strict (p : Num n) (q : Den n) (hq : ∀ c,0<q c) (a : ℤ) (b : ℕ) (hb : 0<b) :
    (a:ℚ)/b < value p q ↔ 0 < ∑ r : Rect n,charge p q a b r := by
  have pos : (0:ℚ)<denom q := by exact_mod_cast (Finset.prod_pos (s:=univ) (fun c _ => hq c))
  have bp : (0:ℚ)<b := by exact_mod_cast hb
  rw [div_lt_iff₀ bp,mul_comm]
  have eq := cleared p q hq a b
  rw [←Int.cast_pos (R:=ℚ),←eq,mul_pos_iff_of_pos_left pos,sub_pos]

/-- Width of the unsigned offset used to turn one signed contribution into a majority. -/
def width (n L : ℕ) := (L+1)*(n*n+1)+1

theorem charge_bound (p : Num n) (q : Den n) (a : ℤ) (b L : ℕ) (r : Rect n)
    (hp : ∀ c,(p c).natAbs≤2^L) (hq : ∀ c,q c≤2^L) (ha : a.natAbs≤2^L) (hb : b≤2^L) :
    (charge p q a b r).natAbs≤2^(width n L) := by
  let M := 2^(L+1)
  have md : 2^L≤M := Nat.pow_le_pow_right (by decide) (by omega)
  have m2 : 2^L+2^L=M := by dsimp [M]; rw [pow_succ]; omega
  have fd (c : Cell n) : (factor p q r c).natAbs≤M := by
    dsimp [factor]
    split
    · exact (Int.natAbs_sub_le ..).trans (by simpa only [Int.natAbs_natCast] using (Nat.add_le_add (hq c) (hp c)).trans_eq m2)
    · exact (hq c).trans md
  have bl : (block p q r).natAbs≤M^(n*n) := by
    change Int.natAbsHom (∏ c, factor p q r c)≤_
    rw [map_prod]
    simpa [Cell] using Finset.prod_le_prod (s:=univ) (fun c _ => fd c)
  have den : denom q≤M^(n*n) := by
    simpa [denom,Cell] using Finset.prod_le_prod (s:=univ) (fun c _ => (hq c).trans md)
  have coef : ((b:ℤ)-a).natAbs≤M :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add hb ha).trans_eq m2)
  have x : (((b:ℤ)-a)*denom q).natAbs≤M^(n*n+1) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_succ,mul_comm]
    exact Nat.mul_le_mul den coef
  have y : ((b:ℤ)*block p q r).natAbs≤M^(n*n+1) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_succ,mul_comm]
    exact Nat.mul_le_mul bl (hb.trans md)
  have lim : M^(n*n+1)+M^(n*n+1)=2^(width n L) := by
    change _ = 2^((L+1)*(n*n+1)+1)
    rw [pow_succ 2 ((L+1)*(n*n+1)), pow_mul 2 (L+1) (n*n+1)]
    change _ = M^(n*n+1)*2
    omega
  unfold charge
  apply (Int.natAbs_sub_le ..).trans
  apply (Nat.add_le_add _ _).trans_eq lim
  · split <;> simp_all only [Int.natAbs_zero,Nat.zero_le]
  · split <;> simp_all only [Int.natAbs_zero,Nat.zero_le]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedCount
