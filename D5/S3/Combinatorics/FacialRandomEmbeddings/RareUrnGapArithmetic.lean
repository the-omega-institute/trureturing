/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/RareUrnGapArithmetic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/RareUrnGapArithmetic
   mirror-E: none(waiver:literal-three-sample-residual)
   anchors: []
   utility: none
   digest: Exact extremal signed residuals of the rare consecutive-length urn gap. -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic

def P (N j : ℤ) : ℤ := -55*j^2+(96*N-27)*j-27*N^2-15*N+28
def X (N j : ℤ) : ℤ := 39*N-39*j-16
def Y (N j : ℤ) : ℤ := 3*N-j-3

theorem norm_residual (N j : ℤ) :
    (X N j)^2-91*(Y N j)^2=165-26*P N j := by
  unfold X Y P
  ring

private theorem sq_mod_seven (x : ℤ) :
    x*x%7 = 0 ∨ x*x%7 = 1 ∨ x*x%7 = 2 ∨ x*x%7 = 4 := by
  rw [Int.mul_emod]
  have ha : 0 ≤ x % 7 := Int.emod_nonneg _ (by decide)
  have hb : x % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  interval_cases (x % 7) <;> norm_num

private theorem sq_mod_three (x : ℤ) :
    x*x%3 = 0 ∨ x*x%3 = 1 := by
  rw [Int.mul_emod]
  have ha : 0 ≤ x % 3 := Int.emod_nonneg _ (by decide)
  have hb : x % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  interval_cases (x % 3) <;> norm_num

private theorem sq_zero_seven (x : ℤ) (h : x*x%7=0) : x%7=0 := by
  rw [Int.mul_emod] at h
  have ha : 0 ≤ x % 7 := Int.emod_nonneg _ (by decide)
  have hb : x % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  interval_cases (x % 7) <;> norm_num at *

/-- Positive residuals start at six; negative ones start at minus eight. -/
theorem residual_gap (N j : ℤ) : P N j = 0 ∨ 6 ≤ P N j ∨ P N j ≤ -8 := by
  have hmod3 : P N j % 3 = 0 ∨ P N j % 3 = 1 := by
    have hr : P N j = 3*(-18*j*j+32*N*j-9*j-9*N*N-5*N+9)+(1-j*j) := by
      unfold P
      ring
    rw [hr]
    rcases sq_mod_three j with h|h <;> omega
  have hmod2 : P N j % 2 = 0 := by
    let m := (N-j)
    have h := Int.mul_emod m (m-1) 2
    have hp : m*(m-1)%2=0 := by
      rw [h]
      by_cases hm : m%2=0
      · rw [hm]; norm_num
      · have h0 : (m-1)%2=0 := by omega
        rw [h0]; norm_num
    have hr : P N j = m*(m-1)+2*(-28*j*j+49*N*j-14*N*N-7*N-14*j+14) := by
      unfold P m
      ring
    omega
  generalize hh : P N j = q at hmod2 hmod3 ⊢
  have h := norm_residual N j
  rw [hh] at h
  by_contra H
  push Not at H
  have hz : q = 4 ∨ q = -2 ∨ q = -4 ∨ q = -6 := by omega
  have hs := sq_mod_seven (X N j)
  have hsy := sq_mod_seven (Y N j)
  simp only [pow_two] at h
  rcases hz with rfl|rfl|rfl|rfl
  · omega
  · have hx : X N j * X N j % 7 = 0 := by omega
    have h7 := sq_zero_seven (X N j) hx
    let a := X N j / 7
    have hxa : X N j = 7*a := by dsimp [a]; omega
    rw [hxa] at h
    have h' : 49*(a*a)-91*(Y N j*Y N j)=217 := by linarith only [h, show 7*a*(7*a)=49*(a*a) by ring]
    omega
  · omega
  · omega

def step (z : ℤ × ℤ) : ℤ × ℤ :=
  (1574*z.1+15015*z.2, 165*z.1+1574*z.2)

def ray (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => step z
  | n+1 => step (step (ray z n))

def seed (q : ℤ) (sign : Bool) : ℤ × ℤ :=
  if q=6 then (10,if sign then 1 else -1) else (88,if sign then 9 else -9)

private theorem step_norm (z : ℤ × ℤ) :
    (step z).1^2-91*(step z).2^2 = z.1^2-91*z.2^2 := by
  simp only [step]
  ring

/-- Both extremal residuals occur along two explicit positive integer rays. -/
theorem four_ray_fibers (q : ℤ) (hq : q=6 ∨ q= -8) (sign : Bool) (n : ℕ) :
    let z := ray (seed q sign) n
    z.1^2-91*z.2^2=165-26*q ∧ z.1%39=23 ∧
      (z.1+z.2)%2=1 ∧ 23≤z.1 ∧ 1≤z.2 := by
  induction n with
  | zero => rcases hq with rfl|rfl <;> cases sign <;> norm_num [ray,seed,step]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [ray, step_norm, step_norm, ih.1]
    rcases ih with ⟨_,hres,hpar,hx,hy⟩
    simp only [step]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · trivial
    · omega
    · omega
    · linarith only [hx,hy]
    · linarith only [hx,hy]

theorem recover_residual (q : ℤ) (hq : q=6 ∨ q= -8) (sign : Bool) (n : ℕ) :
    let z := ray (seed q sign) n
    let d := (z.1-23)/39
    let s := (z.2-3*d-2)/2
    P (d+s+2) (s+1)=q := by
  dsimp only
  let z := ray (seed q sign) n
  let d := (z.1-23)/39
  let s := (z.2-3*d-2)/2
  change P (d+s+2) (s+1)=q
  obtain ⟨hn,hr,hpar,_,_⟩ := four_ray_fibers q hq sign n
  change z.1^2-91*z.2^2=165-26*q at hn
  change z.1%39=23 at hr
  change (z.1+z.2)%2=1 at hpar
  have hx : X (d+s+2) (s+1)=z.1 := by
    unfold X d
    omega
  have hy : Y (d+s+2) (s+1)=z.2 := by
    unfold Y s d
    omega
  have h := norm_residual (d+s+2) (s+1)
  rw [hx,hy,hn] at h
  omega

private theorem ray_growth (q : ℤ) (hq : q=6 ∨ q= -8) (sign : Bool) (n : ℕ) :
    let z := ray (seed q sign) n
    (39*(n:ℤ)+23 ≤ z.1) ∧ 13*z.2 ≥ z.1+3 := by
  induction n with
  | zero => rcases hq with rfl|rfl <;> cases sign <;> norm_num [ray,seed,step]
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih
    obtain ⟨_,_,_,hx0,hy0⟩ := four_ray_fibers q hq sign n
    simp only [ray,step,Nat.cast_succ]
    constructor <;> linarith only [hx,hy,hx0,hy0]

/-- Each of the four explicit rays gives arbitrarily large actual nonnegative urn parameters. -/
theorem unbounded_extremal_residuals (q : ℤ) (hq : q=6 ∨ q= -8) (sign : Bool)
    (bound : ℕ) :
    ∃ N j : ℤ, (bound:ℤ)≤N ∧ 0<j ∧ j<N ∧ P N j=q := by
  let z := ray (seed q sign) bound
  let d := (z.1-23)/39
  let s := (z.2-3*d-2)/2
  obtain ⟨hx,hy⟩ := ray_growth q hq sign bound
  obtain ⟨_,hr,hpar,_,_⟩ := four_ray_fibers q hq sign bound
  change 39*(bound:ℤ)+23≤z.1 at hx
  change 13*z.2≥z.1+3 at hy
  change z.1%39=23 at hr
  have hd : (bound:ℤ)≤d := by unfold d; omega
  have hs : 0≤s := by unfold s d; omega
  exact ⟨d+s+2,s+1,by omega,by omega,by omega,recover_residual q hq sign bound⟩

#print axioms unbounded_extremal_residuals
#print axioms four_ray_fibers
#print axioms recover_residual
#print axioms residual_gap
end D5.S3.Combinatorics.FacialRandomEmbeddings.RareUrnGapArithmetic
