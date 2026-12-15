import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NativeFive

theorem energy (w x y z e : ℝ)
    (a : |z*(-w-x+y)| ≤ e) (b : |x*(-w-y+z)| ≤ e) (c : |y*(-w-x-z)| ≤ e)
    (d : |x^2-z^2| ≤ e) (f : |y^2-z^2| ≤ e) :
    x^2 ≤ 6*e ∧ y^2 ≤ 6*e ∧ z^2 ≤ 6*e := by
  let m := min |x| (min |y| |z|)
  have hm : 0 ≤ m := le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
  have mx : m ≤ |x| := min_le_left _ _
  have my : m ≤ |y| := (min_le_right _ _).trans (min_le_left _ _)
  have mz : m ≤ |z| := (min_le_right _ _).trans (min_le_right _ _)
  have he := (abs_nonneg _).trans a
  have h : m^2 = x^2 ∨ m^2 = y^2 ∨ m^2 = z^2 := by
    unfold m
    rcases min_choice |x| (min |y| |z|) with h|h
    · rw [h,sq_abs]; exact .inl rfl
    rw [h]
    rcases min_choice |y| |z| with k|k <;> rw [k,sq_abs] <;> simp
  have hd := abs_le.mp d
  have hf := abs_le.mp f
  have ux : x^2 ≤ m^2+2*e := by rcases h with h|h|h <;> linarith
  have H (u v : ℝ) (hu : m ≤ |u|) (hv : |u*v| ≤ e) : |m*v| ≤ e := by
    rw [abs_mul,abs_of_nonneg hm]
    rw [abs_mul] at hv
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans hv
  have ha := abs_le.mp (H _ _ mz a)
  have hb := abs_le.mp (H _ _ mx b)
  have hc := abs_le.mp (H _ _ my c)
  have ht : |m*(x-3*y)| ≤ 4*e := by rw [abs_le]; constructor <;> linarith
  have bound : m^2 ≤ 4*e := by
    by_contra! hn
    have hx : |x| ≤ 2*m := by nlinarith [sq_abs x]
    have hy : m ≤ |x-3*y| := by
      have hh := abs_sub_le (0:ℝ) x (3*y)
      rw [zero_sub,abs_neg,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at hh
      linarith
    rw [abs_mul,abs_of_nonneg hm] at ht
    nlinarith [mul_le_mul_of_nonneg_left hy hm]
  rcases h with h|h|h <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem mixed (w x y z e : ℝ)
    (a : |z*(-w-x+y)| ≤ e) (b : |x*(-w-y+z)| ≤ e) (c : |y*(-w-x-z)| ≤ e)
    (d : |x^2-z^2| ≤ e) (f : |y^2-z^2| ≤ e) :
    |w*x| ≤ 13*e ∧ |w*y| ≤ 13*e ∧ |w*z| ≤ 13*e ∧
    |x*y| ≤ 6*e ∧ |x*z| ≤ 6*e ∧ |y*z| ≤ 6*e := by
  obtain ⟨hx,hy,hz⟩ := energy w x y z e a b c d f
  have aux (u v : ℝ) (hu : u^2 ≤ 6*e) (hv : v^2 ≤ 6*e) : |u*v| ≤ 6*e := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u-v),sq_nonneg (u+v)]
  have h := aux x y hx hy
  have i := aux x z hx hz
  have j := aux y z hy hz
  refine ⟨?_,?_,?_,h,i,j⟩
  all_goals
    rw [abs_le] at a b c h i j ⊢
    constructor <;> linarith

def bit (n d : ℕ) : ℤ := if n/d%2 = 0 then 1 else -1

def coeff (g : Fin 64) (i : ℕ) : ℤ :=
  let a := bit (g.val/8) 4
  let b := bit (g.val/8) 2
  let c := bit (g.val/8) 1
  let d := bit (g.val%8) 4
  let e := bit (g.val%8) 2
  let h := bit (g.val%8) 1
  let p := 1+a*d+b*e+c*h
  let q := e*c-h*b
  let r := h*a-d*c
  let s := d*b-e*a
  let u := d-a
  let v := e-b
  let t := h-c
  match i with
  | 0 => p*u
  | 1 => p*v
  | 2 => p*t
  | 3 => q*u
  | 4 => r*v
  | 5 => s*t
  | 6 => q*v+r*u
  | 7 => q*t+s*u
  | _ => r*t+s*v

noncomputable section

def reading (g : Fin 64) (w x y z : ℝ) : ℝ :=
  ((coeff g 0:ℝ)*(w*x) +
    (coeff g 1:ℝ)*(w*y) +
    (coeff g 2:ℝ)*(w*z) +
    (coeff g 3:ℝ)*(x*x) +
    (coeff g 4:ℝ)*(y*y) +
    (coeff g 5:ℝ)*(z*z) +
    (coeff g 6:ℝ)*(x*y) +
    (coeff g 7:ℝ)*(x*z) +
    (coeff g 8:ℝ)*(y*z)) / 4

set_option maxHeartbeats 4000000

theorem weight : ∀ g : Fin 64, |coeff g 0| * 13 + |coeff g 1| * 13 + |coeff g 2| * 13 + |coeff g 3| * 6 + |coeff g 4| * 6 + |coeff g 5| * 6 + |coeff g 6| * 6 + |coeff g 7| * 6 + |coeff g 8| * 6 ≤ 156 := by
  decide +kernel

theorem linear_five (w x y z e : ℝ)
    (a : |z*(-w-x+y)| ≤ e) (b : |x*(-w-y+z)| ≤ e) (c : |y*(-w-x-z)| ≤ e)
    (d : |x^2-z^2| ≤ e) (f : |y^2-z^2| ≤ e) (g : Fin 64) :
    |reading g w x y z| ≤ 39*e := by
  obtain ⟨p,q,r,s,t,u⟩ := mixed w x y z e a b c d f
  obtain ⟨i,j,k⟩ := energy w x y z e a b c d f
  have he := (abs_nonneg _).trans a
  have hw : |(coeff g 0:ℝ)| * 13 + |(coeff g 1:ℝ)| * 13 + |(coeff g 2:ℝ)| * 13 + |(coeff g 3:ℝ)| * 6 + |(coeff g 4:ℝ)| * 6 + |(coeff g 5:ℝ)| * 6 + |(coeff g 6:ℝ)| * 6 + |(coeff g 7:ℝ)| * 6 + |(coeff g 8:ℝ)| * 6 ≤ 156 := by
    exact_mod_cast weight g
  have aux (n : ℕ) (v K : ℝ) (hv : |v| ≤ K*e) :
      |(coeff g n:ℝ)*v| ≤ |(coeff g n:ℝ)| * K*e := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have h0 := abs_le.mp (aux 0 (w*x) 13 p)
  have h1 := abs_le.mp (aux 1 (w*y) 13 q)
  have h2 := abs_le.mp (aux 2 (w*z) 13 r)
  have h3 := abs_le.mp (aux 3 (x*x) 6 (by simpa [← sq] using i))
  have h4 := abs_le.mp (aux 4 (y*y) 6 (by simpa [← sq] using j))
  have h5 := abs_le.mp (aux 5 (z*z) 6 (by simpa [← sq] using k))
  have h6 := abs_le.mp (aux 6 (x*y) 6 s)
  have h7 := abs_le.mp (aux 7 (x*z) 6 t)
  have h8 := abs_le.mp (aux 8 (y*z) 6 u)
  unfold reading
  rw [abs_le]
  have H := mul_le_mul_of_nonneg_right hw he
  constructor <;> linarith only [H,h0,h1,h2,h3,h4,h5,h6,h7,h8]

theorem five_probes (w x y z e : ℝ)
    (h : ∀ j ∈ ([1,3,4,5,11] : List (Fin 64)), |reading j w x y z| ≤ e)
    (g : Fin 64) : |reading g w x y z| ≤ 39*e := by
  have h1 : reading 1 w x y z = z*(-w-x+y) := by
    rw [reading,show coeff 1 0 = 0 by decide +kernel,
      show coeff 1 1 = 0 by decide +kernel,
      show coeff 1 2 = -4 by decide +kernel,
      show coeff 1 3 = 0 by decide +kernel,
      show coeff 1 4 = 0 by decide +kernel,
      show coeff 1 5 = 0 by decide +kernel,
      show coeff 1 6 = 0 by decide +kernel,
      show coeff 1 7 = -4 by decide +kernel,
      show coeff 1 8 = 4 by decide +kernel]
    push_cast
    ring
  have h4 : reading 4 w x y z = x*(-w-y+z) := by
    rw [reading,show coeff 4 0 = -4 by decide +kernel,
      show coeff 4 1 = 0 by decide +kernel,
      show coeff 4 2 = 0 by decide +kernel,
      show coeff 4 3 = 0 by decide +kernel,
      show coeff 4 4 = 0 by decide +kernel,
      show coeff 4 5 = 0 by decide +kernel,
      show coeff 4 6 = -4 by decide +kernel,
      show coeff 4 7 = 4 by decide +kernel,
      show coeff 4 8 = 0 by decide +kernel]
    push_cast
    ring
  have h11 : reading 11 w x y z = y*(-w-x-z) := by
    rw [reading,show coeff 11 0 = 0 by decide +kernel,
      show coeff 11 1 = -4 by decide +kernel,
      show coeff 11 2 = 0 by decide +kernel,
      show coeff 11 3 = 0 by decide +kernel,
      show coeff 11 4 = 0 by decide +kernel,
      show coeff 11 5 = 0 by decide +kernel,
      show coeff 11 6 = -4 by decide +kernel,
      show coeff 11 7 = 0 by decide +kernel,
      show coeff 11 8 = -4 by decide +kernel]
    push_cast
    ring
  have h5 : reading 5 w x y z = -(x^2-z^2) := by
    rw [reading,show coeff 5 0 = 0 by decide +kernel,
      show coeff 5 1 = 0 by decide +kernel,
      show coeff 5 2 = 0 by decide +kernel,
      show coeff 5 3 = -4 by decide +kernel,
      show coeff 5 4 = 0 by decide +kernel,
      show coeff 5 5 = 4 by decide +kernel,
      show coeff 5 6 = 0 by decide +kernel,
      show coeff 5 7 = 0 by decide +kernel,
      show coeff 5 8 = 0 by decide +kernel]
    push_cast
    ring
  have h3 : reading 3 w x y z = y^2-z^2 := by
    rw [reading,show coeff 3 0 = 0 by decide +kernel,
      show coeff 3 1 = 0 by decide +kernel,
      show coeff 3 2 = 0 by decide +kernel,
      show coeff 3 3 = 0 by decide +kernel,
      show coeff 3 4 = 4 by decide +kernel,
      show coeff 3 5 = -4 by decide +kernel,
      show coeff 3 6 = 0 by decide +kernel,
      show coeff 3 7 = 0 by decide +kernel,
      show coeff 3 8 = 0 by decide +kernel]
    push_cast
    ring
  apply linear_five w x y z e
  · simpa only [h1] using h 1 (by decide)
  · simpa only [h4] using h 4 (by decide)
  · simpa only [h11] using h 11 (by decide)
  · simpa only [h5,abs_neg] using h 5 (by decide)
  · simpa only [h3] using h 3 (by decide)

#print axioms five_probes
#print axioms linear_five
end
#print axioms mixed
#print axioms energy
end NativeFive
