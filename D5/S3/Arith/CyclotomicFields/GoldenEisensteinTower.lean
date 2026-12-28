/- GID: D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenEisensteinTower
   mirror-E: none(waiver:finite-eisenstein-grade-arithmetic)
   anchors: []
   utility: none
   digest: Exact uniformizer grade separation, balanced Smith-layer counts, and two-stage integer lift recurrence. -/
import Mathlib.Tactic

namespace D5.S3.Arith.CyclotomicFields.GoldenEisensteinTower

theorem grade_mod (e i v : ℕ) (hi : i < e) :
    (e*v+i)%e=i := by
  rw [Nat.add_mod, Nat.mul_mod]
  simp [Nat.mod_eq_of_lt hi]

theorem grade_separation (e i j v w : ℕ) (hi : i < e) (hj : j < e)
    (h : e*v+i=e*w+j) : i=j := by
  have hm := congrArg (fun x : ℕ => x%e) h
  rwa [grade_mod e i v hi, grade_mod e j w hj] at hm

theorem grade_floor (e i v : ℕ) (hv : 1≤v) :
    e≤e*v+i := by
  have h := Nat.mul_le_mul_left e hv
  simpa using le_trans h (Nat.le_add_right (e*v) i)

theorem grade_floor_eq (e i v : ℕ) (he : 0<e) (hi : i<e) (hv : 1≤v) :
    e*v+i=e ↔ i=0 ∧ v=1 := by
  constructor
  · intro h
    have h' : e*v+i=e*1+0 := by simpa using h
    have hi0 := grade_separation e i 0 v 1 hi he h'
    subst i
    simp only [Nat.add_zero] at h
    have h'' : e*v=e*1 := by simpa using h
    exact ⟨rfl, Nat.mul_left_cancel he h''⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem balanced_layer (e a r j : ℕ) (hr : r<e) :
    min e (e*a+r-j*e)=if j<a then e else if j=a then r else 0 := by
  by_cases hj : j<a
  · have h := Nat.mul_le_mul_left e (show j+1≤a by omega)
    rw [Nat.mul_add, Nat.mul_one, mul_comm e j] at h
    have hh : e≤e*a+r-j*e := by omega
    simp [hj, min_eq_left hh]
  · by_cases hja : j=a
    · subst j
      rw [mul_comm e a]
      simp [Nat.min_eq_right hr.le]
    · have h := Nat.mul_le_mul_left e (show a+1≤j by omega)
      rw [Nat.mul_add, Nat.mul_one,mul_comm e j] at h
      have hh : e*a+r-j*e=0 := by omega
      simp [hj,hja,hh]

theorem balanced_exponent_sum (e a r : ℕ) (hr : r≤e) :
    r*(a+1)+(e-r)*a=e*a+r := by
  have h : (e-r)+r=e := Nat.sub_add_cancel hr
  rw [Nat.mul_add, Nat.mul_one]
  calc
    r*a+r+(e-r)*a = ((e-r)+r)*a+r := by ring
    _ = e*a+r := by rw [h]

theorem below_lift_prefix (p e R : ℕ) (b : ℕ → ℕ)
    (h0 : b 0=1)
    (hbound : ∀ j, j<R → (p-1)*p^j<e)
    (hstep : ∀ j, (p-1)*b j<e → b (j+1)=p*b j) :
    ∀ j, j≤R → b j=p^j := by
  intro j
  induction j with
  | zero => simpa
  | succ j ih =>
    intro hj
    have hj' : j<R := by omega
    have heq := ih (by omega)
    have hlt : (p-1)*b j<e := by rw [heq]; exact hbound j hj'
    rw [hstep j hlt, heq, pow_succ, mul_comm]

theorem above_lift_tail (p e R : ℕ) (b : ℕ → ℕ)
    (hR : e<(p-1)*b R)
    (hstep : ∀ j, e<(p-1)*b j → b (j+1)=b j+e) :
    ∀ k, b (R+k)=b R+e*k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hge : b R ≤ b (R+k) := by rw [ih]; omega
    have hlt : e<(p-1)*b (R+k) :=
      lt_of_lt_of_le hR (Nat.mul_le_mul_left _ hge)
    rw [Nat.add_succ,hstep (R+k) hlt,ih,Nat.mul_succ]
    omega

end D5.S3.Arith.CyclotomicFields.GoldenEisensteinTower
