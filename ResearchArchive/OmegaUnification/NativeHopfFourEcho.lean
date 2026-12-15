import NativeHopfEcho
namespace NativeHopfFourEcho
open NativeHopfEcho NativeHopfCanonical NativeWords Real Filter
noncomputable section

def invert (a b c d : ℝ) := if b = 0 then -d else a*(a+c)/b-b

theorem steps (x e : ℝ) :
    echo x e 0 + echo x e 2 = 2*cos (π*e/128)*echo x e 1 ∧
    echo x e 1 + echo x e 3 = 2*cos (π*e/128)*echo x e 2 ∧
    echo x e 2 + echo x e 4 = 2*cos (π*e/128)*echo x e 3 := by
  exact ⟨by convert recStep x e 1 using 1; norm_num,
    by convert recStep x e 2 using 1; norm_num,
    by convert recStep x e 3 using 1; norm_num⟩

theorem global (x e : ℝ) :
    invert (echo x e 1) (echo x e 2) (echo x e 3) (echo x e 4) = echo x e 0 := by
  obtain ⟨p,q,r⟩ := steps x e
  unfold invert
  split
  next h =>
    rw [h,mul_zero] at q
    rw [show echo x e 3 = -echo x e 1 by linarith,mul_neg] at r
    linarith
  next h =>
    rw [q]
    field_simp
    nlinarith [congrArg (fun t : ℝ => t * echo x e 2) p]

theorem recurrence (x e b : ℝ) :
    echo x e 0 = 2*(cos (π*e/128)+b)*(echo x e 1+echo x e 3) -
      (2+4*cos (π*e/128)*b)*echo x e 2 - echo x e 4 := by
  obtain ⟨p,q,r⟩ := steps x e
  linarith [congrArg (fun t : ℝ => 2*b*t) q]

def close (x e y f ε : ℝ) :=
  ∀ m : ℝ, m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 → |echo x e m - echo y f m| ≤ ε

theorem stability (x e y f ε : ℝ) (h : close x e y f ε) :
    |echo x e 0 - echo y f 0| ≤ 15*ε := by
  let a := cos (π*e/128)
  let b := cos (π*f/128)
  let d := fun m => echo x e m - echo y f m
  have p : |a| ≤ 1 := abs_cos_le_one _
  have q : |b| ≤ 1 := abs_cos_le_one _
  have h1 : |d 1| ≤ ε := h 1 (by simp)
  have h2 : |d 2| ≤ ε := h 2 (by simp)
  have h3 : |d 3| ≤ ε := h 3 (by simp)
  have h4 : |d 4| ≤ ε := h 4 (by simp)
  have A : |2*(a+b)| ≤ 4 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le a b]
  have B : |2+4*a*b| ≤ 6 := by
    have k := abs_add_le (2:ℝ) (4*a*b)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by norm_num : (0:ℝ)<4)] at k
    nlinarith [mul_le_mul p q (abs_nonneg _) zero_le_one]
  have eq : echo x e 0 - echo y f 0 =
      2*(a+b)*(d 1+d 3) - (2+4*a*b)*d 2 - d 4 := by
    rw [recurrence x e b,recurrence y f a]
    unfold a b d
    ring
  rw [eq]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) h4).trans
  rw [abs_mul,abs_mul (2+4*a*b)]
  have u := mul_le_mul A ((abs_add_le _ _).trans (add_le_add h1 h3))
    (abs_nonneg _) (by norm_num)
  have v := mul_le_mul B h2 (abs_nonneg _) (by norm_num)
  linarith

def poly (a b c d : ℝ) := 2*b*(1-2*b^2+2*a*c)-d

theorem polynomial (x e : ℝ) :
    poly (echo x e 1) (echo x e 2) (echo x e 3) (echo x e 4) = echo x e 0 := by
  let u := π*(x+2*e)/128
  let v := π*e/128
  have aux : echo x e 1 * echo x e 3 = echo x e 2 ^ 2 + cos v ^ 2 - 1 := by
    change cos (π*(x+1*e)/128) * cos (π*(x+3*e)/128) = cos u ^ 2 + cos v ^ 2 - 1
    rw [show π*(x+1*e)/128 = u-v by unfold u v; ring,
      show π*(x+3*e)/128 = u+v by unfold u v; ring,cos_sub,cos_add]
    have h : sin u ^ 2 * sin v ^ 2 = (1-cos u ^ 2)*(1-cos v ^ 2) := by
      rw [← sin_sq u,← sin_sq v]
    linarith
  unfold poly
  rw [mul_assoc 2 (echo x e 1),aux]
  have z := recurrence x e 0
  obtain ⟨_,q,_⟩ := steps x e
  rw [q] at z
  unfold v
  linarith

theorem deficit (x e : ℝ) :
    (circular x / 128)^2 ≤ 1-echo x e 0 ∧
    1-echo x e 0 ≤ 2*(π/256*circular x)^2 := by
  obtain ⟨l,r⟩ := NativeHopfRaw.bounds x
  have p : 0 ≤ circular x := by
    by_contra! h
    have z := mul_neg_of_pos_of_neg (show 0 < π/256 by positivity) h
    linarith [abs_nonneg (sin (π*x/256))]
  have u := pow_le_pow_left₀ (by positivity) l 2
  have v := pow_le_pow_left₀ (abs_nonneg _) r 2
  rw [sq_abs] at u v
  have a : echo x e 0 = 1 - 2*sin (π*x/256)^2 := by
    simp only [echo,zero_mul,add_zero]
    rw [show π*x/128 = 2*(π*x/256) by ring,cos_two_mul']
    linarith [sin_sq_add_cos_sq (π*x/256)]
  constructor <;> nlinarith

theorem transfer (x e y f : ℕ → ℝ) (K : ℝ)
    (h : ∀ᶠ n in atTop, close (x n) (e n) (y n) (f n) ((K*windowRate n)^2))
    (b : controlled (fun n => circular (x n))) : controlled (fun n => circular (y n)) := by
  obtain ⟨C,hC,c⟩ := b
  refine ⟨128*(2*(π/256*C)+4*|K|),by positivity,?_⟩
  filter_upwards [c,h] with n hn u
  have p : 0 ≤ windowRate n := by unfold windowRate; positivity
  have w := (abs_le.mp (stability _ _ _ _ _ u)).2
  have v := (deficit (x n) (e n)).2
  have t := (deficit (y n) (f n)).1
  have a := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs] at a
  have z := mul_le_mul_of_nonneg_left a (sq_nonneg (π/256))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have k := mul_nonneg (show 0 ≤ π/256*C by positivity) (abs_nonneg K)
  have j := mul_nonneg k (sq_nonneg (windowRate n))
  nlinarith [sq_nonneg (π/256*C*windowRate n),sq_nonneg (K*windowRate n),
    congrArg (fun t : ℝ => t * windowRate n ^ 2) (sq_abs K)]

theorem robustRH (S : Finset ℕ) (e y f : ℕ → ℝ) (K : ℝ)
    (h : ∀ᶠ n in atTop, close (remainder S n) (e n) (y n) (f n) ((K*windowRate n)^2)) :
    controlled (fun n => circular (y n)) ↔ RiemannHypothesis := by
  have eq : controlled (fun n => circular (remainder S n)) ↔ controlled (remainder S) := by
    have b := (limit S).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 128))
    constructor <;> rintro ⟨C,hC,c⟩ <;> refine ⟨C,hC,?_⟩ <;>
      filter_upwards [b,c] with n u v <;> simpa only [circular_small _ u.le,abs_abs] using v
  rw [← speed S,← eq]
  refine ⟨transfer y f (remainder S) e K ?_,transfer _ _ _ _ _ h⟩
  filter_upwards [h] with n u
  intro m hm
  rw [abs_sub_comm]
  exact u m hm

#print axioms robustRH
#print axioms polynomial
#print axioms global
#print axioms stability
end
end NativeHopfFourEcho
