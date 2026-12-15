import NativeFive
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace NativeFive
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Gate := Fin 64
abbrev V := ℤ × ℤ × ℤ
def axis (i : Fin 3) : V := if i = 0 then (1,0,0) else if i = 1 then (0,1,0) else (0,0,1)
def dir (i : Fin 9) : V :=
  if i.val < 3 then axis ⟨i.val%3,by omega⟩ else
  let s : ℤ := if i.val%2 = 0 then 1 else -1
  if i.val < 5 then (1,s,0) else if i.val < 7 then (1,0,s) else (0,1,s)

def lin (g : Gate) (v : V) := coeff g 0*v.1 + coeff g 1*v.2.1 + coeff g 2*v.2.2
def quad (g : Gate) (v : V) :=
  let (x,y,z) := v
  coeff g 3*(x*x)+coeff g 4*(y*y)+coeff g 5*(z*z)+coeff g 6*(x*y)+
    coeff g 7*(x*z)+coeff g 8*(y*z)

theorem split (g : Gate) :
    (∀ i, quad g (axis i) = 0) ∨ (∀ i, lin g (dir i) = 0) := by
  revert g
  decide +kernel

theorem axisPick : ∀ g, ∃ i, quad g (axis i) = 0 := by decide +kernel
theorem tanPick : ∀ g h, ∃ i, lin g (dir i) = 0 ∧ lin h (dir i) = 0 := by decide +kernel

theorem obstruction (a b c d : Gate) :
    (∃ i, quad a (axis i) = 0 ∧ quad b (axis i) = 0 ∧ quad c (axis i) = 0 ∧ quad d (axis i) = 0) ∨
    (∃ i, lin a (dir i) = 0 ∧ lin b (dir i) = 0 ∧ lin c (dir i) = 0 ∧ lin d (dir i) = 0) := by
  rcases split a with ha|ha <;> rcases split b with hb|hb <;>
    rcases split c with hc|hc <;> rcases split d with hd|hd
  · obtain ⟨v,h0⟩ := axisPick a
    exact .inl ⟨v,h0,hb v,hc v,hd v⟩
  · obtain ⟨v,h0⟩ := axisPick d
    exact .inl ⟨v,ha v,hb v,hc v,h0⟩
  · obtain ⟨v,h0⟩ := axisPick c
    exact .inl ⟨v,ha v,hb v,h0,hd v⟩
  · obtain ⟨v,h0,h1⟩ := tanPick a b
    exact .inr ⟨v,h0,h1,hc v,hd v⟩
  · obtain ⟨v,h0⟩ := axisPick b
    exact .inl ⟨v,ha v,h0,hc v,hd v⟩
  · obtain ⟨v,h0,h1⟩ := tanPick a c
    exact .inr ⟨v,h0,hb v,h1,hd v⟩
  · obtain ⟨v,h0,h1⟩ := tanPick a d
    exact .inr ⟨v,h0,hb v,hc v,h1⟩
  · obtain ⟨v,h0,h1⟩ := tanPick a a
    exact .inr ⟨v,h0,hb v,hc v,hd v⟩
  · obtain ⟨v,h0⟩ := axisPick a
    exact .inl ⟨v,h0,hb v,hc v,hd v⟩
  · obtain ⟨v,h0,h1⟩ := tanPick b c
    exact .inr ⟨v,ha v,h0,h1,hd v⟩
  · obtain ⟨v,h0,h1⟩ := tanPick b d
    exact .inr ⟨v,ha v,h0,hc v,h1⟩
  · obtain ⟨v,h0,h1⟩ := tanPick b a
    exact .inr ⟨v,h1,h0,hc v,hd v⟩
  · obtain ⟨v,h0,h1⟩ := tanPick c d
    exact .inr ⟨v,ha v,hb v,h0,h1⟩
  · obtain ⟨v,h0,h1⟩ := tanPick c a
    exact .inr ⟨v,h1,hb v,h0,hd v⟩
  · obtain ⟨v,h0,h1⟩ := tanPick d a
    exact .inr ⟨v,h1,hb v,hc v,h0⟩
  · obtain ⟨v,h0,h1⟩ := tanPick a a
    exact .inr ⟨v,h0,hb v,hc v,hd v⟩

def size (v : V) := v.1^2 + v.2.1^2 + v.2.2^2

theorem limits : ∀ i, size (dir i) ≤ 2 ∧ 0 < size (dir i) ∧
    (∀ g, |quad g (dir i)| ≤ 16) ∧ (∃ j, |lin j (dir i)| ≥ 4 ∧ quad j (dir i) = 0) := by
  decide +kernel

theorem axisFail : ∀ i, size (axis i) = 1 ∧ ∃ j, quad j (axis i) ≠ 0 := by decide +kernel

noncomputable section
def obs (v : V) (w s : ℚ) (g : Gate) : ℝ :=
  reading g w ((s*v.1 : ℚ) : ℝ) ((s*v.2.1 : ℚ) : ℝ) ((s*v.2.2 : ℚ) : ℝ)

theorem expand (v : V) (w s : ℚ) (g : Gate) :
    obs v w s g = ((lin g v : ℝ)*w*s + (quad g v : ℝ)*s^2)/4 := by
  simp [obs,reading,lin,quad]
  ring

theorem arc (N t : ℚ) (hn : 0 < N) :
    ((t^2-N)/(t^2+N))^2 + N*(2*t/(t^2+N))^2 = 1 := by
  field_simp
  ring

theorem large_ratio (N : ℚ) (hn : 0 < N) (hu : N ≤ 2) (C : ℝ) :
    ∃ w s : ℚ, w^2+N*s^2 = 1 ∧ 0 < s ∧ 4*C*(s:ℝ) < w := by
  obtain ⟨t,ht⟩ := exists_nat_gt (8*|C|+3)
  have hp : 0 < (t:ℝ) := by linarith [abs_nonneg C]
  have htq : 0 < (t:ℚ) := by exact_mod_cast hp
  refine ⟨_,_,arc N t hn,by positivity,?_⟩
  push_cast
  rw [← mul_div_assoc]
  have hr : (0:ℝ) < N := by exact_mod_cast hn
  apply div_lt_div_of_pos_right _ (by positivity)
  have hu' : (N:ℝ) ≤ 2 := by exact_mod_cast hu
  nlinarith [mul_lt_mul_of_pos_right ht hp,mul_le_mul_of_nonneg_right (le_abs_self C) hp.le,
    abs_nonneg C]

theorem four_lower (a b c d : Gate) (C : ℝ) (hc0 : 0 ≤ C) :
    ∃ (w x y z : ℚ) (e : ℝ) (j : Gate),
      w^2+x^2+y^2+z^2 = 1 ∧ 0 ≤ e ∧
      (∀ g ∈ [a,b,c,d], |reading g w x y z| ≤ e) ∧
      C*e < |reading j w x y z| := by
  have unit (v : V) (w s : ℚ) (h : w^2+(size v : ℚ)*s^2 = 1) :
      w^2+(s*v.1)^2+(s*v.2.1)^2+(s*v.2.2)^2 = 1 := by
    simp [size] at h
    linarith
  rcases obstruction a b c d with ⟨i,ha,hb,hc,hd⟩|⟨i,ha,hb,hc,hd⟩
  · obtain ⟨hs,j,hj⟩ := axisFail i
    refine ⟨_,_,_,_,0,j,unit (axis i) 0 1 (by simp [hs]),le_rfl,?_,?_⟩
    · intro g hg
      change |obs (axis i) 0 1 g| ≤ 0
      rw [expand]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl <;> simp_all
    · change C*0 < |obs (axis i) 0 1 j|
      rw [expand,mul_zero,abs_pos]
      simp [hj]
  obtain ⟨hu,hp,hq,j,hj,hz⟩ := limits i
  obtain ⟨w,s,hn,hs,hw⟩ := large_ratio (size (dir i)) (by exact_mod_cast hp)
    (by exact_mod_cast hu) C
  have ps : (0:ℝ) < s := by exact_mod_cast hs
  have pw : (0:ℝ) < w := lt_of_le_of_lt (by positivity) hw
  refine ⟨_,_,_,_,4*(s:ℝ)^2,j,unit (dir i) w s hn,by positivity,?_,?_⟩
  · intro g hg
    have hl : lin g (dir i) = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl <;> assumption
    change |obs (dir i) w s g| ≤ _
    rw [expand,hl]
    have h : |(quad g (dir i):ℝ)| ≤ 16 := by exact_mod_cast hq g
    simp only [Int.cast_zero,zero_mul,zero_add,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (s:ℝ)),
      abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (s:ℝ))]
  · change _ < |obs (dir i) w s j|
    have h : 4 ≤ |(lin j (dir i):ℝ)| := by exact_mod_cast hj
    rw [expand,hz]
    simp only [Int.cast_zero,zero_mul,add_zero,abs_div,abs_mul,abs_of_pos ps,abs_of_pos pw,
      abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    linarith [mul_lt_mul_of_pos_right hw ps,
      mul_le_mul_of_nonneg_right h (mul_pos pw ps).le]

#print axioms four_lower
end
#print axioms obstruction
end NativeFive
