import Mathlib.Tactic
namespace NativeSlotChamber
noncomputable section

def ok (a b c d : ℝ) : Prop :=
  0 < a ∧ 0 ≤ d ∧ d ≤ c ∧ c ≤ b ∧ 1000*b ≤ 415*a ∧ b+c+d ≤ a

theorem reduce (a b c d : ℝ) (p : 0 < a) (q : b ≤ a) (r : c ≤ b)
    (s : d ≤ c) (t : 0 ≤ d) :
    ok a b c d ∨
    ok (a+b) (a-b) (c+d) (c-d) ∨
    ok (a+b) (c+d) (a-b) (c-d) ∨
    ok (a+b) (c+d) (c-d) (a-b) ∨
    ok (a+b+c+d) (a+b-c-d) (a-b+c-d) |a-b-c+d| := by
  by_cases h : 1000*b ≤ 415*a ∧ b+c+d ≤ a
  · exact .inl ⟨p,t,s,r,h⟩
  push Not at h
  have z : 415*a < 1000*b ∨ a < b+c+d := by
    by_cases v : 1000*b ≤ 415*a
    · exact .inr (h v)
    exact .inl (lt_of_not_ge v)
  by_cases l : 1000*(c+d) ≤ 415*(a+b)
  · have u : 1000*(a-b) ≤ 415*(a+b) := by rcases z with z|z <;> linarith
    rcases le_total (c+d) (a-b) with e|e
    · right; left; unfold ok; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
    rcases le_total (c-d) (a-b) with f|f
    · right; right; left; unfold ok; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
    right; right; right; left
    unfold ok
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  right; right; right; right
  have u : a ≤ b+c+d := by rcases z with z|z <;> linarith
  unfold ok
  rcases le_total 0 (a-b-c+d) with v|v
  · rw [abs_of_nonneg v]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  rw [abs_of_nonpos v]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

structure Rules (P : ℝ → ℝ → ℝ → ℝ → Prop) : Prop where
  ab : ∀ {a b c d}, P a b c d → P b a c d
  bc : ∀ {a b c d}, P a b c d → P a c b d
  cd : ∀ {a b c d}, P a b c d → P a b d c
  flip : ∀ {a b c d}, P a b c d → P a b c (-d)
  pair : ∀ {a b c d}, P a b c d → P (a+b) (a-b) (c+d) (c-d)

variable {P : ℝ → ℝ → ℝ → ℝ → Prop}

theorem positive (R : Rules P) {a b c d} (h : P a b c d) :
    P |a| |b| |c| |d| := by
  have f {w x y z} (u : P w x y z) : P w x y |z| := by
    rcases le_total 0 z with l|l
    · rwa [abs_of_nonneg l]
    rw [abs_of_nonpos l]
    exact R.flip u
  have g {w x y z} (u : P w x y z) : P |w| x y z :=
    R.ab (R.bc (R.cd (f (R.cd (R.bc (R.ab u))))))
  exact g (R.ab (g (R.ab (R.cd (f (R.cd (f h)))))))

theorem sorted (R : Rules P) {a b c d : ℝ} (h : P a b c d)
    (n : 0 < a^2+b^2+c^2+d^2) :
    ∃ w x y z, P w x y z ∧ 0 < w ∧ x ≤ w ∧ y ≤ x ∧ z ≤ y ∧ 0 ≤ z := by
  have f {w x y z} (u : P w x y z) : P (max w x) (min w x) y z := by
    rcases le_total w x with l|l
    · rw [max_eq_right l,min_eq_left l]; exact R.ab u
    rwa [max_eq_left l,min_eq_right l]
  have g {w x y z} (u : P w x y z) : P w (max x y) (min x y) z := by
    rcases le_total x y with l|l
    · rw [max_eq_right l,min_eq_left l]; exact R.bc u
    rwa [max_eq_left l,min_eq_right l]
  have k {w x y z} (u : P w x y z) : P w x (max y z) (min y z) := by
    rcases le_total y z with l|l
    · rw [max_eq_right l,min_eq_left l]; exact R.cd u
    rwa [max_eq_left l,min_eq_right l]
  have pos : 0 < max (max (max |a| |b|) |c|) |d| := by
    by_contra! bad
    simp only [max_le_iff,abs_nonpos_iff] at bad
    obtain ⟨⟨⟨r,s⟩,t⟩,v⟩ := bad
    simp [r,s,t,v] at n
  refine ⟨_,_,_,_,f (g (f (k (g (f (positive R h)))))),?_,?_,?_,?_,?_⟩
  all_goals have ha := abs_nonneg a; have hb := abs_nonneg b; have hc := abs_nonneg c; have hd := abs_nonneg d
  all_goals grind

theorem chamber (R : Rules P) {a b c d : ℝ} (h : P a b c d)
    (n : 0 < a^2+b^2+c^2+d^2) : ∃ w x y z, P w x y z ∧ ok w x y z := by
  obtain ⟨w,x,y,z,f,p,q,r,s,t⟩ := sorted R h n
  have g := R.pair f
  rcases reduce w x y z p q r s t with e|e|e|e|e
  · exact ⟨_,_,_,_,f,e⟩
  · exact ⟨_,_,_,_,g,e⟩
  · exact ⟨_,_,_,_,R.bc g,e⟩
  · exact ⟨_,_,_,_,R.cd (R.bc g),e⟩
  have v := R.pair (R.bc g)
  rw [show w+x+(y+z) = w+x+y+z by ring,
    show w+x-(y+z) = w+x-y-z by ring,
    show w-x+(y-z) = w-x+y-z by ring,
    show w-x-(y-z) = w-x-y+z by ring] at v
  rcases le_total 0 (w-x-y+z) with l|l
  · rw [abs_of_nonneg l] at e
    exact ⟨_,_,_,_,v,e⟩
  rw [abs_of_nonpos l] at e
  exact ⟨_,_,_,_,R.flip v,e⟩

theorem normalize {a b c d : ℝ} (h : ok a b c d) :
    0 ≤ d/a ∧ d/a ≤ c/a ∧ c/a ≤ b/a ∧ b/a ≤ 415/1000 ∧ b/a+c/a+d/a ≤ 1 := by
  obtain ⟨p,q,r,s,t,u⟩ := h
  refine ⟨div_nonneg q p.le, div_le_div_of_nonneg_right r p.le,
    div_le_div_of_nonneg_right s p.le,?_,?_⟩
  · rw [div_le_iff₀ p]
    linarith
  rw [← add_div,← add_div,div_le_iff₀ p,one_mul]
  exact u

#print axioms chamber
#print axioms normalize
end
end NativeSlotChamber
