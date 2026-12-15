import NativeHopfEchoNoise
namespace NativeHopfEchoMinimax
open NativeHopfEchoNoise NativeHopfFourEcho NativeHopfEcho NativeWords Real Filter
noncomputable section

abbrev Decoder := ℝ → ℝ → ℝ → ℝ → ℝ
def chord (x : ℝ) := √(1-echo x 0 0)
def accurate (D : Decoder) (ε R : ℝ) :=
  ∀ x e u v w z : ℝ, |u| ≤ ε → |v| ≤ ε → |w| ≤ ε → |z| ≤ ε →
    |D (echo x e 1+u) (echo x e 2+v) (echo x e 3+w) (echo x e 4+z) - chord x| ≤ R

def estimate : Decoder := fun a b c d => √(1-poly a b c d)

theorem lower (D : Decoder) (ε R : ℝ) (p : 0 ≤ ε) (h : ε ≤ 1)
    (a : accurate D ε R) : √(2*ε) ≤ 2*R := by
  let x := 128*arccos (1-2*ε)/π
  have b (m : ℝ) : echo x 0 m = 1-2*ε := by
    unfold echo
    rw [show π*(x+m*0)/128 = arccos (1-2*ε) by unfold x; field_simp; ring,
      cos_arccos (by linarith) (by linarith)]
  have u : |ε| ≤ ε := (abs_of_nonneg p).le
  have v : |-ε| ≤ ε := by rwa [abs_neg]
  have y := a 0 0 (-ε) (-ε) (-ε) (-ε) v v v v
  have z := a x 0 ε ε ε ε u u u u
  simp [chord,echo] at y
  simp only [chord,b,show 1-2*ε+ε = 1 + -ε by ring,show 1-(1-2*ε) = 2*ε by ring] at z
  linarith [abs_le.mp y,abs_le.mp z]

theorem root (a b r : ℝ) (h : |a-b| ≤ r) : |√a-√b| ≤ √r := by
  have p := (abs_nonneg _).trans h
  have k : |max a 0 - max b 0| ≤ r := by
    rcases le_total a 0 with u|u <;> rcases le_total b 0 with v|v <;>
      simp only [max_eq_left,max_eq_right,u,v] <;>
      apply abs_le.mpr <;> constructor <;> linarith [abs_le.mp h]
  have f (x : ℝ) : √x ^ 2 = max x 0 := by
    rcases le_total x 0 with t|t
    · rw [max_eq_right t,sqrt_eq_zero_of_nonpos t]; ring
    · rw [max_eq_left t,sq_sqrt t]
  rw [← f,← f] at k
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_abs,sq_sqrt p]
  rcases le_total (√a) (√b) with t|t
  · nlinarith [abs_le.mp k,mul_le_mul_of_nonneg_left t (sqrt_nonneg a)]
  · nlinarith [abs_le.mp k,mul_le_mul_of_nonneg_left t (sqrt_nonneg b)]

theorem upper (ε : ℝ) (h : ε ≤ 1) : accurate estimate ε (√(59*ε)) := by
  intro x e u v w z hu hv hw hz
  apply root
  rw [show echo x 0 0 = echo x e 0 by simp [echo]]
  exact perturb x e u v w z ε hu hv hw hz h

theorem rate (ε : ℕ → ℝ) (h : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ 1) :
    (∃ D : ℕ → Decoder, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      accurate (D n) (ε n) (C*windowRate n)) ↔ controlled (fun n => √(ε n)) := by
  constructor
  · rintro ⟨D,C,hC,b⟩
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [h,b] with n p a
    rw [abs_of_nonneg (sqrt_nonneg _),mul_assoc]
    exact (sqrt_le_sqrt (show ε n ≤ 2*ε n by linarith [p.1])).trans
      (lower _ _ _ p.1 p.2 a)
  · rintro ⟨C,hC,b⟩
    refine ⟨fun _ => estimate,√59*C,by positivity,?_⟩
    filter_upwards [h,b] with n p a
    intro x e u v w z hu hv hw hz
    apply (upper _ p.2 x e u v w z hu hv hw hz).trans
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 59),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans a) (sqrt_nonneg _)

#print axioms rate
#print axioms lower
#print axioms upper
end
end NativeHopfEchoMinimax
