import NativeHopfDirected
namespace NativeHopfSkew
open NativeHopfEchoMinimax NativeHopfDirected NativeHopfEcho Real Filter NativeWords
noncomputable section

def proj (θ : ℝ) (z : ℂ) := cos θ*z.re + sin θ*z.im
def fits (θ ε x : ℝ) (a : ℂ) :=
  |a.re-(phase x).re| ≤ ε ∧ |a.im-proj θ (phase x)| ≤ ε
def accurate (D : ℂ → ℂ → ℝ) (θ ε R : ℝ) :=
  ∀ x e : ℝ, ∀ a b : ℂ, fits θ ε (x+e) a → fits θ ε (x+2*e) b →
    |D a b - chord x| ≤ R

def lift (θ : ℝ) (a : ℂ) : ℂ := ⟨a.re,(a.im-cos θ*a.re)/sin θ⟩

theorem recover (θ ε x : ℝ) (a : ℂ) (h : fits θ ε x a) (s : 0 < |sin θ|) :
    ‖lift θ a-phase x‖ ≤ 3*(ε/|sin θ|) := by
  obtain ⟨u,v⟩ := h
  have p := (abs_nonneg _).trans u
  have g : ε ≤ ε/|sin θ| := (le_div_iff₀ s).mpr
    (by simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one θ) p)
  have m : |(lift θ a-phase x).im| ≤ 2*(ε/|sin θ|) := by
    have t : sin θ ≠ 0 := abs_pos.mp s
    have eq : (lift θ a-phase x).im =
        ((a.im-proj θ (phase x))-cos θ*(a.re-(phase x).re))/sin θ := by
      simp only [lift,Complex.sub_im,proj]
      field_simp
      ring
    rw [eq,abs_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ s.le
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul (abs_cos_le_one θ) u (abs_nonneg _) zero_le_one]
  have r : |(lift θ a-phase x).re| ≤ ε/|sin θ| := u.trans g
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  linarith

theorem upper (θ ε : ℝ) (s : 0 < |sin θ|) (h : 3*(ε/|sin θ|) ≤ 1) :
    accurate (fun a b => NativeHopfDirected.estimate (lift θ a) (lift θ b))
      θ ε (4*(3*(ε/|sin θ|))/√2) := by
  intro x e a b u v
  exact NativeHopfDirected.upper _ h _ _ _ _ (recover _ _ _ _ u s) (recover _ _ _ _ v s)

theorem lower (D : ℂ → ℂ → ℝ) (θ ε R r : ℝ) (p : 0 ≤ r) (h : r ≤ 1)
    (b : |sin θ| * r ≤ ε) (a : accurate D θ ε R) : √2*r ≤ 2*R := by
  let t := 64*arcsin r/π
  let y : ℂ := ⟨(phase t).re,proj θ (phase t)⟩
  let z : ℂ := ⟨(phase (2*t)).re,cos θ*(phase (2*t)).re⟩
  have ep := (mul_nonneg (abs_nonneg _) p).trans b
  have Y : fits θ ε t y := by simpa [fits,y] using ep
  have eq : π*(2*t)/128 = arcsin r := by unfold t; field_simp; ring
  have g : (phase (2*t)).im = r := by
    simp only [phase,eq,sin_arcsin (by linarith : -1 ≤ r) h]
  have k : |sin θ*r| ≤ ε := by rwa [abs_mul,abs_of_nonneg p]
  have Z : fits θ ε (2*t) z := by
    refine ⟨by simpa [z] using ep,?_⟩
    simp only [proj,z,g,sub_add_cancel_left,abs_neg]
    exact k
  have W : fits θ ε (-(2*t)) z := by
    have j : (phase (-(2*t))).re = (phase (2*t)).re := by simp [phase,mul_neg,neg_div]
    have l : (phase (-(2*t))).im = -r := by
      simp [phase,mul_neg,neg_div,eq,sin_arcsin (by linarith : -1 ≤ r) h]
    refine ⟨by simpa [z,j] using ep,?_⟩
    simp only [proj,z,j,l,mul_neg,sub_add_cancel_left,neg_neg]
    exact k
  have c : chord (4*t) = √2*r := by
    have d : 1-echo (4*t) 0 0 = 2*r^2 := by
      simp only [echo,zero_mul,add_zero]
      rw [show π*(4*t)/128 = 2*(π*(2*t)/128) by ring,cos_two_mul']
      change sin (π*(2*t)/128) = r at g
      nlinarith [sin_sq_add_cos_sq (π*(2*t)/128)]
    rw [chord,d,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_sq p]
  have u := a 0 t y z (by simpa using Y) (by simpa using Z)
  have v := a (4*t) (-3*t) y z (by rw [show 4*t+-3*t = t by ring]; exact Y)
    (by rw [show 4*t+2*(-3*t) = -(2*t) by ring]; exact W)
  simp [chord,echo] at u
  rw [c] at v
  linarith [abs_le.mp u,abs_le.mp v]

theorem saturated (θ ε R : ℝ) (h : |sin θ| ≤ ε) :
    (∃ D, accurate D θ ε R) ↔ √2/2 ≤ R := by
  constructor
  · rintro ⟨D,a⟩
    have t := lower D θ ε R 1 zero_le_one le_rfl (by simpa using h) a
    linarith
  · intro b
    refine ⟨fun _ _ => √2/2,?_⟩
    intro x e a c _ _
    have p : 0 ≤ chord x := sqrt_nonneg _
    have q : chord x ≤ √2 := by
      apply sqrt_le_sqrt
      linarith [show -1 ≤ echo x 0 0 from neg_one_le_cos _]
    apply abs_le.mpr
    constructor <;> linarith

#print axioms saturated
#print axioms lower
#print axioms upper
end
end NativeHopfSkew
