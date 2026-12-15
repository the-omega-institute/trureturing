import NativeHopfSkew
namespace NativeHopfSkewRate
open NativeHopfSkew NativeHopfCanonical NativeWords Real Filter
open NativeHopfEchoMinimax (chord)
noncomputable section

def reliable (D : ℕ → ℂ → ℂ → ℝ) (θ ε : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, accurate (D n) (θ n) (ε n) (C*windowRate n)

theorem criterion (θ ε : ℕ → ℝ) (he : ∀ᶠ n in atTop, 0 ≤ ε n) :
    (∃ D, reliable D θ ε) ↔ (∀ᶠ n in atTop, 0 < |sin (θ n)|) ∧
      controlled (fun n => ε n / |sin (θ n)|) := by
  constructor
  · rintro ⟨D,C,hC,b⟩
    have rate : controlled (fun n => C*windowRate n) := by
      refine ⟨C,hC,?_⟩
      filter_upwards with n
      rw [abs_of_nonneg (by unfold windowRate; positivity : 0 ≤ C*windowRate n)]
    have t := (NativeHopfUnique.vanishes _ rate).eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < √2/2))
    have gap : ∀ᶠ n in atTop, ε n < |sin (θ n)| := by
      filter_upwards [b,t] with n a k
      by_contra! g
      exact k.not_ge ((saturated _ _ _ g).mp ⟨D n,a⟩)
    have pos : ∀ᶠ n in atTop, 0 < |sin (θ n)| := by
      filter_upwards [gap,he] with n u v
      exact v.trans_lt u
    refine ⟨pos,2*C/√2,by positivity,?_⟩
    filter_upwards [gap,he,pos,b] with n u v p a
    have z := div_nonneg v p.le
    have l := lower _ _ _ _ _ z ((div_le_one p).mpr u.le)
      (by rw [mul_div_cancel₀ _ p.ne']) a
    rw [abs_of_nonneg z,div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<√2)).mpr
    linarith
  · rintro ⟨pos,r⟩
    have t := (NativeHopfUnique.vanishes _ r).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/3))
    obtain ⟨C,hC,b⟩ := r
    refine ⟨fun n a d => NativeHopfDirected.estimate (lift (θ n) a) (lift (θ n) d),
      12*C/√2,by positivity,?_⟩
    filter_upwards [pos,b,t] with n p k u
    intro x e a d ha hd
    apply (upper (θ n) (ε n) p (by linarith) x e a d ha hd).trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    linarith [(le_abs_self _).trans k]

theorem chordRH (S : Finset ℕ) :
    controlled (fun n => chord (remainder S n)) ↔ RiemannHypothesis := by
  rw [← speed S]
  have b := (limit S).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 128))
  have compare (x : ℝ) (hx : |x| < 128) :
      |x| ≤ 128*|chord x| ∧ |chord x| ≤ 2*(π/256)*|x| := by
    have d := NativeHopfFourEcho.deficit x 0
    rw [circular_small _ hx.le] at d
    have k : |chord x|^2 = 1-NativeHopfEcho.echo x 0 0 := by
      rw [sq_abs,chord,sq_sqrt (by linarith [d.1,sq_nonneg (|x|/128)])]
    constructor
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,k]
      linarith [d.1]
    · apply le_of_sq_le_sq _ (by positivity)
      rw [k]
      linarith [d.2,sq_nonneg (π/256*|x|)]
  constructor
  · rintro ⟨C,hC,c⟩
    refine ⟨128*C,by positivity,?_⟩
    filter_upwards [b,c] with n u v
    rw [mul_assoc]
    exact (compare _ u).1.trans (mul_le_mul_of_nonneg_left v (by norm_num))
  · rintro ⟨C,hC,c⟩
    refine ⟨2*(π/256)*C,by positivity,?_⟩
    filter_upwards [b,c] with n u v
    rw [mul_assoc (2*(π/256))]
    exact (compare _ u).2.trans (mul_le_mul_of_nonneg_left v (by positivity))

theorem transfer (S : Finset ℕ) (θ ε e : ℕ → ℝ) (D : ℕ → ℂ → ℂ → ℝ)
    (h : reliable D θ ε) (a b : ℕ → ℂ)
    (obs : ∀ᶠ n in atTop, fits (θ n) (ε n) (remainder S n+e n) (a n) ∧
      fits (θ n) (ε n) (remainder S n+2*e n) (b n)) :
    controlled (fun n => D n (a n) (b n)) ↔ RiemannHypothesis := by
  rw [← chordRH S]
  obtain ⟨C,hC,c⟩ := h
  constructor <;> rintro ⟨A,hA,t⟩ <;> refine ⟨A+C,add_nonneg hA hC,?_⟩ <;>
    filter_upwards [obs,c,t] with n u v w <;> rw [add_mul]
  · have k := v _ _ _ _ u.1 u.2
    rw [abs_sub_comm] at k
    linarith [abs_sub_abs_le_abs_sub (chord (remainder S n)) (D n (a n) (b n))]
  · have k := v _ _ _ _ u.1 u.2
    linarith [abs_sub_abs_le_abs_sub (D n (a n) (b n)) (chord (remainder S n))]

#print axioms chordRH
#print axioms transfer
#print axioms criterion
end
end NativeHopfSkewRate
