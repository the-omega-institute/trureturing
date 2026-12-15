import NativeHopfFourEcho
namespace NativeHopfEchoNoise
open NativeHopfFourEcho NativeHopfEcho NativeHopfCanonical NativeWords Real Filter
noncomputable section

theorem triple (a b c u v w ε : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) (hw : |w| ≤ ε) (h : ε ≤ 1) :
    |(a+u)*(b+v)*(c+w)-a*b*c| ≤ 7*ε := by
  have B : |b+v| ≤ 2 := by linarith [abs_add_le b v]
  have C : |c+w| ≤ 2 := by linarith [abs_add_le c w]
  rw [show (a+u)*(b+v)*(c+w)-a*b*c =
    u*(b+v)*(c+w)+a*v*(c+w)+a*b*w by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul]
  have p := mul_le_mul (mul_le_mul hu B (abs_nonneg _) ((abs_nonneg _).trans hu)) C
    (abs_nonneg _) (by have := (abs_nonneg _).trans hu; positivity)
  have q := mul_le_mul (mul_le_mul ha hv (abs_nonneg _) zero_le_one) C
    (abs_nonneg _) (by have := (abs_nonneg _).trans hu; positivity)
  have r := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) zero_le_one) hw
    (abs_nonneg _) (by norm_num)
  linarith

def loss (x e u v w z : ℝ) := 1-poly (echo x e 1+u) (echo x e 2+v)
  (echo x e 3+w) (echo x e 4+z)

theorem perturb (x e u v w z ε : ℝ)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) (hw : |w| ≤ ε) (hz : |z| ≤ ε) (h : ε ≤ 1) :
    |loss x e u v w z - (1-echo x e 0)| ≤ 59*ε := by
  have b (m : ℝ) : |echo x e m| ≤ 1 := abs_cos_le_one _
  have p := abs_le.mp (triple _ _ _ _ _ _ _ (b 1) (b 2) (b 3) hu hv hw h)
  have q := abs_le.mp (triple _ _ _ _ _ _ _ (b 2) (b 2) (b 2) hv hv hv h)
  rw [← polynomial x e]
  unfold loss poly
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hv,abs_le.mp hz]

def uniform (S : Finset ℕ) (ε : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ e u v w z : ℝ,
    |u| ≤ ε n → |v| ≤ ε n → |w| ≤ ε n → |z| ≤ ε n →
    |loss (remainder S n) e u v w z| ≤ C*windowRate n^2

theorem threshold (S : Finset ℕ) (ε : ℕ → ℝ) (he : ∀ᶠ n in atTop, 0 ≤ ε n) :
    uniform S ε ↔ RiemannHypothesis ∧ controlled (fun n => √(ε n)) := by
  have small := (limit S).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 128))
  have wp (n : ℕ) : 0 ≤ windowRate n := by unfold windowRate; positivity
  rw [← speed S]
  constructor
  · rintro ⟨C,hC,H⟩
    have bound : ∀ᶠ n in atTop,
        (|remainder S n|/128)^2 + ε n ≤ C*windowRate n^2 := by
      filter_upwards [he,H,small] with n p b s
      have t := (abs_le.mp (b 0 0 0 0 (ε n) (by simpa using p) (by simpa using p)
        (by simpa using p) (by rw [abs_of_nonneg p]))).2
      have d := (deficit (remainder S n) 0).1
      rw [circular_small _ s.le,← polynomial _ _] at d
      unfold loss poly at t
      unfold poly at d
      linarith
    constructor
    · refine ⟨128*√C,by positivity,?_⟩
      filter_upwards [he,bound] with n p b
      have := wp n
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,sq_sqrt hC]
      linarith
    · refine ⟨√C,by positivity,?_⟩
      filter_upwards [he,bound] with n p b
      have := wp n
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,sq_sqrt p,mul_pow,sq_sqrt hC]
      linarith [sq_nonneg (|remainder S n|/128)]
  · rintro ⟨⟨A,hA,a⟩,r⟩
    have t := (NativeHopfUnique.vanishes _ r).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))
    obtain ⟨B,hB,b⟩ := r
    refine ⟨2*(π/256*A)^2+59*B^2,by positivity,?_⟩
    filter_upwards [he,small,t,a,b] with n p s l f g
    intro e u v w z hu hv hw hz
    have k := pow_le_pow_left₀ (sqrt_nonneg _) l.le 2
    rw [sq_sqrt p] at k
    have m := abs_le.mp (perturb (remainder S n) e u v w z _ hu hv hw hz
      (show ε n ≤ 1 by linarith))
    have d := deficit (remainder S n) e
    rw [circular_small _ s.le] at d
    have j := pow_le_pow_left₀ (abs_nonneg _) g 2
    rw [sq_abs,sq_sqrt p] at j
    have i := pow_le_pow_left₀ (abs_nonneg _) f 2
    have o := mul_le_mul_of_nonneg_left i (sq_nonneg (π/256))
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg (|remainder S n|/128),
      sq_nonneg (π/256*A*windowRate n)]

#print axioms perturb
#print axioms threshold
end
end NativeHopfEchoNoise
