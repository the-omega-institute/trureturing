import NativePrimeSignedOrder
namespace NativePrimeEnvelope
open NativePrimeSigned NativePrimeSignedOrder NativeHopfOrderPeak NativeHopfRigidity NativeHopfStability Real
noncomputable section

def combine (a b : ℝ) := max 0 (max a b) + min 0 (min a b)
def fuse (a b : ℝ × ℝ) := (combine a.1 b.1,combine a.2 b.2)

theorem cross (x y : ℝ) :
    rightRead (rotor x y) = (signed x*cos (2*y),signed y*cos (2*x)) ∧
    leftRead (rev x y) = (signed x*cos (2*y),signed y*cos (2*x)) := by
  rw [formula,formula]
  constructor <;> apply Prod.ext <;>
    simp [rightRead,leftRead,rotor,rev,H,X,Y,axis,two_mul,sin_add,cos_add] <;> ring

theorem clean (a y : ℝ) (hy : |y| ≤ 1/2) : combine a (a*cos (2*y)) = a := by
  have h : 0 ≤ cos (2*y) := cos_nonneg_of_mem_Icc (by
    obtain ⟨u,v⟩ := abs_le.mp hy
    constructor <;> linarith [pi_gt_three])
  unfold combine
  rcases le_total 0 a with e|e
  · have b := mul_le_of_le_one_right e (cos_le_one (2*y))
    rw [max_eq_left b,min_eq_right b,max_eq_right e,min_eq_left (mul_nonneg e h),add_zero]
  · have b : a ≤ a*cos (2*y) := by nlinarith [cos_le_one (2*y)]
    rw [max_eq_right b,min_eq_left b,max_eq_left (mul_nonpos_of_nonpos_of_nonneg e h),
      min_eq_right e,zero_add]

theorem exactRead (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (p : Quaternion ℝ) (hp : p = rotor x y ∨ p = rev x y) :
    fuse (leftRead p) (rightRead p) = (signed x,signed y) := by
  have c (a b : ℝ) : combine a b = combine b a := by
    unfold combine
    rw [max_comm a b,min_comm a b]
  rcases hp with rfl|rfl
  · have l : leftRead (rotor x y) = (signed x,signed y) := splitRead x y
    rw [l,(cross x y).1]
    exact Prod.ext (clean _ _ hy) (clean _ _ hx)
  · rw [(cross x y).2,reverseRead]
    exact Prod.ext ((c _ _).trans (clean _ _ hy)) ((c _ _).trans (clean _ _ hx))
theorem perturb {a b u v ε : ℝ} (ha : |a-u| ≤ ε) (hb : |b-v| ≤ ε) :
    |combine a b-combine u v| ≤ 2*ε := by
  obtain ⟨l,r⟩ := abs_le.mp ha
  obtain ⟨s,t⟩ := abs_le.mp hb
  unfold combine
  rw [abs_le]
  grind

theorem noisy (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (p : Quaternion ℝ) (hp : p = rotor x y ∨ p = rev x y)
    (a b : ℝ × ℝ) (ε : ℝ)
    (ha : dist a (leftRead p) ≤ ε) (hb : dist b (rightRead p) ≤ ε) :
    dist (fuse a b) (signed x,signed y) ≤ 2*ε := by
  rw [← exactRead x y hx hy p hp]
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff] at ha hb ⊢
  exact ⟨perturb ha.1 hb.1,perturb ha.2 hb.2⟩

open NativeWords NativeGainRH Filter

theorem noisyRH (p : ℕ → Quaternion ℝ) (a b : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (hp : ∀ n, p n = rotor (squareError n) (squareError n) ∨
      p n = rev (squareError n) (squareError n))
    (he : controlled ε)
    (ha : ∀ᶠ n in atTop, dist (a n) (leftRead (p n)) ≤ ε n)
    (hb : ∀ᶠ n in atTop, dist (b n) (rightRead (p n)) ≤ ε n) :
    controlled (fun n => (fuse (a n) (b n)).1) ↔ RiemannHypothesis := by
  obtain ⟨D,hD,d⟩ := he
  have t : ∀ᶠ n in atTop, |(fuse (a n) (b n)).1 - signed (squareError n)| ≤
      2*D*windowRate n := by
    filter_upwards [vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2)),
      ha,hb,d] with n h l r u
    have e := noisy _ _ (le_of_lt h) (le_of_lt h) _ (hp n) _ _ _ l r
    rw [Prod.dist_eq,max_le_iff] at e
    have v := e.1
    rw [Real.dist_eq] at v
    exact v.trans (by linarith [le_abs_self (ε n)])
  rw [← signedRH]
  constructor <;> rintro ⟨C,hC,c⟩ <;> refine ⟨C+2*D,by positivity,?_⟩ <;>
    filter_upwards [t,c] with n h k <;> rw [abs_le] at h k ⊢ <;>
    constructor <;> linarith

#print axioms noisyRH
#print axioms noisy
#print axioms exactRead
end
end NativePrimeEnvelope
