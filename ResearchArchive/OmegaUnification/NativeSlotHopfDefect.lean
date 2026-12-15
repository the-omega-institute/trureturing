import NativeSlotHorizontal
namespace NativeSlotHopfDefect
open NativeSlotLocalGap NativeSlotHorizontal NativeSlotHopfLoop NativeSlotPath NativeSlotHolonomy
noncomputable section

def link (y x : H) : ℂ := ⟨dot y x,dot (J y) x⟩
def amp (x : ℕ → H) (n : ℕ) := ∏ k ∈ Finset.range n, link (x (k+1)) (x k)

theorem chainFormula (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1)
    (n : ℕ) (v : H) :
    chain (hopf ∘ x) n v = span2 (x n) (amp x n * link (x 0) v).re
      (amp x n * link (x 0) v).im := by
  induction n with
  | zero => simp [chain,amp,link,project _ _ (h 0)]
  | succ n ih =>
    simp only [chain,Function.comp_apply,ih,project _ _ (h _)]
    rw [show amp x (n+1) = link (x (n+1)) (x n)*amp x n by
      unfold amp; rw [Finset.prod_range_succ,mul_comm],mul_assoc]
    congr 1 <;> simp only [Complex.mul_re,Complex.mul_im,link,span2,J,dot] <;> ring

theorem traceFormula (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    decode (hopf ∘ x) n = (amp x n * link (x 0) (x n)).re := by
  simp only [decode,chainFormula x h n,span2,Complex.mul_re,Complex.mul_im,link,J,dot]
  ring

theorem contract (x y : H) (p : dot x x = 1) (q : dot y y = 1) :
    ‖link x y‖ ≤ 1 := by
  have e : ‖link x y‖^2 +
      (x.c*y.a+x.d*y.b-x.a*y.c-x.b*y.d)^2 +
      (x.d*y.a-x.c*y.b+x.b*y.c-x.a*y.d)^2 = dot x x * dot y y := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [link,J,dot]
    ring
  rw [p,q] at e
  nlinarith [sq_nonneg (x.c*y.a+x.d*y.b-x.a*y.c-x.b*y.d),
    sq_nonneg (x.d*y.a-x.c*y.b+x.b*y.c-x.a*y.d)]

theorem lossLink (x y : H) :
    ‖link x y - (dot x y : ℂ)‖ = |dot (J x) y| := by
  have f : link x y - (dot x y : ℂ) = (dot (J x) y : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [link]
  rw [f,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]


def defect (x : ℕ → H) (n : ℕ) := ∑ k ∈ Finset.range n, |dot (J (x (k+1))) (x k)|

theorem accumulated (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    ‖amp x n - (gain x n : ℂ)‖ ≤ defect x n := by
  induction n with
  | zero => simp [amp,gain,defect]
  | succ n ih =>
    have g := (NativeSlotRayLoss.bounds x h n).2.1
    let a := link (x (n+1)) (x n)
    let b : ℂ := dot (x (n+1)) (x n)
    rw [show amp x (n+1) = amp x n * a by unfold amp; rw [Finset.prod_range_succ],
      show (gain x (n+1) : ℂ) = (gain x n : ℂ)*b by
        unfold gain; rw [Finset.prod_range_succ,Complex.ofReal_mul],
      show amp x n*a-(gain x n:ℂ)*b =
        (amp x n-(gain x n:ℂ))*a+(gain x n:ℂ)*(a-b) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    unfold defect
    rw [Finset.sum_range_succ]
    apply add_le_add
    · exact (mul_le_of_le_one_right (norm_nonneg _) (contract _ _ (h _) (h _))).trans ih
    exact (mul_le_of_le_one_left (norm_nonneg _) g).trans (lossLink _ _).le

theorem stability (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    |decode (hopf ∘ x) n - loopGain x n| ≤ defect x n := by
  rw [traceFormula x h n]
  have e : (amp x n * link (x 0) (x n)).re - loopGain x n =
      ((amp x n - (gain x n : ℂ))*link (x 0) (x n)).re := by
    simp [sub_mul,link,loopGain]
  rw [e]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (contract _ _ (h _) (h _))).trans
    (accumulated x h n)

#print axioms traceFormula
#print axioms stability
end
end NativeSlotHopfDefect
