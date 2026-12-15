import NativeSlotSingleWindow
namespace NativeSlotFiniteTail
open Real Filter NativeSlotPrimeArc NativeSlotPrimeSeries NativeSlotCycle
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open scoped Topology
noncomputable section

theorem pair (k : ℕ) (x h : ℝ) (a : 0 < x) (b : 0 < h) :
    |mode x k - mode (x+h) k| ≤ (x+h)*h := by
  let r := (actualZero k).im
  let f := fun t : ℝ => cos (t*r)
  have d (t : ℝ) : HasDerivAt f (-sin (t*r)*r) t := by
    simpa [f] using ((hasDerivAt_id' t).mul_const r).cos
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f (fun t => -sin (t*r)*r)
    (show x < x+h by linarith) (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
  rw [add_sub_cancel_left,eq_div_iff b.ne'] at e
  have p : 0 < u := a.trans hu.1
  have q : |sin (u*r)| ≤ u*|r| := by
    simpa only [abs_mul,abs_of_pos p] using (abs_sin_le_abs (x := u*r))
  change |f x / (r^2+1/4) - f (x+h) / (r^2+1/4)| ≤ _
  rw [← sub_div,abs_div,abs_sub_comm,← e,abs_mul,abs_mul,abs_neg,abs_of_pos b,
      abs_of_pos (show 0 < r^2+1/4 by positivity),div_le_iff₀ (by positivity)]
  calc
    _ ≤ u*|r| * |r| * h := by gcongr
    _ = u*h*r^2 := by rw [mul_assoc u,← sq,sq_abs]; ring
    _ ≤ (x+h)*h*(r^2+1/4) := by gcongr <;> linarith [hu.2]

theorem one (k : ℕ) (y h : ℝ) (a : 0 < y) (b : 0 < h) :
    |response y h k / h| ≤ (y+17*h)/2 := by
  have p (i : ℝ) (l : 0 ≤ i) (r : i ≤ 16) :
      -(y+17*h)*h ≤ mode (y+i*h) k - mode (y+(i+1)*h) k ∧
      mode (y+i*h) k - mode (y+(i+1)*h) k ≤ (y+17*h)*h := by
    have g := pair k (y+i*h) h (by positivity) b
    rw [show y+i*h+h=y+(i+1)*h by ring] at g
    have m : y+(i+1)*h ≤ y+17*h := by nlinarith
    rw [neg_mul]
    exact abs_le.mp (g.trans (mul_le_mul_of_nonneg_right m b.le))
  obtain ⟨l0,r0⟩ := p 0 (by norm_num) (by norm_num)
  obtain ⟨l1,r1⟩ := p 2 (by norm_num) (by norm_num)
  obtain ⟨l2,r2⟩ := p 4 (by norm_num) (by norm_num)
  obtain ⟨l3,r3⟩ := p 6 (by norm_num) (by norm_num)
  obtain ⟨l4,r4⟩ := p 8 (by norm_num) (by norm_num)
  obtain ⟨l5,r5⟩ := p 10 (by norm_num) (by norm_num)
  obtain ⟨l6,r6⟩ := p 12 (by norm_num) (by norm_num)
  obtain ⟨l7,r7⟩ := p 14 (by norm_num) (by norm_num)
  obtain ⟨l8,r8⟩ := p 16 (by norm_num) (by norm_num)
  rw [abs_div,abs_of_pos b,div_le_iff₀ b,abs_le]
  norm_num [response,alt,Fin.sum_univ_succ] at *
  constructor <;> linarith

theorem finiteBound (S : Finset ℕ) (y h : ℝ) (a : 0 < y) (b : 0 < h) :
    |(∑ k ∈ S, response y h k) / h| ≤ S.card * (y+17*h) / 2 := by
  rw [Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := S) (fun k _ => one k y h a b)).trans
  simp [mul_div_assoc]

theorem escape (rh : RiemannHypothesis) (y h : ℕ → ℝ) (S : ℕ → Finset ℕ)
    (a : ∀ n, 0 < y n) (b : ∀ n, 0 < h n)
    (u : Tendsto y atTop (𝓝 0)) (v : Tendsto h atTop (𝓝 0))
    (small : Tendsto (fun n => (S n).card * (y n + 17*h n)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ k ∈ S n, response (y n) (h n) k) / h n) atTop (𝓝 0) ∧
    Tendsto (fun n => ((∑' k, response (y n) (h n) k) -
      ∑ k ∈ S n, response (y n) (h n) k) / h n) atTop atTop := by
  have g : Tendsto (fun n => (∑ k ∈ S n, response (y n) (h n) k) / h n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have e := small.div_const 2
    rw [zero_div] at e
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq,sub_zero]; exact finiteBound _ _ _ (a n) (b n)) e
  refine ⟨g,?_⟩
  simp_rw [sub_div]
  exact (NativeSlotSingleWindow.scales rh y h a b u v).2.atTop_add g.neg

#print axioms one
#print axioms finiteBound
#print axioms escape
end
end NativeSlotFiniteTail
