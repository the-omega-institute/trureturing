import D5.S3.Weil.ZeroData.CumulativeRiemannVonMangoldt
namespace NativeSlotCount
open Real Filter D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness
noncomputable section

def mainTerm (t : ℝ) := t/(2*π)*(log t - log (2*π) - 1)
def err (t : ℝ) := (Zeta23.Ncount 0 t : ℝ) - mainTerm t

theorem step : ∃ K U : ℝ, 0 ≤ K ∧ 1 < U ∧ ∀ t ≥ U,
    |err (2*t)| ≤ |err t| + K*((log (2*t))^2-(log t)^2) := by
  obtain ⟨c,u,h⟩ :=
    D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData.zetaRiemannVonMangoldt.main
  have l : 0 < log 2 := log_pos (by norm_num)
  refine ⟨|c|/log 2,max u 2,by positivity,by exact lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro t ht
  have p : 1 < t := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) ((le_max_right _ _).trans ht)
  have q := zero_lt_one.trans p
  have r := log_pos p
  have a := h t ((le_max_left _ _).trans ht)
  simp only [Zeta23.zetaZeroConfig_N] at a
  have e : err (2*t) = err t + ((Zeta23.Ncount t (2*t):ℝ) - t/(2*π)*Zeta23.ell1 t) := by
    unfold err mainTerm Zeta23.ell1 Zeta23.l
    rw [Zeta23.Ncount_add q.le (show t ≤ 2*t by linarith), Nat.cast_add,
      log_mul (by norm_num) q.ne',log_div q.ne' (by positivity)]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  apply add_le_add_right
  refine a.trans ((mul_le_mul_of_nonneg_right (le_abs_self c) r.le).trans ?_)
  rw [log_mul (by norm_num) q.ne']
  field_simp
  nlinarith [show 0 ≤ |c| * log 2 * (log 2 + log t) by positivity]

theorem cumulative : ∃ B K U : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 1 < U ∧
    ∀ t ≥ U, |err t| ≤ B + K*(log t)^2 := by
  obtain ⟨K,u,k,p,h⟩ := step
  obtain ⟨v,D,q,d,g⟩ := zeta_cumulative_count_coarse
  let U := max u v
  have w : 1 < U := p.trans_le (le_max_left _ _)
  have z := zero_lt_one.trans w
  let a := (log (2*π)+1)/(2*π)
  let B := (D+|a|)*(2*U)
  have base (t : ℝ) (l : U ≤ t) (r : t ≤ 2*U) : |err t| ≤ B + K*(log t)^2 := by
    have e : err t = ((Zeta23.Ncount 0 t:ℝ) - 1/(2*π)*t*log t) + a*t := by
      unfold err mainTerm a
      ring
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (z.trans_le l)]
    apply le_trans (add_le_add_left (g t ((le_max_right _ _).trans l)) _)
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ D+|a|)).trans
      (le_add_of_nonneg_right (by positivity))
  have aux (n : ℕ) : ∀ t ≥ U, t ≤ 2^n → |err t| ≤ B + K*(log t)^2 := by
    induction n with
    | zero =>
      intro t l r
      rw [pow_zero] at r
      exact base t l (by linarith)
    | succ n ih =>
      intro t l r
      by_cases e : t ≤ 2*U
      · exact base t l e
      rw [pow_succ] at r
      have s := ih (t/2) (by linarith) (by linarith)
      have y := h (t/2) ((le_max_left u v).trans (by change U ≤ t/2; linarith))
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at y
      linarith
  refine ⟨B,K,U,by unfold B; positivity,k,w,?_⟩
  intro t l
  obtain ⟨n,r⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ)<2)
  exact aux n t l r.le

theorem interval : ∃ B K U : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 1 < U ∧
    ∀ x y : ℝ, U ≤ x → x ≤ y →
    |(Zeta23.Ncount x y : ℝ) - (mainTerm y - mainTerm x)| ≤ B + K*(log y)^2 := by
  obtain ⟨B,K,U,b,k,u,h⟩ := cumulative
  refine ⟨2*B,2*K,U,by positivity,by positivity,u,?_⟩
  intro x y l r
  have p := u.trans_le l
  have q := zero_lt_one.trans p
  have e : (Zeta23.Ncount x y : ℝ) - (mainTerm y - mainTerm x) = err y - err x := by
    unfold err
    rw [Zeta23.Ncount_add q.le r,Nat.cast_add]
    ring
  rw [e]
  have v := pow_le_pow_left₀ (log_pos p).le (log_le_log q r) 2
  exact (abs_sub _ _).trans (by linarith [h x l,h y (l.trans r),mul_le_mul_of_nonneg_left v k])

#print axioms interval
#print axioms cumulative
#print axioms step
end
end NativeSlotCount
