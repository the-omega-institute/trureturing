import NativePrimeLimit
import NativeFeedback

namespace NativeWords
open Filter Real
open scoped Topology
noncomputable section

def residual (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) :=
  circular (threeScale (fun j => observed S blockBase j + 256*(k j:ℝ)) n)

theorem residual_zero (S : Finset ℕ) (k : ℕ → ℤ) :
    Tendsto (residual S k) atTop (𝓝 0) := by
  have ha : Tendsto (primeAverage S blockBase (primeCenter S)) atTop (𝓝 0) := by
    apply mean_zero _ _ (square_converges S)
    filter_upwards [block_valid] with n hn
    exact ⟨Nat.sqrt_pos.mpr hn.1, (Nat.sqrt_le' _).trans hn.2.1⟩
  have hg := (transfer_gap _ _ (gap_bound S blockBase (primeCenter S) block_valid)).2
  have hu : Tendsto (centered (observed S blockBase) (primeCenter S)) atTop (𝓝 0) := by
    simpa using hg.add ha
  have ht := (raw_rate _ _ hu).1.abs
  rw [abs_zero] at ht
  apply ht.congr'
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 128 by norm_num))] with n hn
  rw [residual, three_shift, circular_small _ hn.le]

def transverse (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) : ℝ :=
  √(1+(1/(n:ℝ))^2) * tan (π * residual S k n / 128)

def rotatedBudget (S : Finset ℕ) (k : ℕ → ℤ) (θ : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ambiguity (1/(n:ℝ)) (transverse S k n * cos (θ n))
      (transverse S k n * sin (θ n)) (C * windowRate n)

theorem rotated_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) (θ : ℕ → ℝ) :
    rotatedBudget S k θ ↔ RiemannHypothesis := by
  have hr := logarithmic_rate (residual S k)
    (fun n => transverse S k n * cos (θ n)) (fun n => transverse S k n * sin (θ n))
    (residual_zero S k) (by
      apply Eventually.of_forall
      intro n
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one,
        transverse, mul_pow, Real.sq_sqrt (by positivity)])
  refine hr.symm.trans (Iff.trans ?_ (readout_iff_rh S k))
  have hp (n : ℕ) : 0 ≤ residual S k n := by
    unfold residual circular
    exact le_ciInf fun m => abs_nonneg _
  simp only [abs_of_nonneg (hp _)]
  rfl

theorem uniform_rotated_iff_rh (S : Finset ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ → ℤ) (θ : ℝ),
      ambiguity (1/(n:ℝ)) (transverse S k n * cos θ)
        (transverse S k n * sin θ) (C * windowRate n)) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,h⟩
    apply (rotated_iff_rh S 0 0).mp
    exact ⟨C,hC,h.mono fun _ hn => hn 0 0⟩
  intro rh
  have small : ∀ᶠ n in atTop, |residual S 0 n| < 64 :=
    (residual_zero S 0).abs.eventually (gt_mem_nhds (by norm_num))
  have hp : ∀ n, 0 ≤ residual S 0 n :=
    fun _ => le_ciInf fun _ => abs_nonneg _
  have hr := (phase_rate (residual S 0) windowRate small
    (Eventually.of_forall fun n => by unfold windowRate; positivity)).mp
    (by simp only [abs_of_nonneg (hp _)]; exact rh_implies_readout rh S 0)
  obtain ⟨C,hC,h⟩ := hr
  refine ⟨C,hC,?_⟩
  filter_upwards [small,h] with n hs hn
  intro k θ
  have he : residual S k n = residual S 0 n := by simp only [residual, three_shift]
  apply sufficient_budget _ _ _ _ (by positivity) (by unfold windowRate; positivity)
  apply le_trans _ hn
  apply le_of_eq
  apply encoded_radius _ _ _ _ (phase_bounds _ hs).1
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one,
    transverse, he, mul_pow, Real.sq_sqrt (by positivity)]

theorem turn_budget (t y z u v b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hs : ‖vec t y z‖ ≤ 1/1024) (he : y^2 + z^2 = u^2 + v^2)
    (h : ambiguity t y z b) : ambiguity t u v (√2*b) := by
  have hr : radiusSq t u v = radiusSq t y z := by
    unfold radiusSq scaleFactor
    simp only [mul_pow, ← mul_add, add_assoc, he]
  apply sufficient_budget _ _ _ _ ht (by positivity)
  rw [hr, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact necessary_budget _ _ _ _ ht hb hs h

theorem adaptive_iff_rh (S : Finset ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ → ℤ) (θ : ℝ),
      ambiguity (1/(n:ℝ)) (transverse S k n * cos θ)
        (transverse S k n * sin θ) (C * windowRate n)) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,h⟩
    have choice : ∀ n : ℕ, ∃ θ : ℝ, (∃ (k : ℕ → ℤ) (φ : ℝ),
        ambiguity (1/(n:ℝ)) (transverse S k n * cos φ)
          (transverse S k n * sin φ) (C * windowRate n)) →
        ambiguity (1/(n:ℝ)) (transverse S 0 n * cos θ)
          (transverse S 0 n * sin θ) (C * windowRate n) := by
      intro n
      by_cases hn : ∃ (k : ℕ → ℤ) (φ : ℝ), ambiguity (1/(n:ℝ))
          (transverse S k n * cos φ) (transverse S k n * sin φ) (C * windowRate n)
      · obtain ⟨k,φ,hφ⟩ := hn
        have he : transverse S 0 n = transverse S k n := by
          simp only [transverse, residual, three_shift]
        exact ⟨φ,fun _ => he.symm ▸ hφ⟩
      · exact ⟨0,fun he => (hn he).elim⟩
    choose θ hθ using choice
    exact (rotated_iff_rh S 0 θ).mp ⟨C,hC,h.mono fun n hn => hθ n hn⟩
  · intro rh
    obtain ⟨C,hC,h⟩ := (uniform_rotated_iff_rh S).mpr rh
    exact ⟨C,hC,h.mono fun _ hn => ⟨0,0,hn 0 0⟩⟩

theorem eventual_turn (S : Finset ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (k l : ℕ → ℤ) (θ φ b : ℝ), 0 ≤ b →
      ambiguity (1/(n:ℝ)) (transverse S k n * cos θ) (transverse S k n * sin θ) b →
      ambiguity (1/(n:ℝ)) (transverse S l n * cos φ) (transverse S l n * sin φ) (√2*b) := by
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ha : Tendsto (fun n => π * residual S 0 n / 128) atTop (𝓝 0) := by
    simpa using ((residual_zero S 0).const_mul π).div_const (128:ℝ)
  have hu : Tendsto (transverse S 0) atTop (𝓝 0) := by
    have htan := ((continuousAt_tan (x := 0)).mpr (by simp)).tendsto.comp ha
    unfold transverse
    simpa [Function.comp_def] using (((ht.pow 2).const_add 1).sqrt.mul htan)
  have hlim := (ht.pow 2).add (hu.pow 2)
  filter_upwards [hlim.eventually (gt_mem_nhds
    (show (0:ℝ)^2 + 0^2 < (1/1024 : ℝ)^2 by norm_num))] with n hn
  intro k l θ φ b hb h
  have rad (j : ℕ → ℤ) (α : ℝ) :
      (transverse S j n * cos α)^2 + (transverse S j n * sin α)^2 =
      transverse S 0 n ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    simp only [transverse, residual, three_shift]
  apply turn_budget _ _ _ _ _ _ (by positivity) hb _ ((rad k θ).trans (rad l φ).symm) h
  have he := vec_sq (1/(n:ℝ)) (transverse S k n * cos θ) (transverse S k n * sin θ)
  rw [add_assoc, rad] at he
  nlinarith

#print axioms eventual_turn
#print axioms turn_budget
#print axioms adaptive_iff_rh
#print axioms uniform_rotated_iff_rh
#print axioms residual_zero
#print axioms rotated_iff_rh
end
end NativeWords
