import NativePrimeMoment
namespace NativePrimeMix
open NativePrimeSparse NativePrimeMoment NativeWords Filter
noncomputable section

def mix (a x y : ℝ) := (1-a)*x+a*y

theorem inverse (a b x y r δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : 0 < δ) (g : δ ≤ 1-a-b) (hr : 0 ≤ r)
    (u : -r ≤ mix a x y) (v : mix b y x ≤ r) :
    -(2*r/δ) ≤ x ∧ y ≤ 2*r/δ := by
  unfold mix at u v
  have h : 0 < 1-a-b := by linarith
  have A := mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ 1-b)
  have B := mul_le_mul_of_nonneg_left v ha
  have C := mul_le_mul_of_nonneg_left u hb
  have D := mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ 1-a)
  have w : 2*r ≤ (1-a-b)*(2*r/δ) := by
    calc
      _ = δ*(2*r/δ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right g (by positivity)
  constructor
  · apply le_of_mul_le_mul_left _ h
    nlinarith [mul_nonneg (show 0 ≤ 1-a+b by linarith) hr]
  · apply le_of_mul_le_mul_left _ h
    nlinarith [mul_nonneg (show 0 ≤ 1-b+a by linarith) hr]

theorem obstruction (a b M : ℝ) (h : 1 ≤ a+b) :
    ∃ x y : ℝ, 0 ≤ mix a x y ∧ mix b y x ≤ 0 ∧ (x < -M ∨ M < y) := by
  let t := 2*(|M|+1)
  have p : 0 ≤ t := by unfold t; positivity
  refine ⟨-a*t,(1-a)*t,?_,?_,?_⟩
  · unfold mix; nlinarith
  · unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr h) p]
  · unfold t
    by_cases q : 1/2 ≤ a
    · left; nlinarith [le_abs_self M,mul_nonneg (sub_nonneg.mpr q) (abs_nonneg M)]
    · right; nlinarith [le_abs_self M,mul_nonneg (by linarith : 0 ≤ 1/2-a) (abs_nonneg M)]

theorem mixRH (P : ℕ → Prop) (A B : ℕ → Kernel) (K : ℝ) (k : 0 ≤ K)
    (grid : mesh P K)
    (h : ∀ᶠ n in atTop, P n → localMean (A n) n K ∧ localMean (B n) n K ∧
      (∀ j ∈ (A n).support, j ≤ n) ∧ (∀ j ∈ (B n).support, n ≤ j))
    (a b : ℕ → ℝ) (δ : ℝ) (p : 0 < δ)
    (gap : ∀ᶠ n in atTop, P n → 0 ≤ a n ∧ 0 ≤ b n ∧ δ ≤ 1-a n-b n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      -(C*windowRate n) ≤ mix (a n) (avg (A n) squareError) (avg (B n) squareError) ∧
      mix (b n) (avg (B n) squareError) (avg (A n) squareError) ≤ C*windowRate n)
    ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,c⟩
    apply (momentRH P A B K k grid h).mp
    refine ⟨2*C/δ,by positivity,?_⟩
    filter_upwards [gap,c] with n g w
    intro hn
    obtain ⟨ha,hb,d⟩ := g hn
    rw [div_mul_eq_mul_div,mul_assoc]
    exact inverse _ _ _ _ _ _ ha hb p d (by unfold windowRate; positivity) (w hn).1 (w hn).2
  · intro rh
    obtain ⟨C,hC,c⟩ := square_rate rh
    obtain ⟨N,g⟩ := eventually_atTop.mp c
    refine ⟨8*C,by positivity,?_⟩
    filter_upwards [h,gap,eventually_ge_atTop (2*N+2)] with n u t q
    intro hn
    obtain ⟨ha,hb,d⟩ := t hn
    have bound (T : Kernel) (v : localMean T n K) :
        |avg T squareError| ≤ 8*C*windowRate n := by
      have z (j : ℕ) (r : j ∈ T.support) : |squareError j| ≤ 8*C*windowRate n := by
        obtain ⟨l,m⟩ := v.1 j r
        have w := (g j (by omega)).trans (mul_le_mul_of_nonneg_left
          (comparable n j (by omega) l m) hC)
        linarith
      have x := compare T (fun _ => -(8*C*windowRate n)) squareError
        (fun j r => (abs_le.mp (z j r)).1)
      have y := compare T squareError (fun _ => 8*C*windowRate n)
        (fun j r => (abs_le.mp (z j r)).2)
      apply abs_le.mpr
      simpa only [avg,← Finset.sum_mul,Kernel.mass,one_mul] using And.intro x y
    obtain ⟨x,y⟩ := abs_le.mp (bound _ (u hn).1)
    obtain ⟨z,w⟩ := abs_le.mp (bound _ (u hn).2.1)
    unfold mix
    constructor
    · linarith [mul_le_mul_of_nonneg_left x (by linarith : 0 ≤ 1-a n),
        mul_le_mul_of_nonneg_left z ha]
    · linarith [mul_le_mul_of_nonneg_left w (by linarith : 0 ≤ 1-b n),
        mul_le_mul_of_nonneg_left y hb]

#print axioms mixRH
#print axioms inverse
#print axioms obstruction
end
end NativePrimeMix
