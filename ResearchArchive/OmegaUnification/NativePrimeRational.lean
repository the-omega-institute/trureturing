import NativeRationalS

namespace NativeWords.PlaneFiber
open Filter Finset
open scoped Topology
noncomputable section

def countQ (S : Finset ℕ) (n : ℕ) : ℚ :=
  128 * ∑ i ∈ range n, if 0 ≤ drive (primeInput S) (bitState (primeInput S)) (i+1)
    then (1 : ℚ) else -1

def meanQ (S : Finset ℕ) (n : ℕ) : ℚ :=
  let h := Nat.sqrt (blockBase n)
  (∑ i ∈ range h, ∑ j ∈ range h, countQ S (n+i-j)) / (h:ℚ)^2

theorem mean_exact (S : Finset ℕ) (n : ℕ) : (meanQ S n : ℝ) = observed S blockBase n := by
  simp [meanQ,observed,symmetricMean,countQ,primeReading,bitSign,apply_ite]

def rawQ (S : Finset ℕ) (n : ℕ) := meanQ S n - 2*meanQ S (2*n) + meanQ S (4*n)
def reduceQ (x : ℚ) := |x - 256*(⌊x/256+1/2⌋ : ℤ)|
def residueQ (S : Finset ℕ) (n : ℕ) := reduceQ (rawQ S n)

theorem reduce_exact (x : ℚ) : (reduceQ x : ℝ) = circular x := by
  let m := ⌊x/256+1/2⌋
  have hs : |x-256*(m:ℚ)| ≤ 128 := by
    unfold m
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x/256+1/2),Int.lt_floor_add_one (x/256+1/2)]
  have hr : |(x:ℝ)-256*(m:ℝ)| ≤ 128 := by exact_mod_cast hs
  have he := circular_shift ((x:ℝ)-256*(m:ℝ)) m
  rw [sub_add_cancel,circular_small _ hr] at he
  rw [he]
  simp [reduceQ,m]

theorem residue_exact (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) :
    (residueQ S n : ℝ) = residual S k n := by
  rw [residueQ,reduce_exact,residual,three_shift]
  simp [rawQ,threeScale,mean_exact]

def adapted (x : ℚ) : ℚ := x*(2+x)/(2+2*x)

theorem adapted_bounds (x : ℚ) (h : 0 ≤ x) :
    x/2 ≤ adapted x ∧ adapted x ≤ x := by
  unfold adapted
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem adapted_lift (b : Bool) (x : ℚ) (h : 0 ≤ x) :
    ∃ q : Quaternion ℚ, Quaternion.normSq (embedQ q) = 1 ∧
      planeHopf (embedQ q) = (sU b (adapted x),sW b (adapted x)) := by
  let a := x/(2+x)
  have hp : 0 ≤ a := by unfold a; positivity
  have hu : a < 1 := by unfold a; rw [div_lt_iff₀ (by positivity)]; linarith
  have ha : a^2 < 1 := by nlinarith
  have he : adapted x = 2*a/(1-a^2) := by
    rw [eq_div_iff (by linarith : 1-a^2 ≠ 0)]
    unfold adapted a
    field_simp
    ring
  rw [he]
  exact pythagorean b a ha.ne

theorem deficit_compare (x y : ℝ) (hx : 0 ≤ x) (hs : x ≤ 1)
    (hy : x/2 ≤ y) (hl : y ≤ x) :
    let D := fun z : ℝ => 16*z^4/(1+z^2)^2
    D x ≤ 64*D y ∧ D y ≤ 4*D x := by
  have bound (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) :
      4*z^4 ≤ 16*z^4/(1+z^2)^2 ∧ 16*z^4/(1+z^2)^2 ≤ 16*z^4 := by
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have ht : (1+z^2)^2 ≤ 2^2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*z^4 by positivity)]
    · exact div_le_self (by positivity) (by nlinarith [sq_nonneg (z^2)])
  have hp : 0 ≤ y := by linarith
  have bx := bound x hx hs
  have by' := bound y hp (hl.trans hs)
  dsimp only
  constructor <;> linarith [pow_le_pow_left₀ hp hl 4,
    pow_le_pow_left₀ (show 0 ≤ x/2 by positivity) hy 4]

theorem rational_path (S : Finset ℕ) (b : ℕ → Bool) :
    ∃ q : ℕ → Quaternion ℚ, ∀ n, Quaternion.normSq (embedQ (q n)) = 1 ∧
      planeHopf (embedQ (q n)) =
        (sU (b n) (adapted (residueQ S n)),sW (b n) (adapted (residueQ S n))) := by
  exact Classical.axiomOfChoice fun n => adapted_lift (b n) (residueQ S n) (abs_nonneg _)

theorem rational_iff_rh (S : Finset ℕ) (b : ℕ → Bool) (q : ℕ → Quaternion ℚ)
    (h : ∀ n, Quaternion.normSq (embedQ (q n)) = 1 ∧
      planeHopf (embedQ (q n)) =
        (sU (b n) (adapted (residueQ S n)),sW (b n) (adapted (residueQ S n)))) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      16-cliffEnergy (embedQ (q n)) ≤ C*windowRate n^4) ↔ RiemannHypothesis := by
  rw [← s_iff_rh S 0 b]
  let A := fun n => 16-cliffEnergy (embedQ (q n))
  let B := fun n => 16-cliffEnergy (sLift (b n) (residual S 0 n))
  have hc : ∀ᶠ n in atTop, B n ≤ 64*A n ∧ A n ≤ 4*B n := by
    filter_upwards [(residual_zero S 0).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
    have hu := (plane_first _ (h n).1).symm.trans (congrArg Prod.fst (h n).2)
    have hl := s_lift (b n) (residual S 0 n)
    unfold A B
    rw [(s_deficit _ _ _ hl.1 hl.2).2,
      (s_deficit _ (b n) (adapted (residueQ S n)) (h n).1 hu).2]
    apply deficit_compare (residual S 0 n) (adapted (residueQ S n))
      (le_ciInf fun _ => abs_nonneg _) hn.le
    · rw [← residue_exact]
      exact_mod_cast (adapted_bounds (residueQ S n) (abs_nonneg _)).1
    · rw [← residue_exact]
      exact_mod_cast (adapted_bounds (residueQ S n) (abs_nonneg _)).2
  constructor
  · rintro ⟨C,hC,hb⟩
    refine ⟨64*C,by positivity,?_⟩
    filter_upwards [hb,hc] with n hn he
    rw [mul_assoc]
    exact he.1.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
  · rintro ⟨C,hC,hb⟩
    refine ⟨4*C,by positivity,?_⟩
    filter_upwards [hb,hc] with n hn he
    rw [mul_assoc]
    exact he.2.trans (mul_le_mul_of_nonneg_left hn (by norm_num))

#print axioms rational_iff_rh
#print axioms rational_path
#print axioms adapted_lift
#print axioms residue_exact
end
end NativeWords.PlaneFiber
