import NativePrimeMoment
namespace NativePrimeBlocks
open NativePrimeSparse NativePrimeMoment NativeWords Real Filter
open scoped Topology
noncomputable section

def narrow (A : ℕ → Kernel) (K : ℝ) :=
  ∀ᶠ n in atTop, ∀ j ∈ (A n).support, |(j:ℝ)-n| ≤ K*log n^2

theorem small (K : ℝ) : ∀ᶠ n : ℕ in atTop, K*log n^2 ≤ (n:ℝ)/8 := by
  have hw : Tendsto windowRate atTop (𝓝 0) := by
    have t := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
    unfold windowRate
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_two] using
      t.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have u := hw.const_mul K
  rw [mul_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    eventually_ge_atTop 1] with n h p
  change K*(log n^2/(n:ℝ)) < _ at h
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at h
  linarith

theorem radius (T : Kernel) (n : ℕ) (K : ℝ)
    (s : K*log n^2 ≤ (n:ℝ)/2)
    (h : ∀ j ∈ T.support, |(j:ℝ)-n| ≤ K*log n^2) : localMean T n K := by
  constructor
  · intro j t
    obtain ⟨a,b⟩ := abs_le.mp (h j t)
    constructor
    · exact_mod_cast (show (n:ℝ) ≤ 2*j by linarith)
    · exact_mod_cast (show (j:ℝ) ≤ 2*n by linarith)
  · have b := compare T (fun j => |(j:ℝ)-n|) (fun _ => K*log n^2) h
    simpa only [avg,← Finset.sum_mul,T.mass,one_mul] using b

theorem nearby (n m : ℕ) (p : 2 ≤ n) (l : n ≤ 2*m) (u : m ≤ 2*n) :
    log m^2 ≤ 4*log n^2 := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast p
  have b : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have t := log_le_log (by linarith : (0:ℝ)<m)
    (show (m:ℝ) ≤ (n:ℝ)^2 by nlinarith [show (m:ℝ) ≤ 2*n by exact_mod_cast u])
  rw [log_pow] at t
  norm_num at t
  linarith [pow_le_pow_left₀ (log_nonneg b) t 2]

theorem singleRH (A : ℕ → Kernel) (K : ℝ) (k : 0 ≤ K) (h : narrow A K) :
    controlled (fun n => avg (A n) squareError) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,c⟩
    obtain ⟨N,t⟩ := eventually_atTop.mp (h.and c)
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    apply (dyadic_criterion ∅ (fun _ => 0)).mpr
    apply window_rate_of_square
    let B := 8*K+1
    refine ⟨8*C+4*B,by unfold B; positivity,?_⟩
    filter_upwards [small B,eventually_ge_atTop (2*N+2),
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop 1)] with n u p q
    change 1 ≤ log n at q
    have z : 1 ≤ log n^2 := by nlinarith
    let d := ⌈4*K*log n^2⌉₊
    have dl : 4*K*log n^2 ≤ (d:ℝ) := Nat.le_ceil _
    have du : (d:ℝ) < 4*K*log n^2+1 := Nat.ceil_lt_add_one (by positivity)
    have dn : 2*d ≤ n := by
      unfold B at u
      exact_mod_cast (show 2*(d:ℝ) ≤ n by linarith [mul_nonneg k (sq_nonneg (log n))])
    let l := n-d
    let r := n+d
    have L : (l:ℝ) = n-(d:ℝ) := Nat.cast_sub (by omega)
    have R : (r:ℝ) = n+(d:ℝ) := Nat.cast_add _ _
    have aux (m : ℕ) (a : n ≤ 2*m) (b : m ≤ 2*n) (j : ℕ) (v : j ∈ (A m).support) :
        |(j:ℝ)-m| ≤ 4*K*log n^2 := by
      apply ((t m (by omega)).1 j v).trans
      linarith [mul_le_mul_of_nonneg_left (nearby n m (by omega) a b) k]
    have left (j : ℕ) (v : j ∈ (A l).support) :
        |(j:ℝ)-n| ≤ B*log n^2 ∧ j ≤ n := by
      have w := abs_le.mp (aux l (by omega) (by omega) j v)
      unfold B
      refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
      exact_mod_cast (show (j:ℝ) ≤ n by linarith)
    have right (j : ℕ) (v : j ∈ (A r).support) :
        |(j:ℝ)-n| ≤ B*log n^2 ∧ n ≤ j := by
      have w := abs_le.mp (aux r (by omega) (by omega) j v)
      unfold B
      refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
      exact_mod_cast (show (n:ℝ) ≤ j by linarith)
    have s : B*log n^2 ≤ (n:ℝ)/2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨x,y⟩ := NativePrimeMoment.squeeze n (by omega) B (A l) (A r)
      (radius _ _ _ s (fun j v => (left j v).1)) (radius _ _ _ s (fun j v => (right j v).1))
      (fun j v => (left j v).2) (fun j v => (right j v).2)
    have est (m : ℕ) (a : n ≤ 2*m) (b : m ≤ 2*n) :=
      ((t m (by omega)).2).trans (mul_le_mul_of_nonneg_left (comparable n m (by omega) a b) hC)
    apply abs_le.mpr
    constructor
    · linarith [(abs_le.mp (est l (by omega) (by omega))).1]
    · linarith [(abs_le.mp (est r (by omega) (by omega))).2]
  · intro rh
    obtain ⟨C,hC,c⟩ := square_rate rh
    obtain ⟨N,g⟩ := eventually_atTop.mp c
    refine ⟨8*C,by positivity,?_⟩
    filter_upwards [h,small K,eventually_ge_atTop (2*N+2)] with n v s p
    have z (j : ℕ) (t : j ∈ (A n).support) : |squareError j| ≤ 8*C*windowRate n := by
      obtain ⟨l,r⟩ := (radius _ _ _ (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        K*log n^2 ≤ (n:ℝ)/2) v).1 j t
      have w := (g j (by omega)).trans (mul_le_mul_of_nonneg_left
        (comparable n j (by omega) l r) hC)
      linarith
    have x := compare (A n) (fun _ => -(8*C*windowRate n)) squareError
      (fun j t => (abs_le.mp (z j t)).1)
    have y := compare (A n) squareError (fun _ => 8*C*windowRate n)
      (fun j t => (abs_le.mp (z j t)).2)
    apply abs_le.mpr
    simpa only [avg,← Finset.sum_mul,Kernel.mass,one_mul] using And.intro x y

#print axioms singleRH
#print axioms small
end
end NativePrimeBlocks
