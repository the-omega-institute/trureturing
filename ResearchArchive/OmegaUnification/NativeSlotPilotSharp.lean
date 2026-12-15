import NativeSlotPilotGlobal
namespace NativeSlotPilotSharp
open Real Finset Filter NativeSlotOffset NativeSlotFirst NativeSlotSpeed NativeSlotPilot
open scoped Topology
noncomputable section

def hi (k : ℕ) := speed (θ k) + 2*cos (θ k)
def trial (t : ℝ) : V := fun i => data 0 i + t*21*hi i.val

theorem orth (a : ℝ) : ∑ k ∈ range 18, hi k * cos (a+θ k) = 0 := by
  have p (j : ℕ) (l : 2 ≤ j) (u : j ≤ 6) :
      ∑ k ∈ range 18, cos (j*θ k)*cos (a+θ k) = 0 := by
    have f (k : ℕ) : cos (j*θ k)*cos (a+θ k) =
        (sin (a+π/2+↑(j+1 : ℕ)*θ k)+sin (-a+π/2+↑(j-1 : ℕ)*θ k))/2 := by
      rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one,
        show a+π/2+(j+1:ℝ)*θ k = j*θ k+(a+θ k)+π/2 by ring,
        show -a+π/2+(j-1:ℝ)*θ k = j*θ k-(a+θ k)+π/2 by ring,
        sin_add_pi_div_two,sin_add_pi_div_two,cos_add (j*θ k) (a+θ k),cos_sub]
      ring
    simp_rw [f]
    rw [← sum_div,sum_add_distrib,cancel _ _ (by omega) (by omega),
      cancel _ _ (by omega) (by omega)]
    norm_num
  have e (k : ℕ) : hi k = 2*(cos (2*θ k)-cos (3*θ k)+cos (4*θ k)-cos (5*θ k))+cos (6*θ k) := by
    unfold hi speed
    ring
  have h2 := p 2 (by decide) (by decide)
  have h3 := p 3 (by decide) (by decide)
  have h4 := p 4 (by decide) (by decide)
  have h5 := p 5 (by decide) (by decide)
  have h6 := p 6 (by decide) (by decide)
  norm_num at h2 h3 h4 h5 h6
  simp only [e,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith

theorem centered (t : ℝ) : remove (trial t) = trial t := by
  have z : ∑ k ∈ range 18, hi k = 0 := by
    have h1 := vanish 0 1 (by decide) (by decide)
    have h2 := vanish 0 2 (by decide) (by decide)
    have h3 := vanish 0 3 (by decide) (by decide)
    have h4 := vanish 0 4 (by decide) (by decide)
    have h5 := vanish 0 5 (by decide) (by decide)
    have h6 := vanish 0 6 (by decide) (by decide)
    norm_num at h1 h2 h3 h4 h5 h6
    simp only [hi,speed,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← mul_sum]
    linarith
  have a : avg (trial t) = 0 := by
    have d := zeroMean 0
    unfold avg at d ⊢
    rw [← Fin.sum_univ_eq_sum_range hi 18] at z
    simp only [trial,sum_add_distrib,← mul_sum,z,mul_zero,add_zero]
    exact d
  funext i
  simp [remove,a]

theorem fixed (t : ℝ) : phase (trial t) = 0 := by
  have e (a : ℝ) : project (NativeSlotPilot.seq (trial t)) a =
      project (fun k => signal (0+θ k)) a := by
    unfold project
    have j : ∑ k ∈ range 18, NativeSlotPilot.seq (trial t) k * cos (a+θ k) =
        ∑ k ∈ range 18, (signal (0+θ k)+t*21*hi k)*cos (a+θ k) := by
      apply sum_congr rfl
      intro k hk
      simp only [NativeSlotPilot.seq,dite_eq_left (mem_range.mp hk),centered,trial,data]
    rw [j]
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,orth,mul_zero,add_zero]
  have j : pilot (trial t) = point (fun k => signal (0+θ k)) := by
    simp only [pilot,point,e]
  rw [phase,j,circle]
  simp

theorem moments :
    (∑ i : Fin 18, (21*hi i.val)^2) = 67473 ∧
    (∑ i : Fin 18, (21*hi i.val - 17*speed (θ i.val))^2) = 12852 := by
  have a := NativeSlotSpeed.energy 0
  have b := NativeSlotSpeed.pair 0 1 1 le_rfl le_rfl (by decide)
  have c := orth 0
  norm_num at a b c
  have m (k : ℕ) : (21*hi k)^2 =
      441*(speed (θ k)^2 + 4*(hi k*cos (θ k)) - 4*(cos (θ k)*cos (θ k))) := by
    unfold hi
    ring
  have n (k : ℕ) : (21*hi k - 17*speed (θ k))^2 =
      16*speed (θ k)^2 + 336*(hi k*cos (θ k)) + 1092*(cos (θ k)*cos (θ k)) := by
    unfold hi
    ring
  rw [Fin.sum_univ_eq_sum_range (fun k => (21*hi k)^2) 18,
    Fin.sum_univ_eq_sum_range (fun k => (21*hi k - 17*speed (θ k))^2) 18]
  simp only [m,n,← mul_sum,sum_add_distrib,sum_sub_distrib,a,b,c]
  norm_num

def Admissible (K : ℝ) := ∀ u x, energyAt u (phase u) ≤ K*energyAt u x

theorem sharp : IsLeast {K | Admissible K} (21/4) := by
  refine ⟨NativeSlotPilotGlobal.globalBound,?_⟩
  intro K h
  have l (a : ℝ) (i : Fin 18) :
      HasDerivAt (fun t => trial t i - data (a*t) i)
        (21*hi i.val-speed (θ i.val)*a) 0 := by
    have j := ((hasDerivAt_id' (0:ℝ)).const_mul a).add_const (θ i.val)
    have r := (derivative (a*0+θ i.val)).comp 0 j
    have s := (((hasDerivAt_id' (0:ℝ)).mul_const 21).mul_const (hi i.val)).const_add (data 0 i)
    have b := s.sub r
    simp [Function.comp_def] at b
    exact b
  have lim (a : ℝ) := tendsto_finsetSum (univ : Finset (Fin 18)) fun i _ =>
    (l a i).tendsto_slope_zero_right.pow 2
  have j := lim 0
  have k := (lim 17).const_mul K
  simp only [mul_zero,sub_zero,moments.1] at j
  simp only [mul_comm (speed _) (17:ℝ),moments.2] at k
  have z : (67473:ℝ) ≤ K*12852 := by
    apply le_of_tendsto_of_tendsto j k
    filter_upwards with t
    have q := h (trial t) (17*t)
    rw [fixed] at q
    unfold energyAt at q
    simp only [centered] at q
    have e (i : Fin 18) : trial 0 i = data 0 i := by simp [trial]
    simp only [smul_eq_mul,zero_add,zero_mul,mul_zero,e,sub_self,sub_zero,mul_pow,← mul_sum]
    rw [mul_left_comm K]
    exact mul_le_mul_of_nonneg_left q (sq_nonneg _)
  linarith

#print axioms sharp
#print axioms moments
#print axioms fixed
#print axioms orth
#print axioms centered
end
end NativeSlotPilotSharp
