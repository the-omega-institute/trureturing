import NativeSlotDual
namespace NativeSlotAxisPhase
open Real Finset NativeSlotFirst NativeSlotOffset NativeSlotAllAngles NativeSlotSpeed
open NativeSlotRepresentatives NativeSlotDual
noncomputable section

theorem vanishAt (x : ℝ) (j : ℕ) (p : 0 < j) (q : j < 18) :
    ∑ k ∈ range 18, cos (x+j*θ k) = 0 := by
  have a := cancel (x+π/2) j p q
  simp_rw [show ∀ k, x+π/2+j*θ k = x+j*θ k+π/2 by intro k; ring,
    sin_add_pi_div_two] at a
  exact a

theorem pairAt (x y : ℝ) (j m : ℕ) (a : 1 ≤ j) (b : j ≤ 6)
    (c : 1 ≤ m) (d : m ≤ 6) :
    ∑ k ∈ range 18, cos (j*(θ k+x))*cos (m*(θ k+y)) =
      if j=m then 9*cos (j*(x-y)) else 0 := by
  have e (k : ℕ) : cos (j*(θ k+x))*cos (m*(θ k+y)) =
      (cos ((j*x+m*y)+↑(j+m)*θ k) + cos (j*(θ k+x)-m*(θ k+y)))/2 := by
    rw [Nat.cast_add,show j*x+m*y+(j+m:ℝ)*θ k = j*(θ k+x)+m*(θ k+y) by ring,
      cos_add (j*(θ k+x)),cos_sub]
    ring
  simp_rw [e]
  rw [← sum_div,sum_add_distrib,vanishAt _ _ (by omega) (by omega)]
  split
  · subst m
    simp_rw [show ∀ k, j*(θ k+x)-j*(θ k+y) = j*(x-y) by intro k; ring]
    norm_num
    ring
  · rcases lt_or_gt_of_ne (by assumption : j ≠ m) with l|l
    · simp_rw [show ∀ k, cos (j*(θ k+x)-m*(θ k+y)) =
        cos ((m*y-j*x)+↑(m-j)*θ k) by
          intro k
          rw [← cos_neg, Nat.cast_sub l.le]
          congr 1
          ring]
      rw [vanishAt _ _ (by omega) (by omega)]
      norm_num
    · simp_rw [show ∀ k, j*(θ k+x)-m*(θ k+y) = (j*x-m*y)+↑(j-m)*θ k by
          intro k
          rw [Nat.cast_sub l.le]
          ring]
      rw [vanishAt _ _ (by omega) (by omega)]
      norm_num

theorem read1 (x y : ℝ) :
    dot (T x) (fun i => cos (1*(θ i.val+y))) = -18*cos (1*(x-y)) := by
  have h1 := pairAt x y 1 1 (by decide) (by decide) (by decide) (by decide)
  have h2 := pairAt x y 2 1 (by decide) (by decide) (by decide) (by decide)
  have h3 := pairAt x y 3 1 (by decide) (by decide) (by decide) (by decide)
  have h4 := pairAt x y 4 1 (by decide) (by decide) (by decide) (by decide)
  have h5 := pairAt x y 5 1 (by decide) (by decide) (by decide) (by decide)
  have h6 := pairAt x y 6 1 (by decide) (by decide) (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5 h6
  have q (i : Fin 18) : T x i = speed (θ i.val+x) := by unfold T high; ring
  unfold dot
  simp_rw [q]
  rw [Fin.sum_univ_eq_sum_range (fun i => speed (θ i+x)*cos (1*(θ i+y))) 18]
  simp only [speed,add_mul,sub_mul,neg_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
    sum_neg_distrib,← mul_sum,one_mul]
  linarith

theorem read2 (x y : ℝ) :
    dot (T x) (fun i => cos (2*(θ i.val+y))) = 18*cos (2*(x-y)) := by
  have h1 := pairAt x y 1 2 (by decide) (by decide) (by decide) (by decide)
  have h2 := pairAt x y 2 2 (by decide) (by decide) (by decide) (by decide)
  have h3 := pairAt x y 3 2 (by decide) (by decide) (by decide) (by decide)
  have h4 := pairAt x y 4 2 (by decide) (by decide) (by decide) (by decide)
  have h5 := pairAt x y 5 2 (by decide) (by decide) (by decide) (by decide)
  have h6 := pairAt x y 6 2 (by decide) (by decide) (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5 h6
  have q (i : Fin 18) : T x i = speed (θ i.val+x) := by unfold T high; ring
  unfold dot
  simp_rw [q]
  rw [Fin.sum_univ_eq_sum_range (fun i => speed (θ i+x)*cos (2*(θ i+y))) 18]
  simp only [speed,add_mul,sub_mul,neg_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
    sum_neg_distrib,← mul_sum]
  linarith

theorem necessaryPhase (x y : ℝ) (h : T x ∈ axis y) : cos (x-y) = 1 := by
  obtain ⟨a,e⟩ := h
  have l : cost (T x) = a^2*cost (T y) := by
    simp only [cost,e,mul_pow,← mul_sum]
  rw [(scale x).2,(scale y).2] at l
  have j (v : V) : dot (T x) v = a*dot (T y) v := by
    simp only [dot,e,mul_assoc,← mul_sum]
  have b := j (fun i => cos (1*(θ i.val+y)))
  have c := j (fun i => cos (2*(θ i.val+y)))
  rw [read1,read1,sub_self,mul_zero,cos_zero,one_mul] at b
  rw [read2,read2,sub_self,mul_zero,cos_zero,cos_two_mul] at c
  have q : cos (x-y) = a := by linarith
  rw [q] at c ⊢
  linarith

theorem classify (x y : ℝ) : axis x = axis y ↔ ∃ n : ℤ, n*(2*π) = x-y := by
  constructor
  · intro e
    apply (cos_eq_one_iff _).mp
    apply necessaryPhase
    rw [← e]
    exact ⟨1,fun i => (one_mul _).symm⟩
  · rintro ⟨n,h⟩
    have p (j : ℕ) (i : Fin 18) :
        cos (j*(θ i.val+x)) = cos (j*(θ i.val+y)) := by
      rw [show (j:ℝ)*(θ i.val+x) = j*(θ i.val+y)+↑((j:ℤ)*n)*(2*π) by
        push_cast
        rw [mul_assoc (j:ℝ) (n:ℝ),h]
        ring,cos_add_int_mul_two_pi]
    have e : T x = T y := by
      funext i
      have a := p 1 i
      have b := p 2 i
      have c := p 3 i
      have d := p 4 i
      have f := p 5 i
      have g := p 6 i
      norm_num at a b c d f g
      simp [T,high,low,speed,a,b,c,d,f,g]
    unfold axis
    rw [e]

theorem sameObservations (x y : ℝ) :
    perp (axis x) = perp (axis y) ↔ ∃ n : ℤ, n*(2*π) = x-y := by
  rw [← classify]
  constructor
  · intro h
    rw [← double x,← double y,h]
  · exact congrArg perp

theorem sameRelation (x y : ℝ) :
    (∀ u v, P x u = P x v ↔ P y u = P y v) ↔ ∃ n : ℤ, n*(2*π) = x-y := by
  constructor
  · intro h
    have j : P x (T x) = P x 0 := by
      apply (classes x _ _).2.mpr
      refine ⟨-1,?_⟩
      funext i
      simp [shift]
    obtain ⟨a,e⟩ := (classes y _ _).2.mp ((h _ _).mp j)
    apply (cos_eq_one_iff _).mp
    apply necessaryPhase
    refine ⟨-a,?_⟩
    intro i
    rw [e]
    simp [shift]
  · intro h u v
    rw [← observes x,← observes y,(sameObservations x y).mpr h]

#print axioms sameRelation
#print axioms sameObservations
#print axioms classify
#print axioms necessaryPhase
#print axioms pairAt
end
end NativeSlotAxisPhase
