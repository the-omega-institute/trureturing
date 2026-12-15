import NativeSlotPath
namespace NativeSlotRayLoss
open Filter NativeSlotPath NativeSlotLocalGap
open scoped Topology
noncomputable section

def cost (x : ℕ → H) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (1-|dot (x (k+1)) (x k)|)

theorem cap (a b : H) (p : dot a a = 1) (q : dot b b = 1) : |dot a b| ≤ 1 := by
  unfold dot at *
  rw [abs_le]
  constructor
  · linarith [sq_nonneg (a.a+b.a),sq_nonneg (a.b+b.b),sq_nonneg (a.c+b.c),sq_nonneg (a.d+b.d)]
  linarith [sq_nonneg (a.a-b.a),sq_nonneg (a.b-b.b),sq_nonneg (a.c-b.c),sq_nonneg (a.d-b.d)]

theorem bounds (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    0 ≤ cost x n ∧ |gain x n| ≤ 1 ∧
    1-|gain x n| ≤ cost x n ∧ |gain x n| * (1+cost x n) ≤ 1 := by
  induction n with
  | zero => simp [cost,gain]
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    let t := |dot (x (n+1)) (x n)|
    have p : 0 ≤ t := abs_nonneg _
    have q : t ≤ 1 := cap _ _ (h _) (h _)
    rw [show cost x (n+1) = cost x n+(1-t) by unfold cost; rw [Finset.sum_range_succ],
        show |gain x (n+1)| = |gain x n| * t by unfold gain; rw [Finset.prod_range_succ,abs_mul]]
    have r := mul_le_of_le_one_right (abs_nonneg (gain x n)) q
    refine ⟨by linarith,r.trans b,?_,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr q)]
    linarith [mul_le_mul_of_nonneg_right d p,
      mul_le_mul_of_nonneg_right (r.trans b) (sub_nonneg.mpr q)]


theorem chord (a b : H) (p : dot a a = 1) (q : dot b b = 1) :
    1-|dot a b| = min (chordSq a b) (chordSq a ⟨-b.a,-b.b,-b.c,-b.d⟩)/2 := by
  have e : chordSq a b = 2*(1-dot a b) := by unfold chordSq; unfold dot at *; linarith
  have f : chordSq a ⟨-b.a,-b.b,-b.c,-b.d⟩ = 2*(1+dot a b) := by
    unfold chordSq; unfold dot at *
    dsimp
    linarith
  rw [e,f]
  rcases le_total 0 (dot a b) with l|l
  · rw [abs_of_nonneg l,min_eq_left (by linarith)]
    ring
  rw [abs_of_nonpos l,min_eq_right (by linarith)]
  ring

theorem criterion (x : ℕ → ℕ → H) (h : ∀ n k, dot (x n k) (x n k) = 1) :
    Tendsto (fun n => |gain (x n) n|) atTop (𝓝 1) ↔
    Tendsto (fun n => cost (x n) n) atTop (𝓝 0) := by
  constructor
  · intro v
    have w := (v.const_sub 1).const_mul 2
    rw [sub_self,mul_zero] at w
    apply squeeze_zero' _ _ w
    · exact Eventually.of_forall (fun n => (bounds _ (h n) n).1)
    filter_upwards [v.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n p
    obtain ⟨a,_,_,d⟩ := bounds _ (h n) n
    change 1/2 < |gain (x n) n| at p
    nlinarith [mul_le_mul_of_nonneg_right p.le a]
  intro v
  have w := v.const_sub 1
  rw [sub_zero] at w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le w tendsto_const_nhds
  · intro n
    have a := (bounds _ (h n) n).2.2.1
    dsimp
    linarith
  exact fun n => (bounds _ (h n) n).2.1

#print axioms criterion
#print axioms bounds
#print axioms chord
end
end NativeSlotRayLoss
