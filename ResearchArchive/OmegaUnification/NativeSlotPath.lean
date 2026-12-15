import NativeSlotCrossFrame
namespace NativeSlotPath
open NativeSlotLocalGap NativeSlotCrossFrame Filter
open scoped Topology
noncomputable section

def path (x : ℕ → H) (z : H) : ℕ → Fin 8 → Fin 8 → ℝ
  | 0 => NativeSlotFrame.read (x 0) z
  | n+1 => applyP (x (n+1)) (path x z n)

def gain (x : ℕ → H) (n : ℕ) := ∏ k ∈ Finset.range n, dot (x (k+1)) (x k)
def chordSq (a b : H) := (a.a-b.a)^2+(a.b-b.b)^2+(a.c-b.c)^2+(a.d-b.d)^2

theorem exactPath (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (z : H)
    (n : ℕ) (i j : Fin 8) :
    path x z n i j = gain x n * NativeSlotFrame.read (x n) z i j := by
  induction n generalizing i j with
  | zero => simp [path,gain]
  | succ n ih =>
    have v := transfer (x (n+1)) (x n) z (by rw [h]; norm_num) i j
    rw [h,div_one] at v
    rw [path,gain,Finset.prod_range_succ,mul_assoc,← v]
    unfold applyP
    simp only [Finset.mul_sum,ih,gain]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem loss (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    |gain x n - 1| ≤ (∑ k ∈ Finset.range n, chordSq (x (k+1)) (x k))/2 := by
  induction n with
  | zero => simp [gain]
  | succ n ih =>
    let a := x (n+1)
    let b := x n
    have ha : dot a a = 1 := h _
    have hb : dot b b = 1 := h _
    have e : chordSq a b = 2*(1-dot a b) := by
      unfold chordSq
      unfold dot at *
      linarith
    have s : dot a b ≤ 1 := by
      have v : 0 ≤ chordSq a b := by unfold chordSq; positivity
      linarith
    have t : |dot a b| ≤ 1 := by
      rw [abs_le]
      refine ⟨?_,s⟩
      unfold dot at ha hb ⊢
      linarith [sq_nonneg (a.a+b.a),sq_nonneg (a.b+b.b),sq_nonneg (a.c+b.c),sq_nonneg (a.d+b.d)]
    rw [show gain x (n+1) = gain x n * dot a b by unfold gain; rw [Finset.prod_range_succ],
      show gain x n * dot a b - 1 = (gain x n-1)*dot a b + (dot a b-1) by ring,
      Finset.sum_range_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr s)]
    have u := mul_le_of_le_one_right (abs_nonneg (gain x n-1)) t
    unfold a b at *
    linarith


theorem endpoint (x : ℕ → ℕ → H) (h : ∀ n k, dot (x n k) (x n k) = 1)
    (w z : H) (e : ∀ n, x n n = w)
    (v : Tendsto (fun n => ∑ k ∈ Finset.range n, chordSq (x n (k+1)) (x n k)) atTop (𝓝 0))
    (i j : Fin 8) :
    Tendsto (fun n => path (x n) z n i j) atTop (𝓝 (NativeSlotFrame.read w z i j)) := by
  have a : Tendsto (fun n => gain (x n) n - 1) atTop (𝓝 0) := by
    have t := v.div_const 2
    rw [zero_div] at t
    apply squeeze_zero_norm' _ t
    exact Eventually.of_forall (fun n => loss (x n) (h n) n)
  have u := (a.add_const 1).mul_const (NativeSlotFrame.read w z i j)
  rw [zero_add,one_mul] at u
  apply u.congr
  intro n
  rw [exactPath (x n) (h n),e,sub_add_cancel]

#print axioms exactPath
#print axioms loss
#print axioms endpoint
end
end NativeSlotPath
