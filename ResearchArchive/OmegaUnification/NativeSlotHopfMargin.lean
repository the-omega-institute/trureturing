import NativeSlotHopfCenter
namespace NativeSlotHopfMargin
open NativeSlotLocalGap NativeSlotHorizontal NativeSlotHopfLoop NativeSlotHopfDefect
open NativeSlotHopfComplex NativeSlotHopfTriangle NativeSlotHopfCenter
noncomputable section

def w (x : H) (s : ℝ) := edge (hopf (pole s)) (hopf x)

theorem raw (x : H) (h : dot x x = 1) (s : ℝ) :
    (1+s^2)*w x s = (x.a+s*x.c)^2+(x.b-s*x.d)^2 := by
  unfold w
  rw [← edgeFormula _ _ (unitPole s) h,Complex.sq_norm,Complex.normSq_apply]
  have r : 0 < Real.sqrt (1+s^2) := by positivity
  simp [link,pole,J,dot]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem pair (a c s t : ℝ) (hs : s^2 ≤ 1) (ht : t^2 ≤ 1) :
    (s-t)^2*(a^2+c^2) ≤ 4*((a+s*c)^2+(a+t*c)^2) := by
  have e : 0 ≤ (2-s^2-t^2)*((a+s*c)^2+(a+t*c)^2) :=
    mul_nonneg (by linarith) (by positivity)
  linarith only [e,sq_nonneg ((a+s*c)+(a+t*c)),sq_nonneg (s*(a+s*c)+t*(a+t*c))]

theorem separation (x : H) (h : dot x x = 1) (s t : ℝ) (hs : s^2 ≤ 1) (ht : t^2 ≤ 1) :
    (s-t)^2 ≤ 8*(w x s+w x t) := by
  have r (u : ℝ) (hu : u^2 ≤ 1) : (x.a+u*x.c)^2+(x.b-u*x.d)^2 ≤ 2*w x u := by
    rw [← raw x h u]
    apply mul_le_mul_of_nonneg_right (by linarith)
    unfold w
    rw [← edgeFormula _ _ (unitPole u) h]
    positivity
  have g := congrArg (fun z => (s-t)^2*z) h
  simp only [dot] at g
  linarith only [g,r s hs,r t ht,pair x.a x.c s t hs ht,pair x.b (-x.d) s t hs ht]

def grid (m j : ℕ) : ℝ := 2*j/(m : ℝ)-1
def margin (m : ℕ) : ℝ := 1/(4*(m : ℝ)^2)

theorem uniqueBad (x : H) (h : dot x x = 1) {m : ℕ} (hm : 0 < m)
    (i j : Fin (m+1)) (a : w x (grid m i) < margin m)
    (b : w x (grid m j) < margin m) : i = j := by
  have p : (0:ℝ) < m := by exact_mod_cast hm
  have g (k : Fin (m+1)) : (grid m k)^2 ≤ 1 := by
    have l : (k.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have u : 2*(k.val : ℝ)/m ≤ 2 := (div_le_iff₀ p).mpr (by linarith)
    unfold grid
    nlinarith [show 0 ≤ 2*(k.val : ℝ)/m by positivity]
  have r := (separation x h _ _ (g i) (g j)).trans_lt
    (mul_lt_mul_of_pos_left (add_lt_add a b) (by norm_num))
  unfold grid margin at r
  field_simp at r
  rcases lt_trichotomy i.val j.val with l|l|l
  · have q : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast l
    nlinarith [sq_nonneg ((j.val : ℝ)-i.val-1)]
  · exact Fin.ext l
  · have q : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast l
    nlinarith [sq_nonneg ((i.val : ℝ)-j.val-1)]

theorem selectCenter (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1)
    (m : ℕ) (hm : 0 < m) :
    ∃ j : Fin (m+1), ∀ k < m, margin m ≤ w (x k) (grid m j) := by
  by_contra! bad
  choose k hk hb using bad
  let f : Fin (m+1) → Fin m := fun j => ⟨k j,hk j⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq : k i = k j := congrArg Fin.val e
    exact uniqueBad _ (h (k j)) hm i j (eq ▸ hb i) (hb j)
  simpa using Fintype.card_le_of_injective f inj

theorem stability (x : ℕ → H) (h : ∀ k, dot (x k) (x k) = 1) (n : ℕ) :
    ∃ j : Fin (n+1+1),
      let u := hopf (pole (grid (n+1) j))
      let p := hopf ∘ x
      let D := spokes u p (n+1)
      let N := faces u p n * triangle u (p n) (p 0)
      margin (n+1)^(n+1) ≤ ‖D‖ ∧
      ∀ e : ℂ, ‖(N+e)/D - recoverC p n‖ ≤ ‖e‖ / margin (n+1)^(n+1) := by
  obtain ⟨j,hj⟩ := selectCenter x h (n+1) (by omega)
  refine ⟨j, ?_⟩
  dsimp only
  have pos : 0 < margin (n+1) := by unfold margin; positivity
  have low : margin (n+1)^(n+1) ≤
      ‖spokes (hopf (pole (grid (n+1) j))) (hopf ∘ x) (n+1)‖ := by
    unfold spokes
    rw [norm_prod]
    calc
      _ = ∏ _k ∈ Finset.range (n+1), margin (n+1) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => pos.le)
        intro k hk
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact (hj k (Finset.mem_range.mp hk)).trans (le_abs_self _)
  refine ⟨low, ?_⟩
  intro e
  have nz := norm_pos_iff.mp (lt_of_lt_of_le (pow_pos pos (n+1)) low)
  simp only [Function.comp_apply]
  rw [closed _ (unitPole _) x h n,add_div,mul_div_cancel_right₀ _ nz,add_sub_cancel_left,norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos pos _) low

theorem joint (N D G e d : ℂ) (L : ℝ) (exactGain : N = G*D)
    (low : L ≤ ‖D‖) (small : ‖d‖ < L) :
    D+d ≠ 0 ∧ ‖(N+e)/(D+d)-G‖ ≤ (‖e‖+‖G‖*‖d‖)/(L-‖d‖) := by
  have r : L-‖d‖ ≤ ‖D+d‖ := by
    have t := norm_sub_le (D+d) d
    rw [add_sub_cancel_right] at t
    linarith
  have p := sub_pos.mpr small
  have nz := norm_pos_iff.mp (p.trans_le r)
  refine ⟨nz, ?_⟩
  rw [div_sub' nz, exactGain, show G*D+e-(D+d)*G = e-G*d by ring,norm_div]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) p r).trans
  apply div_le_div_of_nonneg_right _ p.le
  rw [← norm_mul]
  exact norm_sub_le _ _

#print axioms joint
#print axioms selectCenter
#print axioms stability
end
end NativeSlotHopfMargin
