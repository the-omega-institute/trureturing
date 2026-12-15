import NativeSlotSignedRange
import NativeSlotPhaseEscape
import NativeSlotProfile
namespace NativeSlotUniversalRange
open Real Filter NativeSlotWave NativeSlotHeightLaw NativeSlotPrimeSeries
open NativeSlotSignedRange NativeSlotSharpEndpoint NativeSlotProfile
open scoped Topology
noncomputable section

theorem transport (rh : RiemannHypothesis) (T U h g : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (a : ∀ n, 0 < h n) (b : ∀ n, 0 < g n)
    (ht : Tendsto T atTop atTop) (hu : Tendsto U atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hg : Tendsto (fun n => g n*U n/log (U n)) atTop (𝓝 d)) :
    attain h T ⊆ attain g U := by
  intro L hl
  by_cases ne : L = 0
  · subst L
    exact NativeSlotLimitInterval.zeroEnd rh g U d p b hu hg
  obtain ⟨y,c,hy,w⟩ := hl
  obtain ⟨R,r⟩ := NativeSlotPhaseEscape.bounded rh T y h d L p c a ht hy hh w ne
  let x (n : ℕ) := max (y n*T n) 0
  have xr (n : ℕ) : |x n| ≤ |R|+1 := by
    rw [abs_of_nonneg (show 0 ≤ x n from le_max_right _ _)]
    exact max_le ((r ⟨n,rfl⟩).trans ((le_abs_self _).trans (by linarith)))
      (by positivity)
  let z (n : ℕ) := if 0 < x n ∧ 0 < U n then x n/U n else 1
  have cp (n : ℕ) : 0 < z n := by
    unfold z
    split
    · next hn => exact div_pos hn.1 hn.2
    · exact one_pos
  have hX : ∀ᶠ n in atTop, x n = y n*T n ∧ z n = x n/U n := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),hu.eventually (eventually_gt_atTop 0)]
      with n t u
    have m := mul_pos (c n) t
    simp [z,x,max_eq_left m.le,m,u]
  have hz : Tendsto (fun n => z n*U n/log (U n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := |R|+1)).div_atTop (tendsto_log_atTop.comp hu))
    filter_upwards [hX,hu.eventually (eventually_gt_atTop 1)] with n k u
    rw [k.2,div_mul_cancel₀ _ (zero_lt_one.trans u).ne',norm_eq_abs,abs_div,abs_of_pos (log_pos u)]
    exact div_le_div_of_nonneg_right (xr n) (log_pos u).le
  have l := w.sub (residual rh y h T d p c a ht hy hh)
  simp only [sub_sub_cancel,sub_zero] at l
  have s : Tendsto (fun n => V (T n) (x n) 1) atTop (𝓝 (L*d*9)) := by
    apply ((l.mul hh).mul_const 9).congr'
    filter_upwards [hX,ht.eventually (eventually_gt_atTop 1)] with n k t
    have m := a n
    have j := zero_lt_one.trans t
    unfold V
    rw [k.1,mul_div_cancel_right₀ _ j.ne',one_mul,NativeSlotPrimeHalf.twice rh _ (c n)]
    field_simp
    ring
  have v := s.sub (universal T U x _ (by positivity : 0 < |R|+1) xr ht hu)
  simp only [sub_sub_cancel,sub_zero] at v
  have f : Tendsto (fun n => (prime (z n)-2*F (z n) (U n))/g n) atTop (𝓝 (18*L)) := by
    have j := (v.const_mul 2).div hg p.ne'
    rw [show 2*(L*d*9)/d=18*L by field_simp; ring] at j
    apply j.congr'
    filter_upwards [hX,hu.eventually (eventually_gt_atTop 1)] with n k u
    have m := b n
    have t := zero_lt_one.trans u
    have q := log_pos u
    rw [NativeSlotPrimeHalf.twice rh _ (cp n)]
    simp only [Pi.div_apply,V,one_mul,k.2]
    field_simp
  have endpt := NativeSlotEndpoint.transfer rh z g U _ d p cp b hu hz f hg
  rw [mul_div_cancel_left₀ _ (by norm_num : (18:ℝ) ≠ 0)] at endpt
  exact ⟨z,cp,hz,endpt⟩

theorem universalRange (rh : RiemannHypothesis) (T U h g : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (a : ∀ n, 0 < h n) (b : ∀ n, 0 < g n)
    (ht : Tendsto T atTop atTop) (hu : Tendsto U atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hg : Tendsto (fun n => g n*U n/log (U n)) atTop (𝓝 d)) :
    attain h T = attain g U :=
  Set.Subset.antisymm (transport rh T U h g d p a b ht hu hh hg)
    (transport rh U T g h d p b a hu ht hg hh)

#print axioms universalRange
#print axioms transport
end
end NativeSlotUniversalRange
