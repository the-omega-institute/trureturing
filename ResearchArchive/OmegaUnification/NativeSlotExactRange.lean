import NativeSlotGlobal
import NativeSlotSignedRange
import NativeSlotPhaseEscape
namespace NativeSlotExactRange
open Real Filter NativeSlotWave NativeSlotHeightLaw NativeSlotPrimeSeries
open NativeSlotSignedRange NativeSlotSharpEndpoint NativeSlotProfile NativeSlotProfileLimit
open NativeSlotTail NativeSlotFirstMinimum
open scoped Topology
noncomputable section

variable (rh : RiemannHypothesis) (h T : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
include rh p b ht hh

theorem realize (a : ℝ) (ha : 0 < a) : profile a/(9*d) ∈ attain h T := by
  let y (n : ℕ) := if 0 < T n then a/T n else 1
  have c (n : ℕ) : 0 < y n := by
    unfold y
    split
    · exact div_pos ha (by assumption)
    exact one_pos
  have hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0) := by
    apply ((tendsto_const_nhds (x := a)).div_atTop (tendsto_log_atTop.comp ht)).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n t
    simp [y,t,t.ne']
  have v := moving T (fun _ => a) a ht tendsto_const_nhds
  have f : Tendsto (fun n => (prime (y n)-2*F (y n) (T n))/h n) atTop (𝓝 (2*profile a/d)) := by
    apply ((v.const_mul 2).div hh p.ne').congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n t
    have j := zero_lt_one.trans t
    have q := log_pos t
    have m := b n
    rw [NativeSlotPrimeHalf.twice rh _ (c n)]
    simp only [Pi.div_apply,V,one_mul,y,ite_eq_left j]
    field_simp
  have e := NativeSlotEndpoint.transfer rh y h T _ d p c b ht hy f hh
  rw [show 2*profile a/d/18 = profile a/(9*d) by ring] at e
  exact ⟨y,c,hy,e⟩

theorem represent (L : ℝ) (hl : L ∈ attain h T) (ne : L ≠ 0) :
    ∃ x : ℝ, 0 ≤ x ∧ L = profile x/(9*d) := by
  obtain ⟨y,c,hy,w⟩ := hl
  obtain ⟨R,r⟩ := NativeSlotPhaseEscape.bounded rh T y h d L p c b ht hy hh w ne
  have ev : ∀ᶠ n in atTop, y n*T n ∈ Set.Icc 0 R := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n t
    exact ⟨(mul_pos (c n) t).le,r ⟨n,rfl⟩⟩
  obtain ⟨x,hx,φ,k,u⟩ := isCompact_Icc.tendsto_subseq' ev.frequently
  have l := w.sub (residual rh y h T d p c b ht hy hh)
  simp only [sub_sub_cancel,sub_zero] at l
  have s : Tendsto (fun n => V (T n) (y n*T n) 1) atTop (𝓝 (L*d*9)) := by
    apply ((l.mul hh).mul_const 9).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n t
    have m := b n
    have j := zero_lt_one.trans t
    unfold V
    rw [mul_div_cancel_right₀ _ j.ne',one_mul,NativeSlotPrimeHalf.twice rh _ (c n)]
    field_simp
    ring
  have z := moving (T ∘ φ) _ x (ht.comp k.tendsto_atTop) u
  have e := tendsto_nhds_unique (s.comp k.tendsto_atTop) z
  exact ⟨x,hx.1,(eq_div_iff (by positivity : 9*d ≠ 0)).mpr (by linarith)⟩

theorem exactRange :
    ∃ a ∈ Set.Ioo (π/2) π, D a = 0 ∧ profile a = C*cos a ∧
      attain h T = Set.Icc (cos a/(18*π*d)) (1/(18*π*d)) := by
  obtain ⟨a,ha,k,e,n,f⟩ := NativeSlotGlobal.globalMinimum
  obtain ⟨m,_,mn,g⟩ := signedRange rh h T d p b ht hh
  have v := realize rh h T d p b ht hh a (pi_div_two_pos.trans ha.1)
  rw [g] at v
  have u : m ∈ attain h T := by rw [g]; exact ⟨le_rfl,v.1.trans v.2⟩
  have z : m < 0 := mn.trans_lt (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  obtain ⟨x,hx,w⟩ := represent rh h T d p b ht hh m u z.ne
  have s : profile a ≤ profile x := by
    by_cases l : x = a
    · rw [l]
    exact (f x hx l).le
  have r : m = profile a/(9*d) := le_antisymm v.1 (by
    rw [w]
    exact div_le_div_of_nonneg_right s (by positivity))
  refine ⟨a,ha,k,e,?_⟩
  rw [g,r,e]
  unfold C
  congr 1 <;> ring

#print axioms exactRange
#print axioms represent
#print axioms realize
end
end NativeSlotExactRange
