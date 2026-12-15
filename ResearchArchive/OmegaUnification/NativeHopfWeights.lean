import NativeHopfUnique
namespace NativeHopfWeights
open NativeWords NativeHopfNormal NativeHopfUnique Filter Real
open scoped Topology
noncomputable section

def first (n : ℕ) := 2*(log n ^ 2 + 2*log n*log 2 + 3*log 2 ^ 2)/(n:ℝ)
def second (n : ℕ) := 4*(log n ^ 2 + 4*log n*log 2 + 8*log 2 ^ 2)/(n:ℝ)

theorem steps : ∀ᶠ n in atTop, delta2 first n = windowRate n ∧ delta2 second n = first n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold delta2 first second windowRate
  push_cast
  rw [log_mul (by norm_num) hp.ne']
  constructor <;> field_simp <;> ring

theorem bounded : controlled first ∧ controlled second := by
  have a : ∀ᶠ n in atTop, |first n| ≤ 12*windowRate n ∧ |second n| ≤ 52*windowRate n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    have b := log_pos (by norm_num : (1:ℝ) < 2)
    have c := log_le_log (by norm_num : (0:ℝ) < 2) h
    have d := b.trans_le c
    unfold first second windowRate
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
    constructor <;> field_simp <;>
      nlinarith [mul_le_mul_of_nonneg_left c d.le,pow_le_pow_left₀ b.le c 2]
  exact ⟨⟨12,by norm_num,a.mono fun _ h => h.1⟩,⟨52,by norm_num,a.mono fun _ h => h.2⟩⟩

theorem solve (f u : ℕ → ℝ) (hf : controlled f) (hu : controlled u)
    (e : delta2 u =ᶠ[atTop] f) : tail f =ᶠ[atTop] u := by
  obtain ⟨a,b⟩ := invert f hf
  have h : Tendsto (fun n => tail f n - u n) atTop (𝓝 0) := by
    simpa using (vanishes _ a).sub (vanishes _ hu)
  apply (flat _ h ?_).mono
  · exact fun _ t => sub_eq_zero.mp t
  filter_upwards [b,e] with n hn en
  unfold delta2 at *
  linarith

theorem exactWeights : tail windowRate =ᶠ[atTop] first ∧ tail (tail windowRate) =ᶠ[atTop] second := by
  have h : controlled windowRate := by
    refine ⟨1,by norm_num,Eventually.of_forall fun n => ?_⟩
    rw [one_mul,abs_of_nonneg (by unfold windowRate; positivity)]
  have a := solve windowRate first h bounded.1 (steps.mono fun _ e => e.1)
  exact ⟨a,solve _ _ (invert _ h).1 bounded.2
    ((show delta2 second =ᶠ[atTop] first from steps.mono fun _ e => e.2).trans a.symm)⟩

theorem major (f u : ℕ → ℝ) (hf : controlled f) (hu : controlled u)
    (e : ∀ᶠ n in atTop, |f n| ≤ delta2 u n) :
    ∀ᶠ n in atTop, |tail f n| ≤ u n := by
  obtain ⟨a,b⟩ := invert f hf
  let v := fun n => |tail f n| - u n
  have h : Tendsto v atTop (𝓝 0) := by
    simpa [v] using (vanishes _ a).abs.sub (vanishes _ hu)
  obtain ⟨N,d⟩ := eventually_atTop.1 (b.and e)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  by_contra! bad
  have p : 0 < v n := sub_pos.mpr bad
  obtain ⟨K,q⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds p))
  have reach (j : ℕ) : ∃ m, n+j ≤ m ∧ v n ≤ v m := by
    induction j with
    | zero => exact ⟨n,le_rfl,le_rfl⟩
    | succ j ih =>
      obtain ⟨m,hm,t⟩ := ih
      refine ⟨2*m,by omega,t.trans ?_⟩
      obtain ⟨r,w⟩ := d m (by omega)
      unfold delta2 at r w
      have z := abs_add_le (f m) (tail f (2*m))
      rw [← r,sub_add_cancel,r] at z
      unfold v
      linarith
  obtain ⟨m,hm,t⟩ := reach K
  exact (q m (by omega)).not_ge t

theorem worst (f : ℕ → ℝ) (h : ∀ᶠ n in atTop, |f n| ≤ windowRate n) :
    ∀ᶠ n in atTop, |tail (tail f) n| ≤ second n := by
  have a : controlled f := ⟨1,by norm_num,by simpa using h⟩
  have b := major f first a bounded.1 (by
    filter_upwards [steps,h] with n t hn
    rwa [t.1])
  apply major _ _ (invert _ a).1 bounded.2
  filter_upwards [steps,b] with n t hn
  rwa [t.2]

theorem gain : Tendsto (fun n => second n / windowRate n) atTop (𝓝 4) := by
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t : Tendsto (fun n : ℕ => log 2 / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have u := ((t.const_mul 4).const_add 1).add ((t.pow 2).const_mul 8)
  apply Tendsto.congr' _ (show Tendsto (fun n : ℕ =>
    4*(1+4*(log 2/log n)+8*(log 2/log n)^2)) atTop (𝓝 4) by
      simpa using u.const_mul 4)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hq := log_pos hp
  have hr : 0 < (n:ℝ) := by linarith
  unfold second windowRate
  field_simp

#print axioms worst
#print axioms gain
#print axioms exactWeights
end
end NativeHopfWeights
