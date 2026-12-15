import NativeHopfNormal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace NativeHopfUnique
open NativeWords NativeHopfNormal Filter
open scoped Topology
noncomputable section

theorem flat (f : ℕ → ℝ) (h : Tendsto f atTop (𝓝 0))
    (d : ∀ᶠ n in atTop, delta2 f n = 0) : ∀ᶠ n in atTop, f n = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 d
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  by_contra ne
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h.abs.eventually (gt_mem_nhds
    (show |(0:ℝ)| < |f n| by simpa using abs_pos.mpr ne)))
  have reach (k : ℕ) : ∃ m, n+k ≤ m ∧ f n = f m := by
    induction k with
    | zero => exact ⟨n,le_rfl,rfl⟩
    | succ k ih =>
      obtain ⟨m,hm,e⟩ := ih
      exact ⟨2*m,by omega,e.trans (sub_eq_zero.mp (hN m (by omega)))⟩
  obtain ⟨m,hm,e⟩ := reach K
  exact (hK m (by omega)).ne (congrArg (fun x : ℝ => |x|) e.symm)

def fits (f r : ℕ → ℝ) :=
  ∀ᶠ n in atTop, ∃ k : ℤ, threeScale (fun i => f i-r i) n = 256*(k:ℝ)

theorem unique (f r s : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 0)) (a : fits f r) (b : fits f s) : r =ᶠ[atTop] s := by
  let u := fun n => r n - s n
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u] using hr.sub hs
  have hd := delta_zero _ hu
  have he := delta_zero _ hd
  have tt : ∀ᶠ n in atTop, delta2 (delta2 u) n = 0 := by
    filter_upwards [a,b,he.abs.eventually (gt_mem_nhds
      (show |(0:ℝ)| < 256 by norm_num))] with n ha hb hl
    obtain ⟨k,hk⟩ := ha
    obtain ⟨l,hh⟩ := hb
    have e : delta2 (delta2 u) n = 256*((l-k:ℤ):ℝ) := by
      unfold threeScale at hk hh
      unfold delta2 u
      rw [show 2*(2*n) = 4*n by omega,Int.cast_sub]
      linarith
    rw [e,abs_lt] at hl
    have low : (-1:ℤ) < l-k := by exact_mod_cast (show (-1:ℝ) < ((l-k:ℤ):ℝ) by linarith)
    have high : l-k < (1:ℤ) := by exact_mod_cast (show ((l-k:ℤ):ℝ) < 1 by linarith)
    rw [e,show l-k = 0 by omega]
    simp
  exact (flat _ hu (flat _ hd tt)).mono fun n hn => sub_eq_zero.mp hn

theorem vanishes (f : ℕ → ℝ) (h : controlled f) : Tendsto f atTop (𝓝 0) := by
  have hw : Tendsto windowRate atTop (𝓝 0) := by
    have t := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
    unfold windowRate
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_two] using
      t.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨C,_,hb⟩ := h
  apply squeeze_zero_norm' _ (show Tendsto (fun n => C*windowRate n) atTop (𝓝 0) by
    simpa using hw.const_mul C)
  simpa [Real.norm_eq_abs] using hb

theorem canonical (f : ℕ → ℝ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, circular (threeScale f n) ≤ C*windowRate n) ↔
    ∃ r, controlled r ∧ fits f r ∧
      ∀ s, Tendsto s atTop (𝓝 0) → fits f s → r =ᶠ[atTop] s := by
  rw [normal]
  constructor
  · rintro ⟨r,hr,hf⟩
    exact ⟨r,hr,hf,fun s hs => unique f r s (vanishes r hr) hs hf⟩
  · rintro ⟨r,hr,hf,_⟩
    exact ⟨r,hr,hf⟩

#print axioms canonical
#print axioms unique
end
end NativeHopfUnique
