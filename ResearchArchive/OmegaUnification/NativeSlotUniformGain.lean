import NativeSlotActualGain
namespace NativeSlotUniformGain
open Filter NativeSlotActualGain NativeSlotOffset NativeSlotWindow NativeSlotSign
open NativeSlotRaw NativeSlotSharpRaw
open scoped Topology
noncomputable section

def Close (n : ℕ) (t δ : ℝ) :=
  n ≤ t ∧ 0 < δ ∧ δ ≤ 1/((n:ℝ)+1) ∧ |t*δ/L δ-boundary| ≤ 1/((n:ℝ)+1)

def point (t δ : ℝ) := obs (fun _ => t) (fun _ => δ) 0

def Uniform (f : V → ℂ) (K : ℝ) := ∀ ε : ℝ, 0 < ε →
  ∃ n : ℕ, ∀ t δ s η : ℝ, Close n t δ → Close n s η →
    g (f (point t δ)) (f (point s η)) ≤ (K+ε)*d (point t δ) (point s η)

theorem diagonal (t δ : ℕ → ℝ) (h : ∀ n, Close n (t n) (δ n)) :
    window (fun n => point (t n) (δ n)) := by
  have l : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop)
  refine ⟨t,δ,rfl,Eventually.of_forall fun n => (h n).2.1,?_,?_,?_⟩
  · exact squeeze_zero (fun n => (h n).2.1.le) (fun n => (h n).2.2.1) l
  · exact tendsto_atTop_mono (fun n => (h n).1) tendsto_natCast_atTop_atTop
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by
      rw [Real.dist_eq]; exact (h n).2.2.2) l

theorem uniform_of_gain (f : V → ℂ) (K : ℝ) (h : Gain f K) : Uniform f K := by
  intro ε p
  by_contra! bad
  choose t δ s η a b c using bad
  obtain ⟨n,j⟩ := (h _ _ (diagonal t δ a) (diagonal s η b) ε p).exists
  exact (c n).not_ge j

theorem enter (T D : ℕ → ℝ) (a : ∀ᶠ n in atTop, 0 < D n)
    (b : Tendsto D atTop (𝓝 0)) (c : Tendsto T atTop atTop)
    (r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary)) (m : ℕ) :
    ∀ᶠ n in atTop, Close m (T n) (D n) := by
  have p : 0 < 1/((m:ℝ)+1) := by positivity
  filter_upwards [a,b.eventually (gt_mem_nhds p),c.eventually (eventually_ge_atTop (m:ℝ)),
    (tendsto_iff_dist_tendsto_zero.mp r).eventually (gt_mem_nhds p)] with n i j k l
  rw [Real.dist_eq] at l
  exact ⟨k,i,j.le,l.le⟩

theorem gain_of_uniform (f : V → ℂ) (K : ℝ) (h : Uniform f K) : Gain f K := by
  rintro _ _ ⟨T,D,rfl,a,b,c,r⟩ ⟨S,E,rfl,i,j,k,l⟩ ε p
  obtain ⟨m,u⟩ := h ε p
  filter_upwards [enter T D a b c r m,enter S E i j k l m] with n x y
  exact u _ _ _ _ x y

theorem sharp (f : V → ℂ) (h : Stable f (4/21)) (w : Works f) :
    IsLeast {K | Uniform f K} (4/21) := by
  have m := NativeSlotActualGain.sharp f h w
  exact ⟨uniform_of_gain f _ m.1,fun K k => m.2 (gain_of_uniform f K k)⟩

#print axioms diagonal
#print axioms uniform_of_gain
#print axioms enter
#print axioms gain_of_uniform
#print axioms sharp
end
end NativeSlotUniformGain
