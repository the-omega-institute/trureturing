import NativeSlotFiniteJump
namespace NativeSlotNoUniform
open Real Filter Set NativeSlotHeightLaw NativeSlotFiniteJump NativeSlotSampledJump
open NativeSlotRobustHit NativeSlotIsolatedHit
open scoped Topology
noncomputable section

def score (T h t y : ℝ) :=
  |delta (fun c => estimateJump (fun u => finite (y-c*u) (h+u) T) t) 1|

theorem regular (T h t : ℝ) : Continuous (score T h t) := by
  have d (c u : ℝ) : Continuous (fun y => finite (y-c*u) (h+u) T) := by
    unfold finite NativeSlotWave.F
    fun_prop
  have e (c : ℝ) : Continuous (fun y => estimateJump
      (fun u => finite (y-c*u) (h+u) T) t) := by
    unfold estimateJump
    exact ((d c t |>.add (d c (-t))).sub ((d c 0).const_mul 2)).div_const t
  unfold score delta
  exact (((e _).sub ((e _).const_mul 2)).add (e _)).abs

theorem obstruction (h a : ℝ) (p : 0 < h) (q : h < log 2)
    (f : ℝ → ℝ) (c : Continuous f) :
    ¬ ∀ y : ℝ, 0 < y → y ≤ log 2-h → (Hit y h 1 ↔ a < f y) := by
  intro all
  have r : Hit (log 2-h) h 1 := by
    refine ⟨2,?_,Nat.prime_two.isPrimePow⟩
    norm_num [exp_log]
  have pos := sub_pos.mpr q
  have s := (all _ pos le_rfl).mp r
  have ev : ∀ᶠ y in 𝓝[<] (log 2-h), a < f y :=
    (c.continuousAt.continuousWithinAt).eventually (lt_mem_nhds s)
  have low : ∀ᶠ y in 𝓝[<] (log 2-h), 0 < y := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds pos)
  have high : ∀ᶠ y in 𝓝[<] (log 2-h), y < log 2-h := self_mem_nhdsWithin
  obtain ⟨y,hy,lo,hi⟩ := (ev.and (low.and high)).exists
  change y < log 2-h at hi
  obtain ⟨m,e,_⟩ := (all y lo hi.le).mpr hy
  norm_num at e
  have l : (1:ℝ) < m := by rw [← e]; exact one_lt_exp_iff.mpr (by linarith)
  have u : (m:ℝ) < 2 := by rw [← e]; exact (lt_log_iff_exp_lt (by norm_num)).mp (by linarith)
  have b : 1 < m := by exact_mod_cast l
  have d : m < 2 := by exact_mod_cast u
  omega

theorem noUniform (T h B : ℝ) (p : 0 < h) (q : h < log 2) (cap : log 2 + 16*h ≤ B) :
    ¬ ∀ y : ℝ, 0 < y → y+17*h ≤ B →
      (Hit y h 1 ↔ floorSignal B/18 < score T h (mesh B T) y) := by
  intro all
  exact obstruction h _ p q _ (regular T h (mesh B T))
    (fun y a b => all y a (by linarith))

#print axioms noUniform
end
end NativeSlotNoUniform
