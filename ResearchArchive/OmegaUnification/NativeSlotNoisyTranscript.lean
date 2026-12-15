import NativeSlotIsolatedHit
namespace NativeSlotNoisyTranscript
open Real Filter Set NativeSlotHeightLaw NativeSlotIsolatedHit
open scoped Topology
noncomputable section

theorem ambiguity {ι : Type} [Finite ι] (h : ℝ) (p : 0 < h) (q : h < log 2)
    (f : ι → ℝ → ℝ) (c : ∀ i, ContinuousAt (f i) (log 2-h))
    (ε : ι → ℝ) (e : ∀ i, 0 < ε i) :
    Hit (log 2-h) h 1 ∧
    ∀ᶠ y in 𝓝[<] (log 2-h), 0 < y ∧ ¬ Hit y h 1 ∧
      ∀ i, |f i (log 2-h) - f i y| < ε i := by
  constructor
  · exact ⟨2,by norm_num [exp_log],Nat.prime_two.isPrimePow⟩
  have near : ∀ᶠ y in 𝓝 (log 2-h), ∀ i, |f i (log 2-h) - f i y| < ε i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [Metric.tendsto_nhds.mp (c i) _ (e i)] with y hy
    rwa [abs_sub_comm,← Real.dist_eq]
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (sub_pos.mpr q)), self_mem_nhdsWithin]
    with y he lo hi
  refine ⟨lo,?_,he⟩
  change y < log 2-h at hi
  rintro ⟨m,a,_⟩
  norm_num at a
  have l : (1:ℝ) < m := by rw [← a]; exact one_lt_exp_iff.mpr (by linarith)
  have u : (m:ℝ) < 2 := by rw [← a]; exact (lt_log_iff_exp_lt (by norm_num)).mp (by linarith)
  have b : 1 < m := by exact_mod_cast l
  have d : m < 2 := by exact_mod_cast u
  omega

theorem impossible {ι : Type} [Finite ι] (h : ℝ) (p : 0 < h) (q : h < log 2)
    (f : ι → ℝ → ℝ) (c : ∀ i, ContinuousAt (f i) (log 2-h))
    (ε : ι → ℝ) (e : ∀ i, 0 < ε i) (D : (ι → ℝ) → Prop) :
    ¬ ∀ y : ℝ, 0 < y → y ≤ log 2-h → ∀ v : ι → ℝ,
      (∀ i, |v i - f i y| < ε i) → (Hit y h 1 ↔ D v) := by
  intro all
  obtain ⟨hit,near⟩ := ambiguity h p q f c ε e
  let v := fun i => f i (log 2-h)
  have yes := (all _ (sub_pos.mpr q) le_rfl v (by simpa [v] using e)).mp hit
  have hi : ∀ᶠ y in 𝓝[<] (log 2-h), y < log 2-h := self_mem_nhdsWithin
  obtain ⟨y,⟨lo,no,r⟩,hy⟩ := (near.and hi).exists
  exact no ((all y lo hy.le v r).mpr yes)

theorem spectral {ι : Type} [Finite ι] (h : ℝ) (p : 0 < h) (q : h < log 2)
    (T u w ε : ι → ℝ) (e : ∀ i, 0 < ε i) (D : (ι → ℝ) → Prop) :
    ¬ ∀ y : ℝ, 0 < y → y ≤ log 2-h → ∀ v : ι → ℝ,
      (∀ i, |v i - finite (y+u i) (w i) (T i)| < ε i) → (Hit y h 1 ↔ D v) := by
  apply impossible h p q (fun i y => finite (y+u i) (w i) (T i)) _ ε e D
  intro i
  unfold finite NativeSlotWave.F
  fun_prop

#print axioms ambiguity
#print axioms spectral
end
end NativeSlotNoisyTranscript
