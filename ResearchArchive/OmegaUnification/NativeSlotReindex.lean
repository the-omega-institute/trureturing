import NativeSlotHeightChange
namespace NativeSlotReindex
open Real Filter NativeSlotSignedRange NativeSlotHeightChange
open scoped Topology
noncomputable section

theorem matchHeight (T U : ℕ → ℝ) (ht : Tendsto T atTop atTop)
    (hu : Tendsto U atTop atTop)
    (step : Tendsto (fun n => T (n+1)/T n) atTop (𝓝 1)) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      Tendsto (fun n => U n / T (f n)) atTop (𝓝 1) := by
  classical
  have ex (n : ℕ) : ∃ k : ℕ, U n ≤ T k := (ht.eventually (eventually_ge_atTop _)).exists
  let j (n : ℕ) := Nat.find (ex n)
  have hit (n : ℕ) : U n ≤ T (j n) := Nat.find_spec (ex n)
  have big : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro m
    obtain ⟨C,hC⟩ := ((Set.finite_Iic m).image T).bddAbove
    filter_upwards [hu.eventually (eventually_gt_atTop C)] with n hn
    by_contra! l
    exact hn.not_ge ((hit n).trans (hC ⟨j n,l.le,rfl⟩))
  let f (n : ℕ) := j n - 1
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [big.eventually (eventually_ge_atTop (m+1))] with n hn
    unfold f
    omega
  refine ⟨f,hf,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (step.comp hf)
  · filter_upwards [big.eventually (eventually_gt_atTop 0),
      (ht.comp hf).eventually (eventually_gt_atTop 0)] with n hn hp
    exact (one_le_div hp).mpr (not_le.mp (Nat.find_min (ex n)
      (show f n < j n by unfold f; omega))).le
  filter_upwards [big.eventually (eventually_gt_atTop 0),
    (ht.comp hf).eventually (eventually_gt_atTop 0)] with n hn hp
  change U n / T (f n) ≤ T (f n + 1) / T (f n)
  rw [show f n + 1 = j n by unfold f; omega]
  exact div_le_div_of_nonneg_right (hit n) hp.le

theorem inclusion (rh : RiemannHypothesis) (T U h g : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (a : ∀ n, 0 < h n) (b : ∀ n, 0 < g n)
    (ht : Tendsto T atTop atTop) (hu : Tendsto U atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hg : Tendsto (fun n => g n*U n/log (U n)) atTop (𝓝 d))
    (step : Tendsto (fun n => T (n+1)/T n) atTop (𝓝 1)) :
    attain h T ⊆ attain g U := by
  obtain ⟨f,hf,r⟩ := matchHeight T U ht hu step
  have he := sameRange rh (T ∘ f) U (h ∘ f) d p (fun n => a _) (ht.comp hf) hu r (hh.comp hf)
  have hs := moveScale (T ∘ f) U (h ∘ f) d (ht.comp hf) hu r (hh.comp hf)
  rintro L ⟨y,c,v,w⟩
  have x : L ∈ attain (h ∘ f) (T ∘ f) := ⟨y ∘ f,fun n => c _,v.comp hf,w.comp hf⟩
  rw [he] at x
  have z := (NativeSlotStepScale.rangeScale rh (h ∘ f) g U d d L p p
    (fun n => a _) b hu hs hg).mp x
  rwa [mul_div_cancel_right₀ _ p.ne'] at z

theorem equal (rh : RiemannHypothesis) (T U h g : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (a : ∀ n, 0 < h n) (b : ∀ n, 0 < g n)
    (ht : Tendsto T atTop atTop) (hu : Tendsto U atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hg : Tendsto (fun n => g n*U n/log (U n)) atTop (𝓝 d))
    (s : Tendsto (fun n => T (n+1)/T n) atTop (𝓝 1))
    (t : Tendsto (fun n => U (n+1)/U n) atTop (𝓝 1)) :
    attain h T = attain g U :=
  Set.Subset.antisymm (inclusion rh T U h g d p a b ht hu hh hg s)
    (inclusion rh U T g h d p b a hu ht hg hh t)

#print axioms equal
#print axioms inclusion
#print axioms matchHeight
end
end NativeSlotReindex
