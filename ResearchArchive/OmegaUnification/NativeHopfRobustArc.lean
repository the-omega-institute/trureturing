import NativeHopfMinimaxArc
namespace NativeHopfRobustArc
open NativeHopfMinimaxArc NativeHopfGapNoise NativeHopfOptimalArc NativeHopfReduced
open NativeWords NativeHopfLocalGap NativeHopfCanonical Filter
open scoped Topology
noncomputable section

theorem errorBound (m j : ℕ) (hj : 0 < j) (x e u v ε : ℝ)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε)
    (h : (gap m j:ℝ)*(|x| + radius m j ε) < 128) :
    |decode m j (noisy m j x e u v)-x| ≤ radius m j ε := by
  obtain ⟨t,r,ht,q⟩ := effective m j hj x e u v ε hu hv
  have b : |gap m j*(x+t)| < 128 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add le_rfl ht)) (Nat.cast_nonneg _)).trans_lt h
  rw [q,full _ _ hj _ _ b,add_sub_cancel_left]
  exact ht

def measured (S : Finset ℕ) (m j : ℕ → ℕ) (e u v : ℕ → ℝ) (n : ℕ) :=
  decode (m n) (j n) (noisy (m n) (j n) (signal S n) (e n) (u n) (v n))

theorem robustRH (S : Finset ℕ) (m j : ℕ → ℕ) (e u v ε : ℕ → ℝ) (B : ℕ)
    (hb : ∀ᶠ n in atTop, 0 < j n ∧ gap (m n) (j n) ≤ B ∧
      |u n| ≤ ε n ∧ |v n| ≤ ε n)
    (hr : controlled (fun n => radius (m n) (j n) (ε n))) :
    controlled (measured S m j e u v) ↔ RiemannHypothesis := by
  have rate : controlled (signal S) ↔ RiemannHypothesis :=
    (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2.trans (speed S)
  have lim : Tendsto (signal S) atTop (𝓝 0) :=
    (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
  have t := (lim.abs.add (NativeHopfUnique.vanishes _ hr)).const_mul (B:ℝ)
  rw [abs_zero,add_zero,mul_zero] at t
  obtain ⟨A,hA,h⟩ := hr
  have bound : ∀ᶠ n in atTop,
      |measured S m j e u v n - signal S n| ≤ A*windowRate n := by
    filter_upwards [hb,h,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<128))] with n b a z
    obtain ⟨pj,g,hu,hv⟩ := b
    have he := (abs_nonneg _).trans hu
    have p : 0 ≤ radius (m n) (j n) (ε n) := by unfold radius; positivity
    apply (errorBound _ _ pj _ _ _ _ _ hu hv _).trans ((le_abs_self _).trans a)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g)
      (add_nonneg (abs_nonneg _) p)).trans_lt z
  rw [← rate]
  constructor
  · rintro ⟨C,hC,c⟩
    refine ⟨C+A,add_nonneg hC hA,?_⟩
    filter_upwards [c,bound] with n hn b
    rw [add_mul]
    linarith [abs_sub_abs_le_abs_sub (signal S n) (measured S m j e u v n),
      abs_sub_comm (signal S n) (measured S m j e u v n)]
  · rintro ⟨C,hC,c⟩
    refine ⟨C+A,add_nonneg hC hA,?_⟩
    filter_upwards [c,bound] with n hn b
    rw [add_mul]
    linarith [abs_sub_abs_le_abs_sub (measured S m j e u v n) (signal S n)]

#print axioms errorBound
#print axioms robustRH
end
end NativeHopfRobustArc
