import NativeHopfRobustArc
namespace NativeHopfAllNoise
open NativeHopfRobustArc NativeHopfOptimalArc NativeHopfMinimaxArc NativeHopfReduced
open NativeWords NativeHopfLocalGap NativeHopfCanonical Filter
open scoped Topology
noncomputable section

theorem allNoise (S : Finset ℕ) (m j : ℕ → ℕ) (ε : ℕ → ℝ) (B : ℕ)
    (hb : ∀ᶠ n in atTop, 0 < j n ∧ gap (m n) (j n) ≤ B ∧ 0 ≤ ε n) :
    (∀ e u v : ℕ → ℝ, (∀ᶠ n in atTop, |u n| ≤ ε n ∧ |v n| ≤ ε n) →
      controlled (measured S m j e u v)) ↔
    RiemannHypothesis ∧ controlled (fun n => radius (m n) (j n) (ε n)) := by
  constructor
  · intro H
    let D := fun n => radius (m n) (j n) (ε n)
    let c := 32/(B+1:ℝ)
    have cp : 0 < c := by unfold c; positivity
    let t := fun n => min (D n) c
    have lim : Tendsto (signal S) atTop (𝓝 0) :=
      (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
    have realizable (w : ℕ → ℝ) (hw : ∀ᶠ n in atTop, |w n| ≤ t n) :
        controlled (fun n => signal S n + w n) := by
      have localData : ∀ᶠ n in atTop, ∃ e u v : ℝ, |u| ≤ ε n ∧ |v| ≤ ε n ∧
          decode (m n) (j n) (NativeHopfGapNoise.noisy (m n) (j n) (signal S n) e u v) =
            signal S n + w n := by
        filter_upwards [hb,hw,lim.abs.eventually (gt_mem_nhds
          (show |(0:ℝ)| < c by simpa using cp))] with n hn b a
        obtain ⟨pj,g,_⟩ := hn
        obtain ⟨e,u,v,hu,hv,q⟩ := realize (m n) (j n) pj (signal S n) (w n) 0 (ε n)
          (b.trans (min_le_left _ _))
        refine ⟨e,u,v,hu,hv,?_⟩
        rw [q]
        apply full _ _ pj
        have z : |signal S n + w n| ≤ 2*c := by
          linarith [abs_add_le (signal S n) (w n),b.trans (min_le_right _ c)]
        have bound : (B+1:ℝ)*(2*c) = 64 := by unfold c; field_simp; ring
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        have gn : (gap (m n) (j n):ℝ) ≤ B+1 :=
          (Nat.cast_le.mpr g).trans (by linarith)
        exact (mul_le_mul gn z (abs_nonneg _) (by positivity)).trans_lt (by linarith)
      obtain ⟨N,hN⟩ := eventually_atTop.1 localData
      choose e u v h using fun n : ℕ => hN (max n N) (le_max_right _ _)
      have b := H e u v (by
        filter_upwards [eventually_ge_atTop N] with n hn
        have q := h n
        rw [max_eq_left hn] at q
        exact ⟨q.1,q.2.1⟩)
      obtain ⟨C,hC,y⟩ := b
      refine ⟨C,hC,?_⟩
      filter_upwards [eventually_ge_atTop N,y] with n hn yn
      have q := (h n).2.2
      rw [max_eq_left hn] at q
      rw [← q]
      exact yn
    have tp : ∀ᶠ n in atTop, 0 ≤ t n := by
      filter_upwards [hb] with n hn
      have he := hn.2.2
      exact le_min (by unfold D radius; positivity) cp.le
    have hs : controlled (signal S) := by
      simpa using realizable (fun _ => 0) (by simpa using tp)
    have ht : controlled t := by
      obtain ⟨A,hA,a⟩ := realizable t (tp.mono fun _ h => (abs_of_nonneg h).le)
      obtain ⟨C,hC,b⟩ := hs
      refine ⟨A+C,add_nonneg hA hC,?_⟩
      filter_upwards [a,b] with n x y
      rw [add_mul]
      have z := abs_sub (signal S n + t n) (signal S n)
      rw [add_sub_cancel_left] at z
      exact z.trans (add_le_add x y)
    have small := (NativeHopfUnique.vanishes _ ht).eventually (gt_mem_nhds cp)
    have rate : controlled (signal S) ↔ RiemannHypothesis :=
      (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2.trans (speed S)
    obtain ⟨A,hA,a⟩ := ht
    refine ⟨rate.mp hs,A,hA,?_⟩
    filter_upwards [a,small] with n b z
    change min (D n) c < c at z
    have h : D n < c := by simpa using z
    change |min (D n) c| ≤ _ at b
    rwa [min_eq_left h.le] at b
  · rintro ⟨rh,hr⟩ e u v h
    apply (robustRH S m j e u v ε B _ hr).mpr rh
    filter_upwards [hb,h] with n b a
    exact ⟨b.1,b.2.1,a⟩

#print axioms allNoise
end
end NativeHopfAllNoise
