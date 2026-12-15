import NativeHopfAllNoise
namespace NativeHopfTwoTests
open NativeHopfRobustArc NativeHopfOptimalArc NativeHopfMinimaxArc NativeHopfReduced
open NativeWords NativeHopfLocalGap NativeHopfCanonical NativeHopfGapNoise NativeHopfGap Filter
open scoped Topology
noncomputable section

def amp (m j : ℕ) (t : ℝ) := j*t/(2*m+j:ℝ)

theorem inject (m j : ℕ) (hj : 0 < j) (x e t ε : ℝ) (ht : |t| ≤ radius m j ε) :
    |amp m j t| ≤ ε ∧ noisy m j x e (amp m j t) (-amp m j t) =
      obs m j (x+t) (e-2*t/(2*m+j:ℝ)) := by
  have p : 0 < (2*m+j:ℝ) := by positivity
  constructor
  · unfold amp
    rw [abs_div,abs_of_pos p,abs_mul,abs_of_pos (by positivity : (0:ℝ)<j),div_le_iff₀ p]
    unfold radius at ht
    linarith [(le_div_iff₀ (by positivity : (0:ℝ)<j)).mp ht]
  · unfold noisy obs amp
    congr 2 <;> field_simp <;> ring

theorem tests (S : Finset ℕ) (m j : ℕ → ℕ) (ε e : ℕ → ℝ) (B : ℕ)
    (hb : ∀ᶠ n in atTop, 0 < j n ∧ gap (m n) (j n) ≤ B ∧ 0 ≤ ε n) :
    let D := fun n => radius (m n) (j n) (ε n)
    let t := fun n => min (D n) (32/(B+1:ℝ))
    let a := fun n => amp (m n) (j n) (t n)
    (∀ r u v : ℕ → ℝ, (∀ᶠ n in atTop, |u n| ≤ ε n ∧ |v n| ≤ ε n) →
      controlled (measured S m j r u v)) ↔
    controlled (measured S m j e 0 0) ∧ controlled (measured S m j e a (-a)) := by
  intro D t a
  let c := 32/(B+1:ℝ)
  have cp : 0 < c := by unfold c; positivity
  have tp : ∀ᶠ n in atTop, 0 ≤ t n := by
    filter_upwards [hb] with n hn
    have he := hn.2.2
    exact le_min (by unfold D radius; positivity) cp.le
  constructor
  · intro H
    refine ⟨H e 0 0 ?_,H e a (-a) ?_⟩
    · filter_upwards [hb] with n b
      simpa using b.2.2
    · filter_upwards [hb,tp] with n b p
      have h := (inject (m n) (j n) b.1 0 0 (t n) (ε n)
        (by rw [abs_of_nonneg p]; exact min_le_left _ _)).1
      exact ⟨h,by simpa [a] using h⟩
  · rintro ⟨z,y⟩
    rw [NativeHopfAllNoise.allNoise S m j ε B hb]
    have lim : Tendsto (signal S) atTop (𝓝 0) :=
      (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
    have eq : ∀ᶠ n in atTop, measured S m j e 0 0 n = signal S n ∧
        measured S m j e a (-a) n = signal S n + t n := by
      filter_upwards [hb,tp,lim.abs.eventually (gt_mem_nhds
        (show |(0:ℝ)| < c by simpa using cp))] with n b p u
      have arc (w : ℝ) (h : |w| ≤ c) : |gap (m n) (j n)*(signal S n+w)| < 128 := by
        have q : |signal S n+w| ≤ 2*c := by linarith [abs_add_le (signal S n) w]
        have bound : (B+1:ℝ)*(2*c) = 64 := by unfold c; field_simp; ring
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        have gn : (gap (m n) (j n):ℝ) ≤ B+1 := (Nat.cast_le.mpr b.2.1).trans (by linarith)
        exact (mul_le_mul gn q (abs_nonneg _) (by positivity)).trans_lt (by linarith)
      constructor
      · have g := arc 0 (by simpa using cp.le)
        rw [add_zero] at g
        simpa [measured,noisy,obs] using full (m n) (j n) b.1 (signal S n) (e n) g
      · have h := (inject (m n) (j n) b.1 (signal S n) (e n) (t n) (ε n)
          (by rw [abs_of_nonneg p]; exact min_le_left _ _)).2
        unfold measured
        rw [Pi.neg_apply,h,full _ _ b.1 _ _ (arc _ (by rw [abs_of_nonneg p]; exact min_le_right _ _))]
    have hs : controlled (signal S) := by
      obtain ⟨C,hC,h⟩ := z
      refine ⟨C,hC,?_⟩
      filter_upwards [h,eq] with n hn q
      rwa [← q.1]
    have ht : controlled t := by
      obtain ⟨A,hA,h⟩ := y
      obtain ⟨C,hC,b⟩ := hs
      refine ⟨A+C,add_nonneg hA hC,?_⟩
      filter_upwards [h,b,eq] with n x v q
      rw [q.2] at x
      rw [add_mul]
      have g := abs_sub (signal S n + t n) (signal S n)
      rw [add_sub_cancel_left] at g
      exact g.trans (add_le_add x v)
    have small := (NativeHopfUnique.vanishes _ ht).eventually (gt_mem_nhds cp)
    have rate : controlled (signal S) ↔ RiemannHypothesis :=
      (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2.trans (speed S)
    obtain ⟨A,hA,h⟩ := ht
    refine ⟨rate.mp hs,A,hA,?_⟩
    filter_upwards [h,small] with n b v
    change min (D n) c < c at v
    have g : D n < c := by simpa using v
    change |min (D n) c| ≤ _ at b
    rwa [min_eq_left g.le] at b

#print axioms tests
end
end NativeHopfTwoTests
