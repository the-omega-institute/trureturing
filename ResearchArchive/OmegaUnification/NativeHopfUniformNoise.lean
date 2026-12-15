import NativeHopfTwoTests
namespace NativeHopfUniformNoise
open NativeHopfRobustArc NativeHopfOptimalArc NativeHopfMinimaxArc NativeHopfReduced
open NativeWords NativeHopfLocalGap NativeHopfCanonical NativeHopfGapNoise NativeHopfTwoTests Filter
open scoped Topology
noncomputable section

theorem reachable (m j : ℕ) (hj : 0 < j) (x e ε y : ℝ)
    (h : (gap m j:ℝ)*(|x| + radius m j ε) < 128) :
    (∃ u v : ℝ, |u| ≤ ε ∧ |v| ≤ ε ∧ decode m j (noisy m j x e u v) = y) ↔
      |y-x| ≤ radius m j ε := by
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    exact errorBound _ _ hj _ _ _ _ _ hu hv h
  · intro hy
    obtain ⟨ha,eq⟩ := NativeHopfTwoTests.inject m j hj x e (y-x) ε hy
    refine ⟨_,_,ha,by rw [abs_neg]; exact ha,?_⟩
    rw [eq,add_sub_cancel]
    apply full _ _ hj
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine lt_of_le_of_lt ?_ h
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [abs_sub_abs_le_abs_sub y x]

theorem sharp (m j : ℕ) (hj : 0 < j) (x e ε L : ℝ) (he : 0 ≤ ε)
    (h : (gap m j:ℝ)*(|x| + radius m j ε) < 128) :
    (∀ u v : ℝ, |u| ≤ ε → |v| ≤ ε → |decode m j (noisy m j x e u v)| ≤ L) ↔
      |x| + radius m j ε ≤ L := by
  constructor
  · intro H
    have p : 0 ≤ radius m j ε := by unfold radius; positivity
    have f (y : ℝ) (hy : |y-x| ≤ radius m j ε) : |y| ≤ L := by
      obtain ⟨u,v,hu,hv,rfl⟩ := (reachable m j hj x e ε y h).mpr hy
      exact H u v hu hv
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      exact (le_abs_self _).trans (f _ (by rw [add_sub_cancel_left,abs_of_nonneg p]))
    · rw [abs_of_nonpos hx]
      have b := f (x-radius m j ε) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg p])
      linarith [neg_le_abs (x-radius m j ε)]
  · intro b u v hu hv
    linarith [errorBound m j hj x e u v ε hu hv h,
      abs_sub_abs_le_abs_sub (decode m j (noisy m j x e u v)) x]

def uniformBound (S : Finset ℕ) (m j : ℕ → ℕ) (ε : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ e u v : ℝ,
    |u| ≤ ε n → |v| ≤ ε n →
    |decode (m n) (j n) (noisy (m n) (j n) (signal S n) e u v)| ≤ C*windowRate n

theorem uniformRH (S : Finset ℕ) (m j : ℕ → ℕ) (ε : ℕ → ℝ) (B : ℕ)
    (hb : ∀ᶠ n in atTop, 0 < j n ∧ gap (m n) (j n) ≤ B ∧ 0 ≤ ε n) :
    uniformBound S m j ε ↔ RiemannHypothesis ∧
      controlled (fun n => radius (m n) (j n) (ε n)) := by
  constructor
  · rintro ⟨C,hC,c⟩
    apply (NativeHopfAllNoise.allNoise S m j ε B hb).mp
    intro e u v huv
    refine ⟨C,hC,?_⟩
    filter_upwards [c,huv] with n hn b
    exact hn _ _ _ b.1 b.2
  · rintro ⟨rh,hr⟩
    have rate : controlled (signal S) ↔ RiemannHypothesis :=
      (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2.trans (speed S)
    have lim : Tendsto (signal S) atTop (𝓝 0) :=
      (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
    have t := (lim.abs.add (NativeHopfUnique.vanishes _ hr)).const_mul (B:ℝ)
    rw [abs_zero,add_zero,mul_zero] at t
    obtain ⟨A,hA,a⟩ := hr
    obtain ⟨C,hC,c⟩ := rate.mpr rh
    refine ⟨C+A,add_nonneg hC hA,?_⟩
    filter_upwards [hb,a,c,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<128))] with n b d f z
    obtain ⟨pj,g,he⟩ := b
    have p : 0 ≤ radius (m n) (j n) (ε n) := by unfold radius; positivity
    intro e
    apply (sharp _ _ pj _ e _ _ he ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g)
      (add_nonneg (abs_nonneg _) p)).trans_lt z)).mpr
    rw [add_mul]
    exact add_le_add f ((le_abs_self _).trans d)

theorem uniformTests (S : Finset ℕ) (m j : ℕ → ℕ) (ε e : ℕ → ℝ) (B : ℕ)
    (hb : ∀ᶠ n in atTop, 0 < j n ∧ gap (m n) (j n) ≤ B ∧ 0 ≤ ε n) :
    let a := fun n => amp (m n) (j n) (min (radius (m n) (j n) (ε n)) (32/(B+1:ℝ)))
    uniformBound S m j ε ↔
    controlled (measured S m j e 0 0) ∧ controlled (measured S m j e a (-a)) :=
  ((uniformRH S m j ε B hb).trans (NativeHopfAllNoise.allNoise S m j ε B hb).symm).trans
    (tests S m j ε e B hb)

theorem overlap (m j : ℕ) (hj : 0 < j) (x y ε : ℝ)
    (hx : (gap m j:ℝ)*(|x| + radius m j ε) < 128)
    (hy : (gap m j:ℝ)*(|y| + radius m j ε) < 128) :
    (∃ e r u v a b : ℝ, |u| ≤ ε ∧ |v| ≤ ε ∧ |a| ≤ ε ∧ |b| ≤ ε ∧
      noisy m j x e u v = noisy m j y r a b) ↔ |x-y| ≤ 2*radius m j ε := by
  constructor
  · rintro ⟨e,r,u,v,a,b,hu,hv,ha,hb,eq⟩
    have X := errorBound m j hj x e u v ε hu hv hx
    have Y := errorBound m j hj y r a b ε ha hb hy
    rw [eq,abs_sub_comm] at X
    linarith [abs_sub_le x (decode m j (noisy m j y r a b)) y]
  · intro h
    have d := abs_le.mp h
    let z := (x+y)/2
    obtain ⟨e,u,v,hu,hv,X⟩ := realize m j hj x (z-x) 0 ε
      (by apply abs_le.mpr; unfold z; constructor <;> linarith)
    obtain ⟨r,a,b,ha,hb,Y⟩ := realize m j hj y (z-y) 0 ε
      (by apply abs_le.mpr; unfold z; constructor <;> linarith)
    exact ⟨e,r,u,v,a,b,hu,hv,ha,hb,by rw [X,Y,add_sub_cancel,add_sub_cancel]⟩

#print axioms overlap
#print axioms reachable
#print axioms sharp
#print axioms uniformRH
#print axioms uniformTests
end
end NativeHopfUniformNoise
