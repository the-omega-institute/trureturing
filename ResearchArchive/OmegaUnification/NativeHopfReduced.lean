import NativeHopfLocalGap
namespace NativeHopfReduced
open NativeHopfLocalGap NativeHopfGap NativeWords NativeHopfCanonical Filter
open scoped Topology
noncomputable section

def gap (m j : ℕ) := j / m.gcd j

theorem reduce (m j : ℕ) (x e : ℝ) :
    obs m j x e = obs (m / m.gcd j) (gap m j) x (m.gcd j*e) := by
  have u : ((m / m.gcd j : ℕ):ℝ) * (m.gcd j:ℝ) = m := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m j)
  have v : (gap m j:ℝ) * (m.gcd j:ℝ) = j := by
    unfold gap
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m j)
  unfold obs
  rw [← mul_assoc _ (m.gcd j:ℝ) e,u,← mul_assoc _ (m.gcd j:ℝ) e,
    add_mul _ _ (m.gcd j:ℝ),u,v]

def decoded (S : Finset ℕ) (m j : ℕ → ℕ) (e : ℕ → ℝ) (n : ℕ) :=
  recoverSignal (m n / (m n).gcd (j n)) (gap (m n) (j n))
    (obs (m n) (j n) (signal S n) (e n))

theorem recover (S : Finset ℕ) (m j : ℕ → ℕ) (e : ℕ → ℝ) (B : ℕ)
    (h : ∀ᶠ n in atTop, 0 < j n ∧ gap (m n) (j n) ≤ B) :
    decoded S m j e =ᶠ[atTop] signal S := by
  have t : Tendsto (signal S) atTop (𝓝 0) :=
    (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
  have u := t.const_mul (B:ℝ)
  rw [mul_zero] at u
  filter_upwards [h,u.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 64 by norm_num))] with n hn v
  have pos : 0 < gap (m n) (j n) := by
    by_contra! hz
    have z := Nat.div_mul_cancel (Nat.gcd_dvd_right (m n) (j n))
    change gap (m n) (j n) * _ = _ at z
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at z
    exact hn.1.ne z
  rw [decoded,reduce]
  apply small _ _ pos
  change |(B:ℝ)*signal S n| < 64 at v
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg B)] at v
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.2) (abs_nonneg _)).trans v.le

theorem reducedRH (S : Finset ℕ) (m j : ℕ → ℕ) (e : ℕ → ℝ) (B : ℕ)
    (h : ∀ᶠ n in atTop, 0 < j n ∧ gap (m n) (j n) ≤ B) :
    controlled (decoded S m j e) ↔ RiemannHypothesis := by
  have t : controlled (signal S) ↔ RiemannHypothesis :=
    (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2.trans (speed S)
  rw [← t]
  constructor
  · rintro ⟨C,hC,b⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [b,recover S m j e B h] with n hn q
    rwa [← q]
  · rintro ⟨C,hC,b⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [b,recover S m j e B h] with n hn q
    rwa [q]

#print axioms reduce
#print axioms recover
#print axioms reducedRH
end
end NativeHopfReduced
