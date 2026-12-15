import NativeHopfGap
namespace NativeHopfLocalGap
open NativeHopfOrbit NativeHopfConsecutive NativeHopfGap NativeHopfQuadrature
open NativeWords NativeHopfCanonical Real Filter
open scoped Topology
noncomputable section

def strip (m j : ℕ) (w : (ℝ × ℝ) × (ℝ × ℝ)) :=
  peel m (peel j (point 0) (invPoint w.1)) (mul w.2 (invPoint w.1))

theorem subTimes (m : ℕ) (x y : ℝ) :
    peel m (point x) (point y) = point (x-m*y) := by
  have h := remove m (x-m*y) y
  rwa [sub_add_cancel] at h

theorem cancel (m j : ℕ) (x e : ℝ) :
    strip m j (obs m j x e) = point (j*x) := by
  simp only [strip,obs,neg,add,subTimes]
  congr 1
  ring

def recoverSignal (m j : ℕ) (w : (ℝ × ℝ) × (ℝ × ℝ)) :=
  128*arcsin (strip m j w).2/π/j

theorem small (m j : ℕ) (hj : 0 < j) (x e : ℝ) (hx : |j*x| ≤ 64) :
    recoverSignal m j (obs m j x e) = x := by
  have l := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 pi_pos.le
  have u := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 pi_pos.le
  simp only [recoverSignal,cancel,point,coordinates _ _ (map_one _)]
  rw [arcsin_sin (by linarith) (by linarith)]
  have p : (0:ℝ) < j := by positivity
  field_simp

def signal (S : Finset ℕ) := threeScale (observed S blockBase)
def output (S : Finset ℕ) (m : ℕ → ℕ) (j : ℕ) (e : ℕ → ℝ) (n : ℕ) :=
  recoverSignal (m n) j (obs (m n) j (signal S n) (e n))

theorem eventual (S : Finset ℕ) (m : ℕ → ℕ) (j : ℕ) (hj : 0 < j) (e : ℕ → ℝ) :
    output S m j e =ᶠ[atTop] signal S := by
  have t : Tendsto (signal S) atTop (𝓝 0) :=
    (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
  have u := t.const_mul (j:ℝ)
  rw [mul_zero] at u
  filter_upwards [u.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 64 by norm_num))] with n hn
  exact small _ _ hj _ _ (le_of_lt hn)

theorem criterion (S : Finset ℕ) (m : ℕ → ℕ) (j : ℕ) (hj : 0 < j) (e : ℕ → ℝ) :
    controlled (output S m j e) ↔ RiemannHypothesis := by
  have h : controlled (signal S) ↔ RiemannHypothesis :=
    (raw_rate (observed S blockBase) (primeCenter S) (limit S)).2.trans (speed S)
  rw [← h]
  constructor
  · rintro ⟨C,hC,u⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [u,eventual S m j hj e] with n hn q
    rwa [← q]
  · rintro ⟨C,hC,u⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [u,eventual S m j hj e] with n hn q
    rwa [q]

#print axioms cancel
#print axioms eventual
#print axioms criterion
end
end NativeHopfLocalGap
