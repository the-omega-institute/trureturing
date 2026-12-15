import NativeHopfUniformArc
namespace NativeHopfOptimalArc
open NativeHopfReduced NativeHopfUniformArc NativeHopfOrbit NativeHopfLocalGap
open NativeHopfGap NativeHopfQuadrature
noncomputable section

def decode (m j : ℕ) (w : (ℝ × ℝ) × (ℝ × ℝ)) :=
  NativeHopfQuadrature.read (strip (m / m.gcd j) (gap m j) w) / gap m j

theorem full (m j : ℕ) (hj : 0 < j) (x e : ℝ) (hx : |gap m j*x| < 128) :
    decode m j (obs m j x e) = x := by
  rw [decode,reduce,cancel]
  have t := exactPair 0 1 (map_one _) (gap m j*x) 0 hx
  simp only [Int.cast_zero,mul_zero,add_zero] at t
  rw [point,t,mul_div_cancel_left₀ _ (positive m j hj).ne']

theorem endpoints (m j : ℕ) (hj : 0 < j) :
    ∃ e r : ℝ, obs m j (128/gap m j) e = obs m j (-(128/gap m j)) r := by
  have p := positive m j hj
  have q : (0:ℝ) < j := by positivity
  have u : (gap m j:ℝ)*(m.gcd j:ℝ) = j := by
    unfold gap
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m j)
  have v : 128/(gap m j:ℝ) = 128*(m.gcd j:ℝ)/j := by
    rw [div_eq_div_iff p.ne' q.ne']
    linear_combination -128*u
  have z : (m.gcd j:ℝ) = m*(Nat.gcdA m j:ℝ) + j*(Nat.gcdB m j:ℝ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab m j
  refine ⟨-256*(Nat.gcdA m j:ℝ)/j,0,?_⟩
  rw [v,obs,obs,Prod.mk.injEq,same,same]
  refine ⟨⟨Nat.gcdB m j,?_⟩,⟨Nat.gcdB m j-Nat.gcdA m j,?_⟩⟩ <;>
    rw [z] <;> push_cast <;> field_simp <;> ring

theorem optimal (m j : ℕ) (hj : 0 < j) (R : ℝ) :
    (∃ D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, ∀ x e, |x| ≤ R → D (obs m j x e) = x) ↔
    R*(gap m j:ℝ) < 128 := by
  have p := positive m j hj
  constructor
  · rintro ⟨D,h⟩
    by_contra! b
    have a := (div_le_iff₀ p).mpr b
    have t : 0 < 128/(gap m j:ℝ) := by positivity
    obtain ⟨e,r,u⟩ := endpoints m j hj
    have v := congrArg D u
    rw [h _ e (by rwa [abs_of_pos t]),h _ r (by rwa [abs_neg,abs_of_pos t])] at v
    linarith
  · intro h
    refine ⟨decode m j,fun x e hx => full m j hj x e ?_⟩
    rw [abs_mul,abs_of_pos p,mul_comm]
    exact (mul_le_mul_of_nonneg_right hx p.le).trans_lt h

#print axioms full
#print axioms endpoints
#print axioms optimal
end
end NativeHopfOptimalArc
