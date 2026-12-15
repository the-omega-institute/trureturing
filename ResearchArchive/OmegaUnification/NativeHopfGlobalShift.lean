import NativeHopfUnknownShift
namespace NativeHopfGlobalShift
open NativeHopfUnknownShift NativeHopfGapNoise NativeHopfOrbit
noncomputable section

theorem lattice (m j : ℕ) (hj : 0 < j) (x ε : ℝ) :
    collision m j x ε ↔ ∃ a b : ℤ,
      |j*x-256*((m+j:ℝ)*a-m*b)| ≤ 2*((2*m+j:ℝ)*ε) := by
  constructor
  · rintro ⟨e,r,u,v,s,t,hu,hv,hs,ht,h⟩
    simp only [noisy,Prod.mk.injEq,same] at h
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
    refine ⟨a,b,?_⟩
    have eq : j*x-256*((m+j:ℝ)*a-m*b) = err m j s t - err m j u v := by
      unfold err
      linear_combination ((m:ℝ)+j)*ha - (m:ℝ)*hb
    rw [eq]
    exact (abs_sub _ _).trans (by linarith [bound m j s t ε hs ht,bound m j u v ε hu hv])
  · rintro ⟨a,b,h⟩
    let D := (2*m+j:ℝ)
    have p : 0 < D := by unfold D; positivity
    let z := (j*x-256*((m+j:ℝ)*a-m*b))/(2*D)
    have hz : |z| ≤ ε := by
      unfold z
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*D),div_le_iff₀ (by positivity)]
      unfold D
      linarith
    let e := (256*((a:ℝ)+b)-2*x)/D
    refine ⟨e,0,-z,z,z,-z,by simpa using hz,hz,hz,by simpa using hz,?_⟩
    simp only [noisy,Prod.mk.injEq,same]
    refine ⟨⟨a,?_⟩,⟨b,?_⟩⟩ <;> unfold e z <;> field_simp <;> unfold D <;> ring

theorem globalGap (m j : ℕ) (hj : 0 < j) (x ε : ℝ) :
    collision m j x ε ↔ ∃ k : ℤ,
      |j*x-256*(m.gcd j:ℝ)*k| ≤ 2*((2*m+j:ℝ)*ε) := by
  rw [lattice m j hj]
  constructor
  · rintro ⟨a,b,h⟩
    have u : ((m.gcd j):ℤ) ∣ (m:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m j)
    have v : ((m.gcd j):ℤ) ∣ (j:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m j)
    obtain ⟨k,hk⟩ := dvd_sub (dvd_mul_of_dvd_left (dvd_add u v) a) (dvd_mul_of_dvd_left u b)
    have t : (m+j:ℝ)*a-m*b = (m.gcd j:ℝ)*k := by exact_mod_cast hk
    refine ⟨k,?_⟩
    rw [mul_assoc (256:ℝ),← t]
    exact h
  · rintro ⟨k,h⟩
    have t : (m.gcd j:ℝ) = m*(Nat.gcdA m j:ℝ) + j*(Nat.gcdB m j:ℝ) := by
      exact_mod_cast Nat.gcd_eq_gcd_ab m j
    refine ⟨Nat.gcdB m j*k,(Nat.gcdB m j-Nat.gcdA m j)*k,?_⟩
    push_cast
    rw [t] at h
    convert h using 2
    ring

#print axioms globalGap
#print axioms lattice
end
end NativeHopfGlobalShift
