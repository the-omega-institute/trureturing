import NativeHopfBudget
namespace NativeHopfAllGates
open NativeWords NativeHopfOriented NativeHopfRaw NativeHopfTime NativeHopfStability
open NativeHopfHex NativeHopfBudget Quaternion Filter Real
noncomputable section

theorem chord (g : Fin 64) (x y : ℝ) :
    √(normSq (output g x - output g y)) = 2*|sin (π*(x-y)/256)| := by
  rw [← distance g (x-y)]
  congr 1
  let a := spin (g.val/8)
  let b := star (spin (g.val%8))
  have h : normSq (a * rot y) = 1 := by rw [map_mul,normalized]; simp [a,unit]
  have e := transport h 1 (rot (x-y)) b axisI
  rw [mul_one,mul_assoc a (rot y) (rot (x-y)),← compose_raw,
    show y+(x-y) = x by ring] at e
  exact e.trans (transport (unit (g.val/8)) 1 (rot (x-y)) b axisI).symm

def record (S : Finset ℕ) (n : ℕ) (g : Fin 64) (k : ℤ) :=
  output g (NativeHopfBudget.signal S n + 256*k)

def within (C : ℝ) (Y : ℕ → Fin 64 → ℤ → Quaternion ℝ) (S : Finset ℕ) :=
  ∀ᶠ n in atTop, ∀ (g : Fin 64) (k : ℤ),
    √(normSq (Y n g k - record S n g k)) ≤ C*windowRate n

theorem allClose (S T : Finset ℕ) (C : ℝ) (hc : 0 < C) :
    within C (record S) T := by
  unfold within
  filter_upwards [close S T (128*C/π) (by positivity)] with n h
  intro g k
  rw [record,record,chord,add_sub_add_right_eq_sub]
  apply (mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ) < 256)]
  calc
    _ ≤ 2*(π*(128*C/π*windowRate n)/256) := by gcongr
    _ = _ := by field_simp; ring

theorem noJoint (C : ℝ) (hc : 0 < C) :
    ¬ ∃ D : (ℕ → Fin 64 → ℤ → Quaternion ℝ) → ℕ → Finset ℕ,
      ∀ S Y, within C Y S → ∀ᶠ n in atTop, D Y n = S := by
  rintro ⟨D,h⟩
  have a := h ∅ (record ∅) (allClose ∅ ∅ C hc)
  have b := h {2} (record ∅) (allClose ∅ {2} C hc)
  obtain ⟨n,i,j⟩ := (a.and b).exists
  exact (Finset.singleton_ne_empty 2) (j.symm.trans i)

#print axioms chord
#print axioms allClose
#print axioms noJoint
end
end NativeHopfAllGates
