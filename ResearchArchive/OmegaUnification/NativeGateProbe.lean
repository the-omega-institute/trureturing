import NativeGateNoise

namespace NativeGateProbe
open NativeWords.Hex

def probe : Quaternion ℚ := ⟨1,6,10,11⟩

def out (g : Fin 64) : Quaternion ℚ :=
  spin (g.val / 8) * probe * star (spin (g.val % 8))

def coord (g : Fin 64) : Fin 4 → ℤ :=
  ![![1,11,6,10],
    ![-7,14,2,-3],
    ![-2,3,-7,14],
    ![-10,6,-11,1],
    ![-3,-2,14,7],
    ![-11,1,10,-6],
    ![-6,-10,1,11],
    ![-14,-7,-3,-2],
    ![8,13,3,-4],
    ![1,10,-11,-6],
    ![11,6,1,10],
    ![4,3,-13,8],
    ![-6,11,10,-1],
    ![-13,8,-4,-3],
    ![-3,4,8,13],
    ![-10,1,-6,11],
    ![3,4,-8,13],
    ![-11,6,-1,10],
    ![1,-10,-11,6],
    ![-13,-8,-4,3],
    ![10,1,6,11],
    ![-4,3,13,8],
    ![8,-13,3,4],
    ![-6,-11,10,1],
    ![10,6,-11,-1],
    ![-3,2,-14,7],
    ![14,-7,-3,2],
    ![1,-11,-6,10],
    ![7,14,2,3],
    ![-6,10,-1,11],
    ![11,1,10,6],
    ![-2,-3,7,14],
    ![4,-3,13,8],
    ![6,11,10,1],
    ![-10,-1,6,11],
    ![-8,13,3,4],
    ![1,-10,11,-6],
    ![3,4,8,-13],
    ![-13,-8,4,-3],
    ![-11,6,1,-10],
    ![11,-1,10,-6],
    ![14,7,-3,-2],
    ![3,2,14,7],
    ![6,10,1,11],
    ![-2,3,7,-14],
    ![1,11,-6,-10],
    ![-10,6,11,-1],
    ![-7,14,-2,3],
    ![6,-10,-1,11],
    ![2,3,7,14],
    ![-7,-14,2,3],
    ![-11,-1,10,6],
    ![14,-7,3,-2],
    ![10,6,11,1],
    ![1,-11,6,-10],
    ![-3,2,14,-7],
    ![13,-8,-4,-3],
    ![10,-1,-6,11],
    ![6,-11,10,-1],
    ![3,-4,8,13],
    ![11,6,-1,-10],
    ![8,13,-3,4],
    ![4,3,13,-8],
    ![1,10,11,6]] g

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem exact_table : ∀ g : Fin 64,
    (out g).re = coord g 0 ∧ (out g).imI = coord g 1 ∧
    (out g).imJ = coord g 2 ∧ (out g).imK = coord g 3 := by
  decide +kernel

theorem spacing : ∀ g h : Fin 64, g ≠ h →
    ∃ k : Fin 4, 5 ≤ |coord g k - coord h k| := by
  decide +kernel

#print axioms exact_table
#print axioms spacing
noncomputable def reading (g : Fin 64) : Fin 4 → ℝ :=
  ![((out g).re : ℝ),((out g).imI : ℝ),((out g).imJ : ℝ),((out g).imK : ℝ)]

theorem reading_eq (g : Fin 64) (k : Fin 4) : reading g k = (coord g k : ℝ) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := exact_table g
  fin_cases k <;> simp [reading,h₀,h₁,h₂,h₃]

def fits (ε : ℝ) (g : Fin 64) (z : Fin 4 → ℝ) :=
  ∀ k, |z k-reading g k| ≤ ε

theorem probe_threshold (ε : ℝ) :
    (∀ g h z, fits ε g z → fits ε h z → g = h) ↔ ε < 5/2 := by
  constructor
  · intro unique
    by_contra! he
    have hw : ∀ k : Fin 4, |coord 16 k - coord 2 k| ≤ 5 := by decide +kernel
    let z := fun k => (reading 16 k + reading 2 k)/2
    have h (k : Fin 4) : |z k-reading 16 k| ≤ ε ∧ |z k-reading 2 k| ≤ ε := by
      have hk : |reading 16 k-reading 2 k| ≤ 5 := by
        rw [reading_eq,reading_eq]
        exact_mod_cast hw k
      unfold z
      rw [abs_le] at hk
      rw [abs_le,abs_le]
      constructor <;> constructor <;> linarith
    exact (by decide : (16 : Fin 64) ≠ 2) (unique 16 2 z (fun k => (h k).1) (fun k => (h k).2))
  · intro he g h z hg hh
    by_contra hn
    obtain ⟨k,hk⟩ := spacing g h hn
    have hl : 5 ≤ |reading g k-reading h k| := by
      rw [reading_eq,reading_eq]
      exact_mod_cast hk
    have h₁ := abs_le.mp (hg k)
    have h₂ := abs_le.mp (hh k)
    rcases le_abs.mp hl with h|h <;> linarith

#print axioms probe_threshold
end NativeGateProbe
