import NativeHopfNoise
import NativeGateProbe

namespace NativeHopfProbe
open NativeWords.Hex NativeGateProbe

def direction : Quaternion ℚ := ⟨0,1,2,2⟩
def imageQ (g : Fin 64) := hopfQ (out g) direction

def data (g : Fin 64) : Fin 3 → ℤ :=
  ![![674,-20,380],
    ![36,162,-756],
    ![20,-770,-76],
    ![254,412,-604],
    ![-484,574,188],
    ![-702,324,36],
    ![-226,-716,188],
    ![428,34,644],
    ![380,-674,20],
    ![-756,-36,-162],
    ![-76,-20,770],
    ![-604,-254,-412],
    ![188,484,-574],
    ![36,702,-324],
    ![188,226,716],
    ![644,-428,-34],
    ![-380,-674,-20],
    ![756,-36,162],
    ![76,-20,-770],
    ![604,-254,412],
    ![-188,484,574],
    ![-36,702,324],
    ![-188,226,-716],
    ![-644,-428,34],
    ![-674,20,380],
    ![-36,-162,-756],
    ![-20,770,-76],
    ![-254,-412,-604],
    ![484,-574,188],
    ![702,-324,36],
    ![226,716,188],
    ![-428,-34,644],
    ![-380,674,20],
    ![756,36,-162],
    ![76,20,770],
    ![604,254,-412],
    ![-188,-484,-574],
    ![-36,-702,-324],
    ![-188,-226,716],
    ![-644,428,-34],
    ![674,20,-380],
    ![36,-162,756],
    ![20,770,76],
    ![254,-412,604],
    ![-484,-574,-188],
    ![-702,-324,-36],
    ![-226,716,-188],
    ![428,-34,-644],
    ![-674,-20,-380],
    ![-36,162,756],
    ![-20,-770,76],
    ![-254,412,604],
    ![484,574,-188],
    ![702,324,-36],
    ![226,-716,-188],
    ![-428,34,-644],
    ![380,674,-20],
    ![-756,36,162],
    ![-76,20,-770],
    ![-604,254,412],
    ![188,-484,574],
    ![36,-702,324],
    ![188,-226,-716],
    ![644,428,34]] g

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem table : ∀ g : Fin 64, (imageQ g).re = 0 ∧
    (imageQ g).imI = data g 0 ∧ (imageQ g).imJ = data g 1 ∧
    (imageQ g).imK = data g 2 := by decide +kernel

theorem scale : ∀ g : Fin 64, Quaternion.normSq (out g) = 258 ∧
    Quaternion.normSq direction = 9 ∧ Quaternion.normSq (imageQ g) = 774^2 := by
  decide +kernel

theorem gap : ∀ g h : Fin 64, g ≠ h →
    ∃ k : Fin 3, 72 ≤ |data g k-data h k| := by decide +kernel

theorem witness : ∀ k : Fin 3, |data 12 k-data 3 k| ≤ 72 := by decide +kernel

#print axioms table
#print axioms scale
#print axioms gap
#print axioms witness
noncomputable def observed (g : Fin 64) (k : Fin 3) : ℝ := (data g k : ℝ)/774

def accepts (ε : ℝ) (g : Fin 64) (z : Fin 3 → ℝ) :=
  ∀ k, |z k-observed g k| ≤ ε

theorem threshold (ε : ℝ) :
    (∀ g h z, accepts ε g z → accepts ε h z → g = h) ↔ ε < 2/43 := by
  constructor
  · intro unique
    by_contra! he
    let z := fun k => (observed 12 k + observed 3 k)/2
    have h (k : Fin 3) : |z k-observed 12 k| ≤ ε ∧ |z k-observed 3 k| ≤ ε := by
      have hk : |(data 12 k : ℝ)-data 3 k| ≤ 72 := by exact_mod_cast witness k
      unfold z observed
      rw [abs_le] at hk
      rw [abs_le,abs_le]
      constructor <;> constructor <;> linarith
    exact (by decide : (12 : Fin 64) ≠ 3) (unique 12 3 z (fun k => (h k).1) (fun k => (h k).2))
  · intro he g h z hg hh
    by_contra hn
    obtain ⟨k,hk⟩ := gap g h hn
    have hl : 72 ≤ |(data g k : ℝ)-data h k| := by exact_mod_cast hk
    have h₁ := abs_le.mp (hg k)
    have h₂ := abs_le.mp (hh k)
    unfold observed at h₁ h₂
    rcases le_abs.mp hl with h|h <;> linarith

def partner : Fin 3 → ℕ := ![5,6,3]

theorem axis_collision (q : Quaternion ℚ) (d : Fin 3) :
    hopfQ (spin 0 * q * star (spin 0)) (basis d) =
    hopfQ (spin 0 * q * star (spin (partner d))) (basis d) := by
  have he : star (spin 0) * basis d * spin 0 =
      star (spin (partner d)) * basis d * spin (partner d) := by
    fin_cases d <;> ext <;> decide +kernel
  have law (x y v : Quaternion ℚ) :
      hopfQ (x * star y) v = x * (star y * v * y) * star x := by
    simp only [hopfQ,star_mul,star_star,mul_assoc]
  rw [law, law, he]

#print axioms threshold
#print axioms axis_collision
end NativeHopfProbe
