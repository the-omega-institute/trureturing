import NativeHopfHex
import NativePrimeLimit

namespace NativeHopfPrime
open NativeWords NativeHopfHex NativeHopfFrame NativeHopfStability NativeHopfTime
open NativeHopfRigidity Quaternion Filter
local notation "Q" => Quaternion ℝ
noncomputable section

def pole : Q := ⟨0,1,0,0⟩
def encode (x : ℝ) : Q :=
  ⟨Real.sqrt (1-(circular x/128)^2),circular x/128,0,0⟩

theorem arc (x : ℝ) : 0 ≤ circular x ∧ circular x ≤ 128 := by
  let m := ⌊x/256+1/2⌋
  have h : |x+256*((-m : ℤ):ℝ)| ≤ 128 := by
    rw [abs_le,Int.cast_neg]
    unfold m
    constructor <;> linarith [Int.floor_le (x/256+1/2), Int.lt_floor_add_one (x/256+1/2)]
  rw [← circular_shift x (-m),circular_small _ h]
  exact ⟨abs_nonneg _,h⟩

theorem normalized (x : ℝ) : normSq (encode x) = 1 := by
  obtain ⟨a,b⟩ := arc x
  have h : 0 ≤ 1-(circular x/128)^2 := by nlinarith [mul_nonneg a (sub_nonneg.mpr b)]
  simp [normSq_def',encode,Real.sq_sqrt h]

theorem blind (x : ℝ) : H 1 pole = H (encode x) pole := by
  apply (single (map_one _) (normalized x)).mpr
  ext <;> simp [pole,encode]

def second (g : Fin 64) (x : ℝ) :=
  loss (spin (g.val/8)*1*star (spin (g.val%8)))
    (spin (g.val/8)*encode x*star (spin (g.val%8))) pole

theorem exact_loss (g : Fin 64) (x : ℝ) :
    second g x = (circular x/64)^2 := by
  let r := star (spin (g.val%8))
  have hn : dot pole pole = 1 := by norm_num [pole,dot]
  have hr : normSq r = 1 := by unfold r; rw [normSq_star,unit]
  have hd : dot pole (H r pole) = 0 := by
    unfold r
    rw [formula]
    simp [response,pole]
  have hi : (H r pole).imI = 0 := by simpa [dot,pole] using hd
  rw [second,transport (unit _),loss_eq (map_one _) (normalized x) (direction hr rfl hn)]
  have he : dot (encode x) (H r pole) = 0 := by simp [dot,encode,hi]
  have hs : 0 ≤ 1-(circular x/128)^2 := by
    obtain ⟨a,b⟩ := arc x
    nlinarith [mul_nonneg a (sub_nonneg.mpr b)]
  rw [drift,star_one,one_mul,he]
  simp only [encode,Real.sq_sqrt hs]
  ring

theorem recover_arc (g : Fin 64) (x : ℝ) :
    64 * Real.sqrt (second g x) = circular x := by
  rw [exact_loss, Real.sqrt_sq (div_nonneg (arc x).1 (by norm_num))]
  ring

def signal (S : Finset ℕ) (k : ℕ → ℤ) (n : ℕ) :=
  threeScale (fun j => observed S blockBase j+256*(k j:ℝ)) n

theorem delayed_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) (g : ℕ → Fin 64) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      second (g n) (signal S k n) ≤ C * windowRate n ^ 2) ↔ RiemannHypothesis := by
  rw [← readout_iff_rh S k]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨64*Real.sqrt C,by positivity,?_⟩
    filter_upwards [h] with n hn
    change circular (signal S k n) ≤ _
    have hw : 0 ≤ windowRate n := by unfold windowRate; positivity
    rw [← recover_arc (g n),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Real.sqrt_mul hC, Real.sqrt_sq hw] using Real.sqrt_le_sqrt hn
  · rintro ⟨C,hC,h⟩
    refine ⟨(C/64)^2,sq_nonneg _,?_⟩
    filter_upwards [h] with n hn
    rw [exact_loss,← mul_pow]
    apply pow_le_pow_left₀ (div_nonneg (arc _).1 (by norm_num))
    change circular (signal S k n) ≤ C*windowRate n at hn
    linarith

#print axioms normalized
#print axioms blind
#print axioms exact_loss
#print axioms recover_arc
#print axioms delayed_iff_rh
end
end NativeHopfPrime
