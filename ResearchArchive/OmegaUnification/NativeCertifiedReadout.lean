import NativeIntegerFeedback
import NativePrimeLimit

namespace NativeDrive
open NativeWords Finset Filter
noncomputable section

def lastIndex (n : ℕ) := n + Nat.sqrt (blockBase n) - 1
def need (n : ℕ) := max (lastIndex n) (max (lastIndex (2*n)) (lastIndex (4*n)))

def avgZ (S : Finset ℕ) (p n : ℕ) : ℚ :=
  let h := Nat.sqrt (blockBase n)
  (∑ i ∈ range h, ∑ j ∈ range h, (totalZ S p (n+i-j):ℚ)) / (h:ℚ)^2

theorem avgZ_exact (S : Finset ℕ) (p N n : ℕ) (ha : accepted S p N)
    (hn : lastIndex n ≤ N) : (avgZ S p n : ℝ) = observed S blockBase n := by
  simp only [avgZ,observed,symmetricMean,Rat.cast_div,Rat.cast_sum,Rat.cast_intCast,
    Rat.cast_pow,Rat.cast_natCast]
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  have := mem_range.mp hi
  unfold lastIndex at hn
  exact total_exact S p N ha _ (by omega)

def sample (S : Finset ℕ) (p n : ℕ) : ℚ :=
  let x := avgZ S p n - 2*avgZ S p (2*n) + avgZ S p (4*n)
  |x - 256*(⌊x/256+1/2⌋ : ℤ)|

theorem sample_exact (S : Finset ℕ) (p n : ℕ) (ha : accepted S p (need n)) :
    (sample S p n : ℝ) = circular (threeScale (observed S blockBase) n) := by
  let x := avgZ S p n - 2*avgZ S p (2*n) + avgZ S p (4*n)
  have hx : (x:ℝ) = threeScale (observed S blockBase) n := by
    have h := le_rfl (a := need n)
    rw [need,max_le_iff,max_le_iff] at h
    simp only [x,threeScale,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,
      avgZ_exact S p _ n ha h.1,avgZ_exact S p _ (2*n) ha h.2.1,
      avgZ_exact S p _ (4*n) ha h.2.2]
  let m := ⌊x/256+1/2⌋
  have hs : |x-256*(m:ℚ)| ≤ 128 := by
    unfold m
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x/256+1/2),Int.lt_floor_add_one (x/256+1/2)]
  have hr : |(x:ℝ)-256*(m:ℝ)| ≤ 128 := by exact_mod_cast hs
  have he := circular_shift ((x:ℝ)-256*(m:ℝ)) m
  rw [sub_add_cancel,circular_small _ hr] at he
  rw [← hx,he]
  simp [sample,m,x]

theorem precision_independent (S : Finset ℕ) (n p q : ℕ)
    (hp : accepted S p (need n)) (hq : accepted S q (need n)) :
    sample S p n = sample S q n := by
  exact_mod_cast (sample_exact S p n hp).trans (sample_exact S q n hq).symm

theorem certified_iff_rh (S : Finset ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ p, accepted S p (need n) → (sample S p n : ℝ) ≤ C * windowRate n) ↔
      RiemannHypothesis := by
  have h := readout_iff_rh S (fun _ => 0)
  simp only [Int.cast_zero,mul_zero,add_zero] at h
  rw [← h]
  constructor
  · rintro ⟨C,hC,hb⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [hb] with n hn
    obtain ⟨p,hp⟩ := (eventual_accept S (need n)).exists
    rw [← sample_exact S p n hp]
    exact hn p hp
  · rintro ⟨C,hC,hb⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [hb] with n hn
    intro p hp
    rw [sample_exact S p n hp]
    exact hn

#print axioms certified_iff_rh
#print axioms precision_independent
#print axioms sample_exact
end
end NativeDrive
