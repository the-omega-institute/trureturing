/- GID: D5/S3/Observer/Conditioning/FiveRotorThroatClock
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/FiveRotorThroatClock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The reduced rational denominator of the unsigned five-rotor throat readout is twice 25 to the exposure index. -/
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace D5.S3.Observer.Conditioning.FiveRotorThroatClock

/-- The real and imaginary integer coordinates of (−3+4i) to the nth power. -/
def orbit : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => let (a,b) := orbit n; (-3*a-4*b, 4*a-3*b)

/-- Unsigned throat fidelity after normalization of the rotor. -/
def throat (n : ℕ) : ℚ :=
  1/2 + ((orbit n).1 * (orbit n).2).natAbs / (25:ℚ)^n

private theorem residues (n : ℕ) :
    ((orbit (n+1)).1 % 5=2 ∧ (orbit (n+1)).2 % 5=4) ∨
    ((orbit (n+1)).1 % 5=3 ∧ (orbit (n+1)).2 % 5=1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [orbit] at *
    rcases ih with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · right
      constructor <;> omega
    · left
      constructor <;> omega

private theorem residue_abs (n : ℕ) :
    ¬ 5 ∣ ((orbit (n+1)).1 * (orbit (n+1)).2).natAbs := by
  have hn₁ : ¬ (5:ℤ) ∣ (orbit (n+1)).1 := by
    rcases residues n with h | h <;> omega
  have hn₂ : ¬ (5:ℤ) ∣ (orbit (n+1)).2 := by
    rcases residues n with h | h <;> omega
  intro h
  have d : (5:ℤ) ∣ (orbit (n+1)).1 * (orbit (n+1)).2 := by exact Int.natAbs_dvd_natAbs.mp (show (5:ℤ).natAbs ∣ _ by exact h)
  exact ((show Prime (5:ℤ) by norm_num).dvd_mul.mp d).elim hn₁ hn₂

private theorem coprime_num (n : ℕ) :
    Nat.Coprime (2*25^n) (25^n + 2*((orbit n).1*(orbit n).2).natAbs) := by
  cases n with
  | zero => decide
  | succ n =>
    let m := ((orbit (n+1)).1*(orbit (n+1)).2).natAbs
    change Nat.Coprime (2*25^(n+1)) (25^(n+1)+2*m)
    have hodd : Odd (25^(n+1)) := (by decide : Odd (25:ℕ)).pow
    have htwo : Nat.Coprime 2 (25^(n+1)+2*m) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k,hk⟩ := hodd; omega)
    have hfiv : Nat.Coprime 5 (25^(n+1)+2*m) := by
      apply (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
      have hm : ¬ 5 ∣ m := residue_abs n
      rw [pow_succ]
      omega
    rw [show (25:ℕ) = 5^2 by decide, ← pow_mul] at *
    exact Nat.coprime_mul_iff_left.mpr ⟨htwo,hfiv.pow_left _⟩

/-- The exact lowest-term denominator of the throat readout recovers its exposure index. -/
private theorem denominator (n : ℕ) : (throat n).den = 2*25^n := by
  let d : ℕ := 25^n
  let m := ((orbit n).1*(orbit n).2).natAbs
  have dpos : 0 < d := by dsimp [d]; positivity
  have eqn : throat n = ((d+2*m : ℕ) : ℚ) / (2*d : ℕ) := by
    unfold throat
    change (1:ℚ)/2 + (m:ℚ)/(25:ℚ)^n = _
    push_cast
    have dQ : (d:ℚ) = (25:ℚ)^n := by simp [d]
    rw [←dQ]
    field_simp
  have hr := Rat.den_div_eq_of_coprime (a:=(d+2*m:ℕ)) (b:=(2*d:ℕ))
      (by positivity) (by simpa only [Int.natAbs_natCast] using (coprime_num n).symm)
  rw [eqn]
  apply Int.ofNat_inj.mp
  simpa only [Int.cast_natCast] using hr

/-- An exact unsigned observation determines the five-rotor clock index. -/
theorem reduced_throat_denominator (n : ℕ) :
    (throat n).den = 2*25^n ∧ ∀ m, throat m = throat n ↔ m=n := by
  refine ⟨denominator n, fun m => ⟨fun h => ?_, fun h => h ▸ rfl⟩⟩
  have deq := congrArg Rat.den h
  rw [denominator,denominator] at deq
  have powers : (25:ℕ)^m = 25^n := by omega
  exact (pow_right_strictMono₀ (by decide : 1 < (25:ℕ))).injective powers

end D5.S3.Observer.Conditioning.FiveRotorThroatClock
