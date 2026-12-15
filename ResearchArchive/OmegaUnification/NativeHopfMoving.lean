import NativePrimeLimit
import NativeHopfFiniteMass

namespace NativeHopfMoving
open NativeWords NativeHopfFiniteMass Filter
noncomputable section

theorem lip (x y : ℝ) : circular x ≤ circular y + |x-y| := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro m
  have hb : BddBelow (Set.range (fun k : ℤ => |x - 256*(k:ℝ)|)) :=
    ⟨0,by rintro _ ⟨k,rfl⟩; exact abs_nonneg _⟩
  have a : circular x ≤ |x-256*(m:ℝ)| := ciInf_le hb m
  have b := abs_add_le (x-y) (y-256*(m:ℝ))
  rw [sub_add_sub_cancel] at b
  linarith

def raw (S : Finset ℕ) (n : ℕ) := threeScale (observed S blockBase) n

theorem estimate (S : Finset ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, 0 < p ∧ 2*p ≤ n) →
      |raw S n - raw (S ∪ P) n| ≤ 360000/(n:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 block_valid
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 4] with n hn hn4
  intro P hp
  have b (m : ℕ) (hm : n ≤ m) :
      |observed S blockBase m - observed (S ∪ P) blockBase m - mass S P| ≤ 90000/(n:ℝ) := by
    obtain ⟨hx,hl,hu⟩ := hN m (hn.trans hm)
    let h := Nat.sqrt (blockBase m)
    have hs : 0 < h := Nat.sqrt_pos.mpr hx
    have ht : h^2 ≤ m := (Nat.sqrt_le' _).trans hl
    have h2 : 2*h ≤ m := by nlinarith
    have hc : m ≤ 8*h^2 := by
      have ha : blockBase m < (h+1)*(h+1) := Nat.lt_succ_sqrt _
      nlinarith
    have d : (n:ℝ) ≤ 8*(h:ℝ)^2 := by exact_mod_cast hm.trans hc
    apply (recovery S P m h hs (by omega) (fun p hmem => by have := hp p hmem; omega)).trans
    have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_div_iff₀ (by positivity) nn]
    linarith
  have a := abs_le.mp (b n le_rfl)
  have c := abs_le.mp (b (2*n) (by omega))
  have d := abs_le.mp (b (4*n) (by omega))
  unfold raw threeScale
  rw [abs_le]
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

def rate (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, circular (f n) ≤ C*windowRate n

theorem transfer (f g : ℕ → ℝ)
    (e : ∀ᶠ n in atTop, |f n - g n| ≤ 360000/(n:ℝ)) (r : rate f) : rate g := by
  obtain ⟨C,hC,a⟩ := r
  refine ⟨C+360000,by positivity,?_⟩
  filter_upwards [e,a,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 1)] with n hn h l
  change 1 ≤ Real.log n at l
  have b : 360000/(n:ℝ) ≤ 360000 * windowRate n := by
    rw [windowRate,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have d := lip (g n) (f n)
  rw [abs_sub_comm] at d
  linarith

theorem moving_iff_rh (S : Finset ℕ) (P : ℕ → Finset ℕ)
    (hp : ∀ᶠ n in atTop, ∀ p ∈ P n, 0 < p ∧ 2*p ≤ n) :
    rate (fun n => raw (S ∪ P n) n) ↔ RiemannHypothesis := by
  have base : rate (raw S) ↔ RiemannHypothesis := by
    simpa [rate,raw] using readout_iff_rh S (fun _ => 0)
  rw [← base]
  have e := (estimate S).and hp
  constructor
  · apply transfer
    filter_upwards [e] with n hn
    rw [abs_sub_comm]
    exact hn.1 _ hn.2
  · apply transfer
    filter_upwards [e] with n hn
    exact hn.1 _ hn.2

#print axioms estimate
#print axioms moving_iff_rh
end
end NativeHopfMoving
