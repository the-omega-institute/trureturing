import NativeHopfAdaptiveRH
namespace NativeHopfTwoSides
open NativeWords NativeHopfCanonical NativeHopfRectangleRH NativeHopfFixedRH
open NativeHopfAdaptiveRH Filter
open scoped Topology
noncomputable section

def jump (a : ℕ → ℕ) (n : ℕ) := 2^(a n)*n
def change (a : ℕ → ℕ) (f : ℕ → ℝ) (n : ℕ) := f n - f (jump a n)

theorem vanishes (a : ℕ → ℕ) (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (change a f) atTop (𝓝 0) := by
  have ht : Tendsto (jump a) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^(a n))) tendsto_id
  unfold change
  simpa [Function.comp_def] using hf.sub (hf.comp ht)

theorem preserve (a : ℕ → ℕ) (f : ℕ → ℝ) (hf : controlled f) :
    controlled (change a f) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have weak (j : ℕ) : windowRate (2^j*n) ≤ windowRate n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      have t := (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^j)))).2
      have h0 : 0 ≤ windowRate n := by unfold windowRate; positivity
      linarith
  have hj : N ≤ jump a n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have b := (hN _ hj).1.trans (mul_le_mul_of_nonneg_left (weak (a n)) hC)
  unfold change
  apply (abs_sub _ _).trans
  linarith [(hN n hn).1]

theorem invert (a : ℕ → ℕ) (ha : ∀ᶠ n in atTop, 0 < a n)
    (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    controlled (change a f) ↔ controlled f := by
  refine ⟨?_,preserve a f⟩
  rintro ⟨C,hC,h⟩
  apply adaptive _ hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ha] with n hn hp
  exact ⟨a n,hp,hn⟩

theorem successive (S : Finset ℕ) (a b : ℕ → ℕ)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hb : ∀ᶠ n in atTop, 0 < b n) :
    RiemannHypothesis ↔ controlled (change b (change a (remainder S))) := by
  rw [invert b hb _ (vanishes a _ (limit S)),invert a ha _ (limit S),speed]

theorem aligned (S : Finset ℕ) (a b : ℕ → ℕ)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hb : ∀ᶠ n in atTop, 0 < b n)
    (eq : ∀ᶠ n in atTop, a (jump b n) = a n) :
    RiemannHypothesis ↔ controlled (fun n => obs S n (a n) (b n)) := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    exact ⟨C,hC,h.mono fun n hn => hn _ _⟩
  · rintro ⟨C,hC,h⟩
    apply (successive S a b ha hb).mpr
    refine ⟨C,hC,?_⟩
    filter_upwards [h,eq,boundary S] with n hn he ht
    rw [ht,orbit,orbit,orbit,pow_add,mul_assoc] at hn
    unfold change
    rw [show jump a (jump b n) = 2^(a n)*(2^(b n)*n) by
      rw [jump,he,jump]]
    unfold jump
    convert hn using 2
    ring

#print axioms successive
#print axioms aligned
end
end NativeHopfTwoSides
