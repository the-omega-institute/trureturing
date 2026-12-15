import NativeSlotReserve
namespace NativeSlotComplement
open NativeSlotReserve NativeSlotCost Real Filter Asymptotics
noncomputable section

def deficit (p : ℝ) (k : ℕ) (r : ℝ) := max 0 (-(r * mass p k))

def factor (k : ℕ) (center : Bool) :=
  let t := cos (k * π / 6)
  (-1:ℝ)^k * (if center then (3-2*t)/5 else (3-3*t)/30)

theorem unitFactor (k : ℕ) (b : Bool) : |factor k b| ≤ 1 := by
  unfold factor
  dsimp only
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_le]
  have h := abs_le.mp (abs_cos_le_one (k * π / 6))
  split <;> constructor <;> linarith

theorem charge (p B r : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ B)
    (hr : -B ≤ r) (k : ℕ) (hk : 4 ≤ k) (j : ℕ) (b : Bool) :
    |deficit p k r * factor j b| ≤ B * p^4 := by
  have a : mass p k ≤ p^4 := by
    apply le_trans _ (pow_le_pow_of_le_one hp hu hk)
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (sub_nonneg.mpr hu) (by linarith))
  have t : 0 ≤ mass p k := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ deficit p k r from le_max_left _ _)]
  apply le_trans (mul_le_of_le_one_right (le_max_left _ _) (unitFactor j b))
  refine max_le (by positivity) ?_
  rw [← neg_mul]
  exact (mul_le_mul_of_nonneg_right (neg_le.mp hr) t).trans (mul_le_mul_of_nonneg_left a hb)

def loss (p : ℝ) (k : ℕ) (r : ℝ) (j : ℕ) (site : Option Bool) :=
  match site with
  | none => 0
  | some b => -(deficit p k r * factor j b)

theorem repaired {p D L : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1/2)
    (hd : ∀ᶠ n in atTop, 0 ≤ D n) (hl : ∀ᶠ n in atTop, 0 ≤ L n)
    (hD : p =o[atTop] D) (hL : p =o[atTop] (fun n => D n * L n))
    (B c e : ℝ) (hb : 0 ≤ B) (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ (i j mode : ℕ) (w u shift : ℝ)
      (k : Fin 22 → ℕ) (r : Fin 22 → ℝ) (site : Fin 22 → Option Bool),
      i ≤ 2 → j ≤ 3 → c * D n ≤ w → e * (D n * L n) ≤ u →
      |shift| ≤ cost (p n) → (∀ a, 4 ≤ k a ∧ -B ≤ r a) →
      w * mass (p n) i / 2 ≤ w * mass (p n) i + shift ∧
      u * mass (p n) j / 2 ≤ u * mass (p n) j -
        ∑ a, loss (p n) (k a) (r a) mode (site a) := by
  filter_upwards [hp,retained hp hd hl hD hL B c e hb hc he] with n a t
  intro i j mode w u shift k r site hi hj hw hu hs h
  refine t _ _ _ _ _ _ hi hj hw hu hs ?_
  intro b
  cases site b with
  | none => exact mul_nonneg hb (pow_nonneg a.1 _)
  | some s =>
    exact (neg_le_abs _).trans (charge _ _ _ a.1 (by linarith [a.2]) hb
      (h b).2 _ (h b).1 mode s)

#print axioms repaired
#print axioms charge
end
end NativeSlotComplement
